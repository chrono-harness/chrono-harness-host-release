//! Release-side client of the installed process owner.
#[cfg(verus_keep_ghost)]
use super::same_text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::same_text;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

#[derive(Debug, PartialEq, Eq)]
pub enum Frame { Stdout, Stderr, Terminal, OutputLimit, TerminalLimit, Unknown }

pub fn frame(kind: u8, size: usize, stdout: usize, stderr: usize, limit: usize) -> (f: Frame)
    ensures
        (f is Stdout) == (kind == 79 && stdout as int + size as int <= limit as int),
        (f is Stderr) == (kind == 69 && stderr as int + size as int <= limit as int),
        (f is OutputLimit) == ((kind == 79 && stdout as int + size as int > limit as int)
            || (kind == 69 && stderr as int + size as int > limit as int)),
        (f is Terminal) == (kind == 84 && size <= 2097152),
        (f is TerminalLimit) == (kind == 84 && size > 2097152),
        (f is Unknown) == (kind != 79 && kind != 69 && kind != 84),
{
    match kind {
        79 => if stdout <= limit && size <= limit - stdout { Frame::Stdout } else { Frame::OutputLimit },
        69 => if stderr <= limit && size <= limit - stderr { Frame::Stderr } else { Frame::OutputLimit },
        84 => if size <= 2 * 1024 * 1024 { Frame::Terminal } else { Frame::TerminalLimit },
        _ => Frame::Unknown,
    }
}

/// Check the original stream digests from the terminal after checking their lengths.
pub fn stream_digests(stdout: &str, stderr: &str, expected_stdout: &str, expected_stderr: &str) -> (ok: bool)
    ensures ok == (stdout@ == expected_stdout@ && stderr@ == expected_stderr@),
{ same_text(stdout, expected_stdout) && same_text(stderr, expected_stderr) }

pub enum Terminal { Trailing, Mismatch, Complete }

pub fn terminal<F>(trailing: usize, out: usize, err: usize, expected_out: usize, expected_err: usize,
    check_digests: F) -> (result: Terminal)
    where F: FnOnce() -> bool,
    requires trailing == 0 && out == expected_out && err == expected_err ==> check_digests.requires(()),
    ensures
        (result is Trailing) == (trailing != 0),
        result is Complete ==> trailing == 0 && out == expected_out && err == expected_err,
        trailing == 0 && out == expected_out && err == expected_err
            ==> check_digests.ensures((), result is Complete),
{
    if trailing != 0 { return Terminal::Trailing; }
    if out != expected_out || err != expected_err { return Terminal::Mismatch; }
    if check_digests() { Terminal::Complete } else { Terminal::Mismatch }
}

/// A read attempt or live write, including its original error. The trace
/// exists only in the proof. Reading the terminal does not publish it.
#[cfg(verus_keep_ghost)]
pub(crate) enum Event<T> {
    Header(Result<(u8, usize), String>),
    Body(usize, Result<Seq<u8>, String>),
    Forward(bool, Seq<u8>, Option<String>),
    End(usize, Result<(T, usize, usize, usize), String>),
}

/// The installed process owner supplies a finite response on a completed
/// command. Each complete header consumes input even for a zero-byte frame.
/// No frame count or additional runtime limit is imposed on the protocol.
pub(crate) trait Wire<T> {
    spec fn trace(&self) -> Seq<Event<T>>;
    spec fn unread(&self) -> nat;
    spec fn matches_record(row: T, out: Seq<u8>, err: Seq<u8>) -> bool;

    fn header(&mut self) -> (r: Result<(u8, usize), String>)
        ensures
            final(self).trace() == old(self).trace().push(Event::Header(r)),
            r is Ok ==> final(self).unread() < old(self).unread();

    fn append(&mut self, bytes: &mut Vec<u8>, n: usize) -> (r: Result<(), String>)
        requires old(bytes)@.len() + n <= usize::MAX,
        ensures
            final(self).unread() <= old(self).unread(),
            match r {
                Ok(()) => {
                    let part = final(bytes)@.skip(old(bytes)@.len() as int);
                    final(bytes)@ == old(bytes)@ + part && part.len() == n
                        && final(self).trace() == old(self).trace().push(Event::Body(n, Ok(part)))
                }
                Err(e) => final(self).trace() == old(self).trace().push(Event::Body(n, Err(e))),
            };

    fn forward(&mut self, stdout: bool, bytes: &[u8]) -> (r: Result<(), String>)
        ensures
            final(self).unread() == old(self).unread(),
            final(self).trace() == old(self).trace().push(Event::Forward(stdout, bytes@, match r { Ok(()) => None, Err(e) => Some(e) }));

    fn end(&mut self, n: usize) -> (r: Result<(T, usize, usize, usize), String>)
        ensures final(self).trace() == old(self).trace().push(Event::End(n, r));

    fn digests(row: &T, out: &[u8], err: &[u8]) -> (ok: bool)
        ensures ok == Self::matches_record(*row, out@, err@);
}

pub(crate) open spec fn data_event<T>(before: Seq<Event<T>>, channel: bool, bytes: Seq<u8>)
    -> Seq<Event<T>>
{
    before.push(Event::Body(bytes.len() as usize, Ok(bytes))).push(Event::Forward(channel, bytes, None))
}

pub(crate) open spec fn data_error<T>(before: Seq<Event<T>>, after: Seq<Event<T>>,
    channel: bool, n: usize, error: String) -> bool
{
    after == before.push(Event::Body(n, Err(error)))
        || exists|bytes:Seq<u8>| bytes.len() == n &&
            after == #[trigger] before.push(Event::Body(n, Ok(bytes))).push(Event::Forward(channel, bytes, Some(error)))
}

/// Append in place and forward only the newly received suffix. A failed
/// read never gets forwarded. A failed flush ends this observation.
fn data<T, W: Wire<T>>(wire: &mut W, channel: bool, bytes: &mut Vec<u8>, n: usize)
    -> (r: Result<(), String>)
    requires old(bytes)@.len() + n <= usize::MAX,
    ensures
        final(wire).unread() <= old(wire).unread(),
        match r {
            Ok(()) => {
                let part = final(bytes)@.skip(old(bytes)@.len() as int);
                final(bytes)@ == old(bytes)@ + part && part.len() == n
                    && final(wire).trace() == data_event(old(wire).trace(), channel, part)
            }
            Err(e) => data_error(old(wire).trace(), final(wire).trace(), channel, n, e),
        },
{
    let from = bytes.len();
    wire.append(bytes, n)?;
    let chunk = slice_subrange(bytes.as_slice(), from, bytes.len());
    assert(chunk@ =~= bytes@.skip(from as int));
    wire.forward(channel, chunk)
}

pub(crate) open spec fn checked_end<T,W: Wire<T>>(before: Seq<Event<T>>, after: Seq<Event<T>>,
    n: usize, out: Seq<u8>, err: Seq<u8>, result: Result<T, String>) -> bool
{
    match result {
        Ok(row) => after == before.push(Event::End(n, Ok((row, out.len() as usize, err.len() as usize, 0))))
            && W::matches_record(row, out, err),
        Err(e) => after == before.push(Event::End(n, Err(e)))
            || exists|row:T, a:usize, b:usize, extra:usize|
                after == #[trigger] before.push(Event::End(n, Ok((row, a, b, extra))))
                && (if extra != 0 { e@ == "trailing bytes after observed terminal record"@ }
                    else { (out.len() != a || err.len() != b || !W::matches_record(row, out, err))
                        && e@ == "observed terminal stream identity differs"@ }),
    }
}

fn finish<T,W: Wire<T>>(wire: &mut W, size: usize, out: &[u8], err: &[u8])
    -> (result: Result<T, String>)
    requires size <= 2097152,
    ensures checked_end::<T,W>(old(wire).trace(), final(wire).trace(), size, out@, err@, result),
{
    let (row, expected_out, expected_err, extra) = wire.end(size)?;
    let verdict = terminal(extra, out.len(), err.len(), expected_out, expected_err,
        || -> (same: bool) ensures same == W::matches_record(row, out@, err@)
            { W::digests(&row, out, err) });
    match verdict {
        Terminal::Trailing => Err("trailing bytes after observed terminal record".to_string()),
        Terminal::Mismatch => Err("observed terminal stream identity differs".to_string()),
        Terminal::Complete => Ok(row),
    }
}

#[cfg(verus_keep_ghost)]
pub(crate) type Chunks = Seq<(bool, Seq<u8>)>;

/// Project the same ordered prefix onto the two original streams and the
/// live forwarding history. Empty data frames still have a flush event.
pub(crate) open spec fn original(chunks: Chunks, stdout: bool) -> Seq<u8>
    decreases chunks.len(),
{
    if chunks.len() == 0 { Seq::empty() } else {
        let prior = original(chunks.drop_last(), stdout);
        if chunks.last().0 == stdout { prior + chunks.last().1 } else { prior }
    }
}

pub(crate) open spec fn forwarded<T>(before: Seq<Event<T>>, chunks: Chunks) -> Seq<Event<T>>
    decreases chunks.len(),
{
    if chunks.len() == 0 { before } else {
        let prior = forwarded(before, chunks.drop_last());
        let (stdout, bytes) = chunks.last();
        let kind = if stdout { 79u8 } else { 69u8 };
        data_event(prior.push(Event::Header(Ok((kind, bytes.len() as usize)))), stdout, bytes)
    }
}

/// Only an accepted terminal can release a record. Otherwise the trace
/// ends at the failing header, payload read, forward or terminal check.
pub(crate) open spec fn stopped<T,W: Wire<T>>(prefix: Seq<Event<T>>, after: Seq<Event<T>>,
    out: Seq<u8>, err: Seq<u8>, limit: usize, r: Result<(T, Vec<u8>, Vec<u8>), String>) -> bool
{
    (r matches Err(e) && after == prefix.push(Event::Header(Err(e))))
        || exists|kind:u8, size:usize| {
            let head = #[trigger] prefix.push(Event::Header(Ok((kind, size))));
            if kind == 84 {
                if size > 2097152 {
                    after == head && (r matches Err(e) && e@ == "oversize observed terminal record"@)
                } else {
                    match r {
                        Ok((row, a, b)) => a@ == out && b@ == err
                            && checked_end::<T,W>(head, after, size, out, err, Ok(row)),
                        Err(e) => checked_end::<T,W>(head, after, size, out, err, Err(e)),
                    }
                }
            } else if kind == 79 || kind == 69 {
                let used = if kind == 79 { out.len() } else { err.len() };
                if used + size > limit {
                    after == head && (r matches Err(e) && e@ == "observed output exceeds command limit"@)
                } else {
                    r matches Err(e) && data_error(head, after, kind == 79, size, e)
                }
            } else {
                after == head && (r matches Err(e) && e@ == "unknown observed command frame"@)
            }
        }
}

/// Consume a single response without collecting a second copy of its frames.
/// The returned buffers are precisely the two ordered projections of the
/// successfully forwarded prefix. The terminal never enters either buffer.
pub(crate) fn receive_frames<T,W: Wire<T>>(wire: &mut W, limit: usize)
    -> (result: Result<(T, Vec<u8>, Vec<u8>), String>)
    ensures exists|chunks: Chunks|
        original(chunks, true).len() <= limit && original(chunks, false).len() <= limit
        && stopped::<T,W>(#[trigger] forwarded(old(wire).trace(), chunks), final(wire).trace(),
            original(chunks, true), original(chunks, false), limit, result),
{
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let ghost mut chunks: Chunks = Seq::empty();
    loop
        invariant
            stdout@ == original(chunks, true), stderr@ == original(chunks, false),
            stdout.len() <= limit, stderr.len() <= limit,
            wire.trace() == forwarded(old(wire).trace(), chunks),
        decreases wire.unread(),
    {
        let ghost prefix = wire.trace();
        let ghost out = stdout@;
        let ghost err = stderr@;
        let (kind, size) = wire.header()?;
        let result = match frame(kind, size, stdout.len(), stderr.len(), limit) {
            Frame::Stdout => {
                match data(wire, true, &mut stdout, size) {
                    Err(e) => Err(e),
                    Ok(()) => {
                        proof {
                            let more = chunks.push((true, stdout@.skip(out.len() as int)));
                            assert(more.drop_last() =~= chunks);
                            chunks = more;
                        }
                        continue;
                    }
                }
            }
            Frame::Stderr => {
                match data(wire, false, &mut stderr, size) {
                    Err(e) => Err(e),
                    Ok(()) => {
                        proof {
                            let more = chunks.push((false, stderr@.skip(err.len() as int)));
                            assert(more.drop_last() =~= chunks);
                            chunks = more;
                        }
                        continue;
                    }
                }
            }
            Frame::TerminalLimit => Err("oversize observed terminal record".to_string()),
            Frame::OutputLimit => Err("observed output exceeds command limit".to_string()),
            Frame::Unknown => Err("unknown observed command frame".to_string()),
            Frame::Terminal => match finish(wire, size, stdout.as_slice(), stderr.as_slice()) {
                Ok(row) => Ok((row, stdout, stderr)),
                Err(e) => Err(e),
            },
        };
        assert(stopped::<T,W>(prefix, wire.trace(), out, err, limit, result));
        return result;
    }
}

}

#[cfg(not(verus_keep_ghost))]
use crate::{
    codec::decode,
    files::{resolve_program, sha256},
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    io::{Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::Duration,
};

#[cfg(not(verus_keep_ghost))]
pub const DESCRIPTORS: &str = "CHRONO_PROCESS_FDS";
#[cfg(not(verus_keep_ghost))]
/// Upper bound of each original stream in the v1 command protocol.
pub const MAX_OUTPUT_BYTES: usize = 64 * 1024 * 1024;

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize)]
pub struct CommandSpec {
    pub program: String,
    pub args: Vec<String>,
    pub env: BTreeMap<String, String>,
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
pub struct Observation {
    pub argv: Vec<String>,
    pub cwd: PathBuf,
    pub launcher_pid: Option<u32>,
    pub child_pid: Option<u32>,
    pub executable: PathBuf,
    pub sha256: String,
    pub environment_digest: String,
    pub exit_signal: Option<i32>,
    pub exit_code: i32,
    pub failure: Option<String>,
    pub stdout_complete: bool,
    pub stderr_complete: bool,
    stdout_size: usize,
    stderr_size: usize,
    pub stdout_sha256: String,
    pub stderr_sha256: String,
    #[serde(skip)]
    pub stdout_bytes: Vec<u8>,
    #[serde(skip)]
    pub stderr_bytes: Vec<u8>,
}

#[cfg(not(verus_keep_ghost))]
pub struct ProcessForward<'a> {
    pub stdout: &'a mut (dyn Write + Send),
    pub stderr: &'a mut (dyn Write + Send),
}

#[cfg(not(verus_keep_ghost))]
struct Reader<'a, R> {
    input: R,
    forward: ProcessForward<'a>,
}

#[cfg(not(verus_keep_ghost))]
impl<R: Read> Wire<Observation> for Reader<'_, R> {
    // verus-boundary dd8521d421e2b85316508e7695bdc8995a72f74c74d8e2dad1c8a89025b67a4f Read one nine-byte header and decode its big-endian length from the process pipe.
    fn header(&mut self) -> Result<(u8, usize), String> {
        let mut header = [0; 9];
        self.input
            .read_exact(&mut header)
            .map_err(|e| format!("truncated observed command: {e}"))?;
        let size = usize::try_from(u64::from_be_bytes(header[1..].try_into().unwrap()))
            .map_err(|_| "frame length overflow")?;
        Ok((header[0], size))
    }

    // verus-boundary ee3701c98aa51b4ad9e1faefbdc56c279c8395c9cb43b0fc9a0c77f7c3c1ed42 Read directly into the newly reserved suffix of the selected stream.
    fn append(&mut self, bytes: &mut Vec<u8>, n: usize) -> Result<(), String> {
        let from = bytes.len();
        bytes.resize(from + n, 0);
        self.input
            .read_exact(&mut bytes[from..])
            .map_err(|e| e.to_string())
    }

    // verus-boundary 636aa744b5851b3c0717ecab25387f25c499694d6f85f018d560fb1e34be0cbe Write and flush the selected live output, preserving the first I/O error.
    fn forward(&mut self, stdout: bool, bytes: &[u8]) -> Result<(), String> {
        let live = if stdout {
            &mut self.forward.stdout
        } else {
            &mut self.forward.stderr
        };
        live.write_all(bytes)
            .and_then(|()| live.flush())
            .map_err(|e| e.to_string())
    }

    // verus-boundary fccc71fa7f6bc881ed04b3d91ec8e25c9912e51e88802eb9cc2da5103ea0304c Deserialize the bounded terminal and probe the pipe for a trailing byte.
    fn end(&mut self, n: usize) -> Result<(Observation, usize, usize, usize), String> {
        let mut bytes = vec![0; n];
        self.input
            .read_exact(&mut bytes)
            .map_err(|e| e.to_string())?;
        let row: Observation = decode(&bytes)?;
        let extra = self.input.read(&mut [0u8; 1]).map_err(|e| e.to_string())?;
        let (out, err) = (row.stdout_size, row.stderr_size);
        Ok((row, out, err, extra))
    }

    // verus-boundary 0a7236d5884b98387de6070ad2aa9cc1fe0f9c765e4cfef1af498ed175bd4c8d Compute both native SHA-256 digests and compare to the decoded terminal fields.
    fn digests(row: &Observation, out: &[u8], err: &[u8]) -> bool {
        stream_digests(
            &sha256(out),
            &sha256(err),
            &row.stdout_sha256,
            &row.stderr_sha256,
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 68111a1cfd3de9394fb16867b9cffc3f8379c72a4df9e5af97d5d2f198af9982 Attach the verified original buffers to the decoded process observation.
fn receive(
    input: impl Read,
    limit: usize,
    forward: ProcessForward<'_>,
) -> Result<Observation, String> {
    let (mut row, out, err) = receive_frames(&mut Reader { input, forward }, limit)?;
    row.stdout_bytes = out;
    row.stderr_bytes = err;
    Ok(row)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 68f66a14680b6587879a6a7029e5f520573d4fb8e4838e54e38201b3aedce1ab Supply native program lookup, stream forwarding and process observation.
pub fn run_process_observed(
    root: &Path,
    spec: &CommandSpec,
    input: &[u8],
    digest: &str,
) -> Result<Observation, String> {
    run_process_observed_for(
        root,
        spec,
        input,
        digest,
        Duration::from_secs(spec.timeout_seconds),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f68456675f3d5c2ff22d532507b7b957eacb054603a11f1d585465b67235c0a8 Supply native program lookup, stream forwarding and process observation.
pub fn run_process_observed_for(
    root: &Path,
    spec: &CommandSpec,
    input: &[u8],
    digest: &str,
    timeout: Duration,
) -> Result<Observation, String> {
    run_process_observed_forwarded_for(
        root,
        spec,
        input,
        digest,
        timeout,
        ProcessForward {
            stdout: &mut std::io::sink(),
            stderr: &mut std::io::sink(),
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ddcd5b7ad16a4bf553dfdc0d10e4ed33601b361988c5e874c6b684e1159595d6 Supply native program lookup, stream forwarding and process observation.
pub fn run_process_observed_forwarded_for(
    root: &Path,
    spec: &CommandSpec,
    input: &[u8],
    digest: &str,
    timeout: Duration,
    forward: ProcessForward<'_>,
) -> Result<Observation, String> {
    observe_with_search(root, spec, input, digest, timeout, None, forward)
}

#[cfg(not(verus_keep_ghost))]
/// A caller with an explicit host tool environment can select the installed owner independently
/// of PATH supplied to the business child.
// verus-boundary d056fbb58ed75c0498125deebecc6ff5c3fd20748a2b16135125895f0a5a5680 Supply native program lookup, stream forwarding and process observation.
pub(crate) fn observe_with_search(
    root: &Path,
    spec: &CommandSpec,
    input: &[u8],
    digest: &str,
    timeout: Duration,
    search: Option<&str>,
    forward: ProcessForward<'_>,
) -> Result<Observation, String> {
    let runner = resolve_program(root, "chrono-harness", search)?;
    let mut header = serde_json::to_vec(
        &serde_json::json!({"command":spec,"expected_sha256":digest,"timeout":timeout}),
    )
    .map_err(|e| e.to_string())?;
    header.push(b'\n');
    let mut child = Command::new(runner)
        .arg("observed-command-v1")
        .env_remove(chrono_bulk::ENV)
        .current_dir(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    let launcher = child.id();
    let mut sender = child.stdin.take().unwrap();
    let output = child.stdout.take().unwrap();
    let mut diagnostic = child.stderr.take().unwrap();
    let (received, sent, diagnostics) = std::thread::scope(|scope| {
        let write = scope.spawn(move || {
            sender
                .write_all(&header)
                .and_then(|()| sender.write_all(input))
        });
        let read = scope.spawn(move || {
            let mut bytes = vec![];
            diagnostic.read_to_end(&mut bytes).map(|_| bytes)
        });
        let received = receive(output, spec.output_limit_bytes, forward);
        (received, write.join(), read.join())
    });
    let status = child.wait().map_err(|e| e.to_string())?;
    let diagnostics = diagnostics
        .map_err(|_| "observed diagnostic reader panicked")?
        .map_err(|e| e.to_string())?;
    if !status.success() {
        return Err(format!(
            "observed-command-v1 {status}: {}",
            String::from_utf8_lossy(&diagnostics).trim_end()
        ));
    }
    sent.map_err(|_| "observed input writer panicked")?
        .map_err(|e| e.to_string())?;
    let observed = received?;
    if observed.launcher_pid != Some(launcher)
        || observed.child_pid.is_none_or(|pid| pid == 0)
        || observed.sha256 != digest
    {
        return Err("observed process identity differs".into());
    }
    Ok(observed)
}

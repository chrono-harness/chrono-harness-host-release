//! Release-side client of the installed process owner.
#[cfg(verus_keep_ghost)]
use super::same_text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::same_text;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
// verus-boundary 155164a3b31c408037875519a0c535d7839445fb22c270fabe34758d8f91a1db Read captured process streams and native transport errors.
fn receive(
    mut input: impl Read,
    limit: usize,
    mut forward: ProcessForward<'_>,
) -> Result<Observation, String> {
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    loop {
        let mut header = [0; 9];
        input
            .read_exact(&mut header)
            .map_err(|e| format!("truncated observed command: {e}"))?;
        let size = usize::try_from(u64::from_be_bytes(header[1..].try_into().unwrap()))
            .map_err(|_| "frame length overflow")?;
        let (capture, live) = match frame(header[0], size, stdout.len(), stderr.len(), limit) {
            Frame::Stdout => (&mut stdout, &mut forward.stdout),
            Frame::Stderr => (&mut stderr, &mut forward.stderr),
            Frame::TerminalLimit => return Err("oversize observed terminal record".into()),
            Frame::OutputLimit => return Err("observed output exceeds command limit".into()),
            Frame::Terminal => {
                let mut bytes = vec![0; size];
                input.read_exact(&mut bytes).map_err(|e| e.to_string())?;
                let mut observed: Observation = decode(&bytes)?;
                let mut trailing = [0u8; 1];
                match terminal(
                    input.read(&mut trailing).map_err(|e| e.to_string())?,
                    stdout.len(),
                    stderr.len(),
                    observed.stdout_size,
                    observed.stderr_size,
                    || {
                        stream_digests(
                            &sha256(&stdout),
                            &sha256(&stderr),
                            &observed.stdout_sha256,
                            &observed.stderr_sha256,
                        )
                    },
                ) {
                    Terminal::Trailing => {
                        return Err("trailing bytes after observed terminal record".into());
                    }
                    Terminal::Mismatch => {
                        return Err("observed terminal stream identity differs".into());
                    }
                    Terminal::Complete => (),
                }
                observed.stdout_bytes = stdout;
                observed.stderr_bytes = stderr;
                return Ok(observed);
            }
            Frame::Unknown => return Err("unknown observed command frame".into()),
        };
        let from = capture.len();
        capture.resize(from + size, 0);
        input
            .read_exact(&mut capture[from..])
            .map_err(|e| e.to_string())?;
        live.write_all(&capture[from..])
            .and_then(|()| live.flush())
            .map_err(|e| e.to_string())?;
    }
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
// verus-boundary 52b001b02f46f713cfb46658dba221ea53bec1b916e2078547557549d4f73ada Supply native program lookup, stream forwarding and process observation.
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

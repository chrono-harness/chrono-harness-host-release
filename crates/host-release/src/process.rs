//! 发布单元的实时原流。沿用现有描述符转交；辅助 IO 失败后仍排空两流、加入原进程。
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// The original retention error wins. Never open a stream under a failed directory.
pub(crate) fn open_retention<P: Copy, T, E, D, O>(
    root: P, relative: &str, create: D, open: O,
) -> (out: Result<T, E>)
    where D: FnOnce(P, &str) -> Result<(), E>,
        O: FnOnce(P, &str) -> Result<T, E>,
    requires
        create.requires((root, "processes")),
        create.ensures((root, "processes"), Ok(())) ==> open.requires((root, relative)),
    ensures match out {
        Ok(_) => create.ensures((root, "processes"), Ok(())) && open.ensures((root, relative), out),
        Err(e) => create.ensures((root, "processes"), Err(e))
            || (create.ensures((root, "processes"), Ok(())) && open.ensures((root, relative), out)),
    },
{
    create(root, "processes")?;
    open(root, relative)
}

/// Retention and forwarding are independent. Always attempt the second even
/// when the first fails so an auxiliary error cannot stop the original reader.
pub fn write_streams<T, U, E, A, B>(file: &mut Option<T>, sink: &mut Option<U>, retain: A, forward: B)
    -> (out: (Option<E>, Option<E>))
    where A: FnOnce(T) -> Result<T,E>, B: FnOnce(U) -> Result<U,E>,
    requires
        old(file).is_some() ==> retain.requires((old(file).unwrap(),)),
        old(sink).is_some() ==> forward.requires((old(sink).unwrap(),)),
    ensures
        old(file).is_none() ==> final(file).is_none() && out.0.is_none(),
        old(sink).is_none() ==> final(sink).is_none() && out.1.is_none(),
        old(file).is_some() ==> match out.0 {
            Some(e) => final(file).is_none() && retain.ensures((old(file).unwrap(),), Err(e)),
            None => final(file).is_some() && retain.ensures((old(file).unwrap(),), Ok(final(file).unwrap())),
        },
        old(sink).is_some() ==> match out.1 {
            Some(e) => final(sink).is_none() && forward.ensures((old(sink).unwrap(),), Err(e)),
            None => final(sink).is_some() && forward.ensures((old(sink).unwrap(),), Ok(final(sink).unwrap())),
        },
{
    let retained = match file.take() {
        None => None,
        Some(f) => match retain(f) {
            Ok(f) => { *file = Some(f); None },
            Err(e) => Some(e),
        },
    };
    let forwarded = match sink.take() {
        None => None,
        Some(w) => match forward(w) {
            Ok(w) => { *sink = Some(w); None },
            Err(e) => Some(e),
        },
    };
    (retained, forwarded)
}

/// A writer failure is reported without shortening the reader's consumed count.
pub fn record_writes(failures: &mut Vec<String>, count: usize,
    retention: Option<String>, forwarding: Option<String>) -> (consumed: usize)
    ensures consumed == count,
        final(failures)@ == {
            let prior = match retention { Some(e) => old(failures)@.push(e), None => old(failures)@ };
            match forwarding { Some(e) => prior.push(e), None => prior }
        },
{
    if let Some(e) = retention { failures.push(e); }
    if let Some(e) = forwarding { failures.push(e); }
    count
}

pub(crate) fn retained_path(path: String, stored: bool, complete: bool) -> (out: Option<String>)
    ensures out == if stored && complete { Some(path) } else { None },
{
    if stored && complete { Some(path) } else { None }
}

/// Negative receipt exit codes encode signals; absent or invalid owner status is unknown.
pub fn child_status(signal: Option<i32>, code: i32) -> (status: Option<i32>)
    ensures status == match signal {
        Some(s) => if 1 <= s <= 127 { Some((-s) as i32) } else { None },
        None => if 0 <= code <= 255 { Some(code) } else { None },
    }, status is Some ==> -127 <= status.unwrap() <= 255,
{
    match signal {
        Some(s) if 1 <= s && s <= 127 => Some(-s),
        None if 0 <= code && code <= 255 => Some(code),
        _ => None,
    }
}

fn capture_failed(failures: usize, stdout_complete: bool, stdout_errors: usize,
    stderr_complete: bool, stderr_errors: usize) -> (failed: bool)
    ensures !failed == (failures == 0 && stdout_complete && stdout_errors == 0
        && stderr_complete && stderr_errors == 0),
{
    failures > 0 || stream_failed(stdout_complete, stdout_errors)
        || stream_failed(stderr_complete, stderr_errors)
}

pub fn stream_failed(complete: bool, failures: usize) -> (failed: bool)
    ensures failed == (!complete || failures > 0),
{ !complete || failures > 0 }

/// Incomplete reads take precedence over a failed attempt to retain the bytes.
pub(crate) fn stream_status(complete: bool, retained: bool) -> (status: Option<&'static str>)
    ensures status == if !complete { Some("incomplete") }
        else if !retained { Some("unavailable") } else { None },
{
    if !complete { Some("incomplete") }
    else if !retained { Some("unavailable") }
    else { None }
}

}

#[cfg(verus_keep_ghost)]
use super as policy;
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe as policy;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs::{self, OpenOptions},
    io::{self, Write},
    path::Path,
    time::{Instant, SystemTime, UNIX_EPOCH},
};

#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct CapturedStream {
    pub bytes: Vec<u8>,
    pub path: Option<String>,
    pub failures: Vec<String>,
    pub complete: bool,
}

verus! {
pub(crate) enum StreamPayload<'a> {
    Path(&'a str),
    Inline(&'a [String]),
}

impl CapturedStream {
    /// Both the summary and any inline payload use the same captured bytes.
    pub(crate) fn receipt_parts<'a>(&'a self)
        -> (out: (&'a [u8], Option<&'static str>, StreamPayload<'a>))
        ensures
            out.0@ == self.bytes@,
            out.1 == if !self.complete { Some("incomplete") }
                else if self.path.is_none() { Some("unavailable") } else { None },
            match self.path {
                Some(path) => out.2 matches StreamPayload::Path(name) && name@ == path@,
                None => out.2 matches StreamPayload::Inline(failures) && failures@ == self.failures@,
            },
    {
        let payload = match &self.path {
            Some(path) => StreamPayload::Path(path.as_str()),
            None => StreamPayload::Inline(self.failures.as_slice()),
        };
        (self.bytes.as_slice(), stream_status(self.complete, self.path.is_some()), payload)
    }
}
}

#[cfg(not(verus_keep_ghost))]
impl CapturedStream {
    /// 路径只引用实际写成的文件；保留失败时继续提供已观察的原字节。
    // verus-boundary af020c380ad63af2f92952739299645ad47d96289e80c4873084ac7321917235 Serialize the retained path or original bytes, diagnostics and verified stream status.
    pub fn receipt(&self) -> Value {
        let (bytes, status, payload) = self.receipt_parts();
        let mut value = json!({
            "size": bytes.len(),
            "sha256": crate::files::sha256(bytes),
        });
        match payload {
            StreamPayload::Path(path) => value["path"] = json!(path),
            StreamPayload::Inline(failures) => {
                value["error"] = json!(failures.join("; "));
                value["bytes"] = json!(bytes);
            }
        }
        if let Some(status) = status {
            value["status"] = json!(status);
        }
        value
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct CapturedProcess {
    pub pid: u32,
    pub argv: Vec<String>,
    pub cwd: String,
    pub started_ns: u128,
    pub finished_ns: Option<u128>,
    pub duration_seconds: f64,
    /// 与原配方一致：正常退出为 0..255，信号为负数；未知终态不填写成功。
    pub child_exit: Option<i32>,
    pub stdout: CapturedStream,
    pub stderr: CapturedStream,
    pub failures: Vec<String>,
    #[cfg(not(verus_keep_ghost))]
    pub observation: Value,
}

verus! {
impl CapturedProcess {
    pub open spec fn captured(&self) -> bool {
        self.failures@.len() == 0 && self.stdout.complete && self.stdout.failures@.len() == 0
            && self.stderr.complete && self.stderr.failures@.len() == 0
    }

    pub fn auxiliary_failed(&self) -> (failed: bool)
        ensures failed == !self.captured(),
    {
        capture_failed(self.failures.len(), self.stdout.complete, self.stdout.failures.len(),
            self.stderr.complete, self.stderr.failures.len())
    }

    pub fn exit_code(&self) -> (code: i32)
        ensures 0 <= code <= 255,
            (code == 0) == (self.child_exit == Some(0i32) && self.captured()),
            self.child_exit.is_none() ==> code == 2,
            self.child_exit.is_some() && (self.child_exit.unwrap() < -127
                || self.child_exit.unwrap() > 255) ==> code == 2,
            self.child_exit.is_some() && 0 < self.child_exit.unwrap() <= 255 ==>
                code == self.child_exit.unwrap(),
            self.child_exit.is_some() && -127 <= self.child_exit.unwrap() < 0 ==>
                code == 128 - self.child_exit.unwrap(),
    {
        if let Some(value) = self.child_exit {
            if value < -127 || value > 255 { return 2; }
        }
        policy::result_exit(self.child_exit, self.auxiliary_failed())
    }

    pub fn passed(&self) -> (ok: bool)
        ensures ok == (self.child_exit == Some(0i32) && self.captured()),
    {
        policy::passed(self.child_exit, self.auxiliary_failed())
    }
}
}

#[cfg(not(verus_keep_ghost))]
impl CapturedProcess {
    // verus-boundary 972f53e61e9354ac60b2801dad2317b9976edf38a71a0c6d343985dab27a7713 Serialize the captured command and streams into receipt JSON.
    pub fn receipt(&self, phase: &str, operation: Option<&str>) -> Value {
        json!({
            "phase": phase, "operation": operation,
            "argv": self.argv, "cwd": self.cwd, "pid": self.pid,
            "started_ns": self.started_ns, "finished_ns": self.finished_ns,
            "exit_code": self.child_exit,
            "stdout": self.stdout.receipt(), "stderr": self.stderr.receipt(),
            "observation": self.observation,
        })
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c67d33728ff08ccb88e0aa6ea74c83b2a2d566df39ac41d8729695a982ddc87e Read the process clock for capture timing.
fn timestamp() -> Result<u128, String> {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_nanos())
        .map_err(|error| error.to_string())
}

#[cfg(not(verus_keep_ghost))]
struct StreamWriter<W> {
    file: Option<std::fs::File>,
    relative: String,
    forward: Option<W>,
    failures: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
impl<W: Write> StreamWriter<W> {
    // verus-boundary 35ad4b7d93c1374996ae0b7e7c951117d81087a9576e169256e18fc527389a1e Implement native stream capture and retain writer failures.
    fn new(output: &Path, relative: String, forward: W) -> Self {
        let mut failures = Vec::new();
        let file = match open_retention(
            output,
            &relative,
            |output, parent| fs::create_dir_all(output.join(parent)),
            |output, relative| {
                OpenOptions::new()
                    .create_new(true)
                    .write(true)
                    .open(output.join(relative))
            },
        ) {
            Ok(file) => Some(file),
            Err(error) => {
                failures.push(format!("retention: {error}"));
                None
            }
        };
        Self {
            file,
            relative,
            forward: Some(forward),
            failures,
        }
    }

    // verus-boundary 2376f0d8583a041fb73039912420b8ae67292cae0e7e605cff2ebb1df936814a Observe flush failures and pass file availability and reader completion to retained_path.
    fn finish(mut self, bytes: Vec<u8>, complete: bool) -> CapturedStream {
        if let Some(file) = self.file.as_mut() {
            if let Err(error) = file.flush() {
                self.failures.push(format!("retention flush: {error}"));
                self.file = None;
            }
        }
        CapturedStream {
            bytes,
            path: retained_path(self.relative, self.file.is_some(), complete),
            failures: self.failures,
            complete,
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl<W: Write> Write for StreamWriter<W> {
    // verus-boundary 7b0b6e4e1093539c80ad624fd9cc0811b5c4c1c33ef4ba8c05bd4501d0dbe44a Supply writer callbacks to write_streams and original errors and length to record_writes.
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let (retention, forwarding) = write_streams(
            &mut self.file,
            &mut self.forward,
            |mut file| -> io::Result<_> {
                file.write_all(bytes)?;
                Ok(file)
            },
            |mut out| -> io::Result<_> {
                out.write_all(bytes)?;
                out.flush()?;
                Ok(out)
            },
        );
        Ok(record_writes(
            &mut self.failures,
            bytes.len(),
            retention.map(|error| format!("retention: {error}")),
            forwarding.map(|error| format!("forwarding: {error}")),
        ))
    }
    // verus-boundary 59b864887d118afab03a745e4e66878bb5f8ed718132c9e84d489cfba16b98b1 Implement native stream capture and retain writer failures.
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
/// Reuse the runner's bounded process owner, deadline, inherited capabilities and stream readers.
/// Output paths remain relative to the release output, which may lie outside the source clone.
// verus-boundary 3607bcc730ab50317ede8a91c068d2f8ef598ee7e4f8101ce013b0bdc6387204 Spawn and wait for the configured child process.
pub fn execute(
    root: &Path,
    spec: &crate::observed::CommandSpec,
    output: &Path,
    index: usize,
    timeout: std::time::Duration,
    stdout: impl Write + Send,
    stderr: impl Write + Send,
) -> Result<CapturedProcess, String> {
    let digest = crate::files::file_identity(Path::new(&spec.program))?.0;
    let mut stdout = StreamWriter::new(output, format!("processes/{index}.stdout"), stdout);
    let mut stderr = StreamWriter::new(output, format!("processes/{index}.stderr"), stderr);
    let started_ns = timestamp()?;
    let started = Instant::now();
    let original = crate::observed::run_process_observed_forwarded_for(
        root,
        spec,
        b"",
        &digest,
        timeout,
        crate::observed::ProcessForward {
            stdout: &mut stdout,
            stderr: &mut stderr,
        },
    )?;
    let child_exit = child_status(original.exit_signal, original.exit_code);
    let observation = json!({"launcher_pid":original.launcher_pid,"executable":original.executable,"sha256":original.sha256,"environment_digest":original.environment_digest,"exit_signal":original.exit_signal,"engine_exit_code":original.exit_code,"failure":original.failure,"timeout_ns":timeout.as_nanos(),"output_limit_bytes":spec.output_limit_bytes});
    let mut failures: Vec<String> = original.failure.into_iter().collect();
    if child_exit.is_none() {
        failures.push("unavailable terminal child status".into());
    }
    let finished_ns = match timestamp() {
        Ok(time) => Some(time),
        Err(error) => {
            failures.push(format!("finish timestamp: {error}"));
            None
        }
    };
    Ok(CapturedProcess {
        pid: original
            .child_pid
            .ok_or("missing original child identity")?,
        argv: original.argv,
        cwd: original
            .cwd
            .to_str()
            .ok_or("non UTF-8 release cwd")?
            .to_owned(),
        started_ns,
        finished_ns,
        duration_seconds: started.elapsed().as_secs_f64(),
        child_exit,
        stdout: stdout.finish(original.stdout_bytes, original.stdout_complete),
        stderr: stderr.finish(original.stderr_bytes, original.stderr_complete),
        failures,
        observation,
    })
}

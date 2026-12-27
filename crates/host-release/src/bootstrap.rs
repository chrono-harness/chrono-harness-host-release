//! Release consumes the original build producer's public report protocol.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub enum ReportReply {
    Decode(Vec<u8>),
    ObservationFailure(String),
    Unsuccessful(i32, Vec<u8>),
    Incomplete,
}

pub fn report_reply(
    failure: Option<String>, code: i32, stdout: Vec<u8>, stderr: Vec<u8>,
    stdout_complete: bool, stderr_complete: bool,
) -> (reply: ReportReply)
    ensures match reply {
        ReportReply::ObservationFailure(message) => failure == Some(message),
        ReportReply::Unsuccessful(status, bytes) =>
            failure is None && code != 0 && status == code && bytes == stderr,
        ReportReply::Incomplete =>
            failure is None && code == 0 && (!stdout_complete || !stderr_complete),
        ReportReply::Decode(bytes) =>
            failure is None && code == 0 && stdout_complete && stderr_complete && bytes == stdout,
    },
{
    if let Some(message) = failure {
        ReportReply::ObservationFailure(message)
    } else if code != 0 {
        ReportReply::Unsuccessful(code, stderr)
    } else if !stdout_complete || !stderr_complete {
        ReportReply::Incomplete
    } else {
        ReportReply::Decode(stdout)
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::execution::Environment;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize, de::DeserializeOwned};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, ffi::OsStr, path::Path};

#[cfg_attr(
    not(verus_keep_ghost),
    derive(Debug, PartialEq, Deserialize, Serialize)
)]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct SourceObservation {
    pub commit: Option<String>,
    pub tree: Option<String>,
    pub dirty: Option<bool>,
    pub error: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NativePlatform {
    pub system: String,
    pub machine: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Checkout {
    pub source: SourceObservation,
    pub platform: NativePlatform,
    pub report: String,
    pub summary: Summary,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Installation {
    pub path: String,
    pub sha256: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Summary {
    pub destinations: Vec<String>,
    pub installed: Vec<Installation>,
    pub streams: Vec<Value>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 795ee2b8bc9e5452d36701361053d948035670e84a969fa665cbe24b28176fcf Bind the installed bootstrap process to one chrono-bulk exchange and deserialize only after report_reply accepts the observed result.
pub fn query<T: DeserializeOwned>(
    root: &Path,
    environment: &Environment,
    request: &Value,
    timeout_seconds: u64,
) -> Result<T, String> {
    // The reader invokes local Git and the installed registration command.
    // Git uses the user's ignore/config paths when observing checkout cleanliness.
    let mut env = BTreeMap::new();
    for key in ["PATH", "HOME", "XDG_CONFIG_HOME"] {
        if let Some(value) = environment.get(OsStr::new(key)) {
            env.insert(
                key.to_owned(),
                value
                    .to_str()
                    .ok_or_else(|| format!("non-UTF8 {key}"))?
                    .to_owned(),
            );
        }
    }
    let search = env
        .get("PATH")
        .ok_or("missing PATH for bootstrap query")?
        .clone();
    let exe = crate::files::resolve_program(root, "chrono-host-bootstrap", Some(&search))?;
    let digest = crate::files::file_identity(&exe)?.0;
    let operation = "original-report-v1";
    let bytes = serde_json::to_vec(request).map_err(|e| e.to_string())?;
    let exchange = chrono_bulk::Exchange::new(
        operation,
        &bytes,
        crate::observed::MAX_OUTPUT_BYTES as u64,
        crate::observed::MAX_OUTPUT_BYTES as u64,
        chrono_bulk::MAX_BYTES,
        chrono_bulk::MAX_BYTES,
    )?;
    exchange.configure(&mut env);
    let spec = crate::observed::CommandSpec {
        program: exe
            .to_str()
            .ok_or("bootstrap executable path must be UTF-8")?
            .into(),
        args: vec![operation.into()],
        env,
        timeout_seconds,
        output_limit_bytes: crate::observed::MAX_OUTPUT_BYTES,
    };
    let result = crate::observed::observe_with_search(
        root,
        &spec,
        exchange.input(&bytes),
        &digest,
        std::time::Duration::from_secs(timeout_seconds),
        Some(&search),
        crate::observed::ProcessForward {
            stdout: &mut std::io::sink(),
            stderr: &mut std::io::sink(),
        },
    )?;
    drop(bytes);
    match report_reply(
        result.failure,
        result.exit_code,
        result.stdout_bytes,
        result.stderr_bytes,
        result.stdout_complete,
        result.stderr_complete,
    ) {
        ReportReply::Decode(bytes) => crate::codec::decode(&exchange.finish(bytes)?),
        ReportReply::ObservationFailure(message) => Err(message),
        ReportReply::Unsuccessful(status, stderr) => Err(format!(
            "bootstrap original report exited {status}: {}",
            String::from_utf8_lossy(&stderr).trim_end()
        )),
        ReportReply::Incomplete => Err("incomplete bootstrap original report".into()),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 745fae7e6fa15121748a20772b5267e025b47fc40a742a84b83a4527b50df384 Read the process directory and environment for bootstrap.
pub fn native_platform(timeout_seconds: u64) -> Result<NativePlatform, String> {
    query(
        &std::env::current_dir().map_err(|e| e.to_string())?,
        &std::env::vars_os().collect(),
        &json!({"operation":"platform"}),
        timeout_seconds,
    )
}

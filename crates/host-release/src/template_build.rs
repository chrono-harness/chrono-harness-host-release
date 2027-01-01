//! Build steps shared by binary release workflows. GitHub supplies the job environment.
use super::delivery;
#[cfg(verus_keep_ghost)]
use super::native_delivery::package_name;
#[cfg(not(verus_keep_ghost))]
use crate::delivery::package_name;
#[cfg(verus_keep_ghost)]
use super::process::child_status;
#[cfg(not(verus_keep_ghost))]
use crate::process::child_status;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
/// Distinguish read failures from invalid JSON without reinterpreting
/// either diagnostic. A failed read never reaches the decoder.
pub(crate) fn read_config<T,D>(raw:Result<Vec<u8>,String>, decode:D)
    -> (out:Result<T,(i32,String)>)
    where D:FnOnce(Vec<u8>)->Result<T,String>,
    requires raw matches Ok(bytes) ==> decode.requires((bytes,)),
    ensures match raw {
        Err(e) => out == Err((2,e)),
        Ok(bytes) => match out {
            Ok(value) => decode.ensures((bytes,),Ok(value)),
            Err((code,e)) => code == 5 && decode.ensures((bytes,),Err(e)),
        },
    },
{
    let bytes = match raw {
        Err(e) => return Err((2,e)),
        Ok(bytes) => bytes,
    };
    match decode(bytes) {
        Ok(value) => Ok(value),
        Err(e) => Err((5,e)),
    }
}

pub(crate) enum ConfigField<'a> {
    Null,
    Bool(bool),
    Text(&'a str),
    Other,
}

/// Null (including an absent key) and false fail without a diagnostic.
/// True and other non-string values retain their JSON spelling.
/// Only literal strings lose trailing LF bytes. The cut is always a UTF-8
/// boundary since every byte after it is an ASCII line feed.
pub(crate) fn field<'a>(value:ConfigField<'a>) -> (out:Result<Option<(&'a str,usize)>,(i32,String)>)
    ensures match value {
        ConfigField::Null => out matches Err((code,e)) && code == 1 && e@.len() == 0,
        ConfigField::Bool(enabled) => if enabled { out == Ok(None) }
            else { out matches Err((code,e)) && code == 1 && e@.len() == 0 },
        ConfigField::Other => out == Ok(None),
        ConfigField::Text(text) => out matches Ok(Some((original,end))) && original == text
            && end <= text.spec_bytes().len()
            && (end == 0 || text.spec_bytes()[end-1] != 10)
            && forall|i:int| end <= i < text.spec_bytes().len() ==> text.spec_bytes()[i] == 10,
    },
{
    match value {
        ConfigField::Null | ConfigField::Bool(false) => Err((1,String::new())),
        ConfigField::Bool(true) | ConfigField::Other => Ok(None),
        ConfigField::Text(text) => {
            let bytes = text.as_bytes();
            let mut end = bytes.len();
            while end > 0 && bytes[end-1] == 10
                invariant end <= bytes.len(),
                    forall|i:int| end <= i < bytes.len() ==> bytes@[i] == 10,
                decreases end,
            {
                end -= 1;
            }
            Ok(Some((text,end)))
        },
    }
}

pub enum Builder { Script, Cargo, InvalidManifest, InvalidBinary }

pub fn builder(declared: bool, manifest: bool, binary: bool) -> (choice: Builder)
    ensures
        (choice is Script) == !declared,
        (choice is InvalidManifest) == (declared && !manifest),
        (choice is InvalidBinary) == (declared && manifest && !binary),
        (choice is Cargo) == (declared && manifest && binary),
{
    if !declared { Builder::Script }
    else if !manifest { Builder::InvalidManifest }
    else if !binary { Builder::InvalidBinary }
    else { Builder::Cargo }
}

pub fn workflow_oid(bytes: &[u8]) -> (valid: bool)
    ensures valid == (bytes.len() == 40 && delivery::lower_hex(bytes@)),
{
    bytes.len() == 40 && delivery::hex_content(bytes).is_some()
}

pub fn self_asset(platform: &str) -> (asset: Option<&'static str>)
    ensures asset == if platform@ == "macos-aarch64"@ { Some("chrono-host-release-macos-aarch64") }
        else if platform@ == "linux-x86_64"@ { Some("chrono-host-release-linux-x86_64") }
        else if platform@ == "linux-aarch64"@ { Some("chrono-host-release-linux-aarch64") }
        else { None },
{
    if super::same_text(platform, "macos-aarch64") { Some("chrono-host-release-macos-aarch64") }
    else if super::same_text(platform, "linux-x86_64") { Some("chrono-host-release-linux-x86_64") }
    else if super::same_text(platform, "linux-aarch64") { Some("chrono-host-release-linux-aarch64") }
    else { None }
}

pub fn bound_status(same_head: bool) -> (result: i32)
    ensures result == if same_head { 0i32 } else { 1i32 },
{
    // The shell's final test compares command substitution stdout, even on a failing rev-parse.
    if same_head { 0 } else { 1 }
}

pub open spec fn asset_byte(b: u8) -> bool {
    48 <= b <= 57 || 65 <= b <= 90 || 97 <= b <= 122 || b == 45 || b == 95
}

pub open spec fn component_filename(bytes: Seq<u8>) -> bool {
    bytes.len() >= 7 && bytes.take(7) == seq![99u8,104,114,111,110,111,45]
        && forall|i: int| 7 <= i < bytes.len() ==> asset_byte(bytes[i])
}

fn valid_filename(bytes: &[u8]) -> (valid: bool)
    ensures valid == component_filename(bytes@),
{
    let prefix = [99u8,104,114,111,110,111,45];
    if bytes.len() < 7 || &bytes[..7] != prefix.as_slice() { return false; }
    for i in 7..bytes.len()
        invariant
            bytes.len() >= 7, bytes@.take(7) == seq![99u8,104,114,111,110,111,45],
            forall|j: int| 7 <= j < i ==> asset_byte(bytes@[j]),
    {
        let b = bytes[i];
        if !((48 <= b && b <= 57) || (65 <= b && b <= 90) || (97 <= b && b <= 122)
            || b == 45 || b == 95) {
            assert(!asset_byte(bytes@[i as int]));
            return false;
        }
    }
    true
}

pub open spec fn component_files(names: Seq<&str>) -> bool {
    names.len() > 0 && forall|i: int| 0 <= i < names.len()
        ==> component_filename((#[trigger] names[i]).spec_bytes())
}

pub fn launch_error_status(missing: bool) -> (status: i32)
    ensures status == if missing { 127i32 } else { 126i32 },
{
    if missing { 127 } else { 126 }
}

/// Unix reports a normal exit or a signal. Preserve the original fallback
/// when neither is available, and give an explicit status precedence.
pub(crate) open spec fn build_exit(code: Option<i32>, signal: Option<i32>) -> i32 {
    if code is Some { code.unwrap() }
    else if signal is Some { (128 + signal.unwrap()) as i32 }
    else { 128 }
}

pub(crate) open spec fn valid_exit(code: Option<i32>, signal: Option<i32>) -> bool {
    (code matches Some(n) ==> 0 <= n <= 255)
        && (signal matches Some(s) ==> 1 <= s <= 127)
}

pub(crate) fn build_status(code: Option<i32>, signal: Option<i32>) -> (out: i32)
    requires valid_exit(code, signal),
    ensures out == build_exit(code, signal), 0 <= out <= 255,
{
    let child = match code {
        Some(n) => child_status(None, n),
        None => match signal {
            Some(s) => child_status(Some(s), -1),
            None => return 128,
        },
    };
    super::result_exit(child, false)
}

/// Pass the same prepared command to exactly one operation. Inherited
/// stdout stays live and contributes no captured bytes to the caller.
pub(crate) fn invoke_command<T, E, C, I>(command: T, capture: bool, collect: C, inherit: I)
    -> (out: Result<(i32, Vec<u8>), E>)
    where C: FnOnce(T) -> Result<(Option<i32>, Option<i32>, Vec<u8>), E>,
          I: FnOnce(T) -> Result<(Option<i32>, Option<i32>), E>,
    requires
        capture ==> collect.requires((command,)),
        !capture ==> inherit.requires((command,)),
        forall|code: Option<i32>, signal: Option<i32>, bytes: Vec<u8>| capture
            && #[trigger] collect.ensures((command,), Ok((code, signal, bytes)))
            ==> valid_exit(code, signal),
        forall|code: Option<i32>, signal: Option<i32>| !capture
            && #[trigger] inherit.ensures((command,), Ok((code, signal)))
            ==> valid_exit(code, signal),
    ensures
        if capture {
            (out matches Err(e) && collect.ensures((command,), Err(e)))
            || exists|code: Option<i32>, signal: Option<i32>, bytes: Vec<u8>|
                #[trigger] collect.ensures((command,), Ok((code, signal, bytes)))
                && out == Ok((build_exit(code, signal), bytes))
        } else {
            (out matches Err(e) && inherit.ensures((command,), Err(e)))
            || exists|code: Option<i32>, signal: Option<i32>|
                #[trigger] inherit.ensures((command,), Ok((code, signal)))
                && (out matches Ok((status, bytes)) && status == build_exit(code, signal)
                    && bytes@.len() == 0)
        },
{
    if capture {
        let (code, signal, bytes) = collect(command)?;
        Ok((build_status(code, signal), bytes))
    } else {
        let (code, signal) = inherit(command)?;
        Ok((build_status(code, signal), Vec::new()))
    }
}

/// Open the probe streams in order and start the prepared command only
/// with both files. Keep the first native error and the observed child status.
pub(crate) fn probe_with_files<C, P, F, E, O, D, R>(
    command: C, stdout_path: P, stderr_path: P, open_stdout: O, open_stderr: D, start: R,
) -> (out: Result<i32, E>)
    where O: FnOnce(P) -> Result<F, E>, D: FnOnce(P) -> Result<F, E>,
        R: FnOnce(C, F, F) -> Result<(Option<i32>, Option<i32>), E>,
    requires
        open_stdout.requires((stdout_path,)),
        forall|stdout: F| #[trigger] open_stdout.ensures((stdout_path,), Ok(stdout))
            ==> open_stderr.requires((stderr_path,)),
        forall|stdout: F, stderr: F| open_stdout.ensures((stdout_path,), Ok(stdout))
            && open_stderr.ensures((stderr_path,), Ok(stderr))
            ==> #[trigger] start.requires((command, stdout, stderr)),
        forall|stdout: F, stderr: F, code: Option<i32>, signal: Option<i32>|
            open_stdout.ensures((stdout_path,), Ok(stdout))
            && open_stderr.ensures((stderr_path,), Ok(stderr))
            && #[trigger] start.ensures((command, stdout, stderr), Ok((code, signal)))
            ==> valid_exit(code, signal),
    ensures
        (out matches Err(e) && open_stdout.ensures((stdout_path,), Err(e)))
        || exists|stdout: F| #[trigger] open_stdout.ensures((stdout_path,), Ok(stdout)) && (
            (out matches Err(e) && open_stderr.ensures((stderr_path,), Err(e)))
            || exists|stderr: F| #[trigger] open_stderr.ensures((stderr_path,), Ok(stderr)) && (
                (out matches Err(e) && start.ensures((command, stdout, stderr), Err(e)))
                || exists|code: Option<i32>, signal: Option<i32>|
                    #[trigger] start.ensures((command, stdout, stderr), Ok((code, signal)))
                    && out == Ok(build_exit(code, signal))
            )
        ),
{
    let opened = open_stdout(stdout_path);
    assert(open_stdout.ensures((stdout_path,), opened));
    let stdout = opened?;
    assert(open_stdout.ensures((stdout_path,), Ok(stdout)));
    let opened = open_stderr(stderr_path);
    assert(open_stderr.ensures((stderr_path,), opened));
    let stderr = opened?;
    assert(open_stderr.ensures((stderr_path,), Ok(stderr)));
    let observation = start(command, stdout, stderr);
    assert(start.ensures((command, stdout, stderr), observation));
    let (code, signal) = observation?;
    assert(start.ensures((command, stdout, stderr), Ok((code, signal))));
    Ok(build_status(code, signal))
}

type ReleaseKeys = (&'static str, &'static str, &'static str);
type ReleaseValues = (String, String, String);

pub(crate) open spec fn release_keys(publishing: bool) -> ReleaseKeys {
    if publishing { ("GITHUB_REPOSITORY", "GITHUB_REF_NAME", "PRERELEASE") }
    else { ("PLATFORM", "CARGO_TARGET_DIR", "RUNNER_TEMP") }
}

fn release_environment_keys(publishing: bool) -> (keys: ReleaseKeys)
    ensures keys == release_keys(publishing),
{
    if publishing { ("GITHUB_REPOSITORY", "GITHUB_REF_NAME", "PRERELEASE") }
    else { ("PLATFORM", "CARGO_TARGET_DIR", "RUNNER_TEMP") }
}

#[verifier::prophetic]
pub(crate) open spec fn release_environment_ready<R,E>(
    keys: ReleaseKeys, read: R,
) -> bool
    where R: Fn(&'static str) -> Result<String, E>,
{
    read.requires((keys.0,))
    && (forall|first: String| #[trigger] read.ensures((keys.0,), Ok(first))
        ==> read.requires((keys.1,)))
    && (forall|first: String, second: String|
        #[trigger] read.ensures((keys.0,), Ok(first))
        && #[trigger] read.ensures((keys.1,), Ok(second))
        ==> read.requires((keys.2,)))
}

#[verifier::prophetic]
pub(crate) open spec fn release_environment_values<R,E>(
    keys: ReleaseKeys, read: R, values: ReleaseValues,
) -> bool
    where R: Fn(&'static str) -> Result<String, E>,
{
    read.ensures((keys.0,), Ok(values.0))
        && read.ensures((keys.1,), Ok(values.1))
        && read.ensures((keys.2,), Ok(values.2))
}

#[verifier::prophetic]
pub(crate) open spec fn release_environment_error<R,E>(
    keys: ReleaseKeys, read: R, error: E,
) -> bool
    where R: Fn(&'static str) -> Result<String, E>,
{
    read.ensures((keys.0,), Err(error))
        || exists|first: String| #[trigger] read.ensures((keys.0,), Ok(first)) && (
            read.ensures((keys.1,), Err(error))
            || exists|second: String| #[trigger] read.ensures((keys.1,), Ok(second))
                && read.ensures((keys.2,), Err(error)))
}

/// The two release entry points share the ordered reads and the original error.
fn read_release_environment<R,E>(keys: ReleaseKeys, read: &R)
    -> (out: Result<ReleaseValues, E>)
    where R: Fn(&'static str) -> Result<String, E>,
    requires release_environment_ready(keys, *read),
    ensures match out {
        Err(e) => release_environment_error(keys, *read, e),
        Ok(values) => release_environment_values(keys, *read, values),
    },
{
    let reply = read(keys.0);
    assert(read.ensures((keys.0,), reply));
    let first = reply?;
    assert(read.ensures((keys.0,), Ok(first)));
    let reply = read(keys.1);
    assert(read.ensures((keys.1,), reply));
    let second = reply?;
    assert(read.ensures((keys.1,), Ok(second)));
    let reply = read(keys.2);
    assert(read.ensures((keys.2,), reply));
    let third = reply?;
    assert(read.ensures((keys.2,), Ok(third)));
    Ok((first, second, third))
}

/// Only the complete publication inputs can dispatch the original names.
pub(crate) fn publish_from_environment<'a, R, P>(names: &'a [String], read: R, publish: P)
    -> (out: Result<i32, String>)
    where R: Fn(&'static str) -> Result<String, String>,
          P: FnOnce(String, String, String, &'a [String]) -> Result<i32, String>,
    requires
        release_environment_ready(release_keys(true), read),
        forall|values: ReleaseValues| #[trigger] release_environment_values(release_keys(true), read, values)
            ==> publish.requires((values.0, values.1, values.2, names)),
    ensures
        (out matches Err(e) && release_environment_error(release_keys(true), read, e))
        || exists|values: ReleaseValues| #[trigger] release_environment_values(release_keys(true), read, values)
            && publish.ensures((values.0, values.1, values.2, names), out),
{
    let values = read_release_environment(release_environment_keys(true), &read)?;
    assert(release_environment_values(release_keys(true), read, values));
    publish(values.0, values.1, values.2, names)
}

pub(crate) open spec fn self_release_publishing(operation: &str) -> bool {
    operation@ == "publish-self-release"@
}

/// Select the actual self-release continuation before reading its inputs.
pub(crate) fn self_release_from_environment<R, S, P>(
    operation: &str, read: R, stage: S, publish: P,
) -> (out: Result<i32, String>)
    where R: Fn(&'static str) -> Result<String, String>,
        S: FnOnce(String, String, String) -> Result<i32, String>,
        P: FnOnce(String, String, String) -> Result<i32, String>,
    requires
        release_environment_ready(release_keys(self_release_publishing(operation)), read),
        forall|values: ReleaseValues| #[trigger]
            release_environment_values(release_keys(self_release_publishing(operation)), read, values)
            ==> if self_release_publishing(operation) {
                publish.requires((values.0, values.1, values.2))
            } else {
                stage.requires((values.0, values.1, values.2))
            },
    ensures
        (out matches Err(e) && release_environment_error(
            release_keys(self_release_publishing(operation)), read, e))
        || exists|values: ReleaseValues| #[trigger]
            release_environment_values(release_keys(self_release_publishing(operation)), read, values)
            && if self_release_publishing(operation) {
                publish.ensures((values.0, values.1, values.2), out)
            } else {
                stage.ensures((values.0, values.1, values.2), out)
            },
{
    let publishing = super::same_text(operation, "publish-self-release");
    let values = read_release_environment(release_environment_keys(publishing), &read)?;
    assert(release_environment_values(release_keys(publishing), read, values));
    if publishing {
        publish(values.0, values.1, values.2)
    } else {
        stage(values.0, values.1, values.2)
    }
}

/// Only admitted requests may truncate SHA256SUMS. An open error or
/// nonzero checksum status stops the release before publication.
pub fn publish_components<'a, 'b, C, P>(repo: &'a str, tag: &'a str, preview: &str,
    names: &'b [&'a str], checksum: C, publish: P) -> (out: Result<i32, String>)
    where C: FnOnce(&'b [&'a str]) -> Result<i32, String>, P: FnOnce(Vec<&'a str>) -> i32,
    requires
        (preview@ == "true"@ || preview@ == "false"@) && component_files(names@)
            ==> checksum.requires((names,)),
        forall|args: Vec<&'a str>| (preview@ == "true"@ || preview@ == "false"@)
            && component_files(names@) && checksum.ensures((names,), Ok(0i32))
            && args@ == release_argv(repo, tag, preview@ == "true"@, names)
            ==> #[trigger] publish.requires((args,)),
    ensures
        if preview@ != "true"@ && preview@ != "false"@ {
            out is Err && out.unwrap_err()@ == "invalid source job prerelease output"@
        } else if !component_files(names@) {
            out is Err && out.unwrap_err()@ == "expected component asset filenames"@
        } else {
            (out != Ok(0i32) && checksum.ensures((names,), out)) ||
            (out is Ok && checksum.ensures((names,), Ok(0i32)) &&
                exists|args: Vec<&'a str>| args@ == release_argv(repo, tag, preview@ == "true"@, names)
                    && #[trigger] publish.ensures((args,), out.unwrap()))
        },
{
    let prerelease = super::same_text(preview, "true");
    if !prerelease && !super::same_text(preview, "false") {
        return Err("invalid source job prerelease output".to_string());
    }
    if !valid_components(names) { return Err("expected component asset filenames".to_string()); }
    let code = match checksum(names) {
        Err(error) => return Err(error),
        Ok(code) => code,
    };
    match publication_args(repo, tag, prerelease, names, code) {
        Err(status) => Ok(status),
        Ok(args) => {
            let status = publish(args);
            assert(exists|v: Vec<&'a str>| v@ == release_argv(repo, tag, prerelease, names)
                && #[trigger] publish.ensures((v,), status));
            Ok(status)
        },
    }
}

fn valid_components(names: &[&str]) -> (valid: bool)
    ensures valid == component_files(names@),
{
    if names.is_empty() { return false; }
    for i in 0..names.len()
        invariant
            names.len() > 0,
            forall|j: int| 0 <= j < i ==> component_filename((#[trigger] names@[j]).spec_bytes()),
    {
        if !valid_filename(names[i].as_bytes()) {
            assert(!component_filename(names@[i as int].spec_bytes()));
            assert(!component_files(names@));
            return false;
        }
    }
    true
}

pub open spec fn release_argv<'a>(repo: &'a str, tag: &'a str, preview: bool,
    assets: &[&'a str]) -> Seq<&'a str>
{
    seq!["release", "create", tag, "--repo", repo, "--verify-tag", "--title", tag,
        "--generate-notes", if preview { "--prerelease=true" } else { "--prerelease=false" }]
        + assets@ + seq!["SHA256SUMS"]
}

pub fn publication_args<'a>(repo: &'a str, tag: &'a str, preview: bool,
    assets: &[&'a str], checksum: i32) -> (result: Result<Vec<&'a str>, i32>)
    ensures match result {
        Err(code) => checksum != 0 && code == checksum,
        Ok(args) => checksum == 0 && args@ == release_argv(repo, tag, preview, assets),
    },
{
    if checksum != 0 { return Err(checksum); }
    let mode = if preview { "--prerelease=true" } else { "--prerelease=false" };
    let mut args = vec!["release", "create", tag, "--repo", repo, "--verify-tag",
        "--title", tag, "--generate-notes", mode];
    let ghost prefix = args@;
    let mut i = 0;
    while i < assets.len()
        invariant i <= assets.len(), args@ == prefix + assets@.take(i as int),
        decreases assets.len() - i,
    {
        args.push(assets[i]);
        assert(args@ =~= prefix + assets@.take(i + 1));
        i += 1;
    }
    args.push("SHA256SUMS");
    assert(args@ =~= prefix + assets@ + seq!["SHA256SUMS"]);
    Ok(args)
}

/// Each adapter returns the observed process status. A checksum failure makes
/// publication unreachable, even when the manifest was partially written.
pub fn publish_checked<'a, 'b, C, P>(repo: &'a str, tag: &'a str, preview: bool,
    assets: &'b [&'a str], checksum: C, publish: P) -> (status: i32)
    where C: FnOnce(&'b [&'a str]) -> i32, P: FnOnce(Vec<&'a str>) -> i32,
    requires
        checksum.requires((assets,)),
        forall|args: Vec<&'a str>| (checksum.ensures((assets,), 0i32)
            && args@ == release_argv(repo, tag, preview, assets))
            ==> #[trigger] publish.requires((args,)),
    ensures
        (status != 0 && checksum.ensures((assets,), status)) ||
        (checksum.ensures((assets,), 0i32) &&
            exists|args: Vec<&'a str>| args@ == release_argv(repo, tag, preview, assets)
                && #[trigger] publish.ensures((args,), status)),
{
    let code = checksum(assets);
    match publication_args(repo, tag, preview, assets, code) {
        Err(error) => error,
        Ok(args) => publish(args),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CargoStep { Compile, Exercise, Copy, Finished(i32) }

pub fn after_cargo_step(current: CargoStep, status: i32) -> (next: CargoStep)
    ensures next == match current {
        CargoStep::Finished(code) => CargoStep::Finished(code),
        CargoStep::Compile if status == 0 => CargoStep::Exercise,
        CargoStep::Exercise if status == 0 => CargoStep::Copy,
        _ => CargoStep::Finished(status),
    },
{
    match current {
        CargoStep::Finished(code) => CargoStep::Finished(code),
        _ if status != 0 => CargoStep::Finished(status),
        CargoStep::Compile => CargoStep::Exercise,
        CargoStep::Exercise => CargoStep::Copy,
        CargoStep::Copy => CargoStep::Finished(0),
    }
}
/// The original build script's Cargo, exercise and copy commands occupy lines 5-7.
pub fn script_spawn_error(step: CargoStep, missing: bool) -> (result: (u8, bool, i32))
    ensures result == match step {
        CargoStep::Compile => (5u8, missing, if missing { 127i32 } else { 126i32 }),
        CargoStep::Exercise => (6u8, false, if missing { 127i32 } else { 126i32 }),
        CargoStep::Copy => (7u8, missing, if missing { 127i32 } else { 126i32 }),
        CargoStep::Finished(code) => (0u8, false, code),
    },
{
    let status = if missing { 127 } else { 126 };
    match step {
        CargoStep::Compile => (5, missing, status),
        CargoStep::Exercise => (6, false, status),
        CargoStep::Copy => (7, missing, status),
        CargoStep::Finished(code) => (0, false, code),
    }
}

/// Bash 3 under errexit exits 1 when an explicit executable path is missing or denied.
pub fn script_path_status(bash3: bool, directory: bool, ordinary_status: i32) -> (code: i32)
    ensures code == if directory { 126 } else if bash3 { 1 } else { ordinary_status },
{
    if directory { 126 } else if bash3 { 1 } else { ordinary_status }
}

/// Carry the same command session and executable from compilation through
/// exercise to copy. The target is only required after a successful compile.
pub(crate) fn cargo_steps<C,P:Copy,B,X,W>(session:C, manifest:P, executable:Option<P>, artifact:P,
    compile:B, exercise:X, copy:W) -> (out:Result<i32,TemplateFailure>)
    where B:FnOnce(C,P)->Result<(C,i32),TemplateFailure>, X:FnOnce(C,P)->Result<(C,i32),TemplateFailure>,
        W:FnOnce(C,P,P)->Result<i32,TemplateFailure>,
    requires compile.requires((session,manifest)),
        forall|c:C| #[trigger] compile.ensures((session,manifest),Ok((c,0i32)))
            && executable is Some ==> exercise.requires((c,executable.unwrap())),
        forall|c:C,d:C| #[trigger] compile.ensures((session,manifest),Ok((c,0i32)))
            && executable is Some && #[trigger] exercise.ensures((c,executable.unwrap()),Ok((d,0i32)))
            ==> copy.requires((d,executable.unwrap(),artifact)),
    ensures (out matches Err(e) && compile.ensures((session,manifest),Err(e)))
        || exists|c:C,code:i32| #[trigger] compile.ensures((session,manifest),Ok((c,code))) && (
            if code != 0 { out == Ok(code) }
            else { match executable {
                None => out matches Err((1,e)) && e@ == "CARGO_TARGET_DIR: unbound variable"@,
                Some(program) => (out matches Err(e) && exercise.ensures((c,program),Err(e)))
                    || exists|d:C,status:i32| #[trigger] exercise.ensures((c,program),Ok((d,status))) &&
                        if status != 0 { out == Ok(status) } else { copy.ensures((d,program,artifact),out) },
            }}),
{
    let (session,status) = compile(session,manifest)?;
    if let CargoStep::Finished(code) = after_cargo_step(CargoStep::Compile,status) { return Ok(code); }
    let Some(program) = executable else { return Err((1,"CARGO_TARGET_DIR: unbound variable".to_string())); };
    let (session,status) = exercise(session,program)?;
    if let CargoStep::Finished(code) = after_cargo_step(CargoStep::Exercise,status) { return Ok(code); }
    copy(session,program,artifact)
}

#[derive(PartialEq, Eq)]
pub(crate) enum ScriptReason { Directory, Bash3Directory, MissingCommand, Native }

/// Only an explicit exercise path may query the filesystem to distinguish
/// a directory from the original native launch error.
pub(crate) fn script_launch_failure<D:FnOnce()->bool>(step:CargoStep, missing:bool, bash3:bool, is_dir:D)
    -> (out:(u8,i32,ScriptReason))
    requires step is Exercise ==> is_dir.requires(()),
    ensures out.0 == match step { CargoStep::Compile => 5u8, CargoStep::Exercise => 6u8, CargoStep::Copy => 7u8, _ => 0u8 },
        if step is Exercise {
            exists|directory:bool| #[trigger] is_dir.ensures((),directory)
                && out.1 == (if directory { 126i32 } else if bash3 { 1i32 } else if missing { 127i32 } else { 126i32 })
                && out.2 == (if directory && bash3 { ScriptReason::Bash3Directory }
                    else if directory { ScriptReason::Directory } else { ScriptReason::Native })
        } else {
            out.1 == (match step { CargoStep::Finished(code) => code, _ => if missing { 127i32 } else { 126i32 } })
                && out.2 == (if missing && (step is Compile || step is Copy) { ScriptReason::MissingCommand } else { ScriptReason::Native })
        },
{
    let (line, missing_command, ordinary) = script_spawn_error(step,missing);
    if matches!(step,CargoStep::Exercise) {
        let directory = is_dir();
        assert(is_dir.ensures((),directory));
        let status = script_path_status(bash3,directory,ordinary);
        let reason = if directory && bash3 { ScriptReason::Bash3Directory }
            else if directory { ScriptReason::Directory } else { ScriptReason::Native };
        (line,status,reason)
    } else {
        let reason = if missing_command { ScriptReason::MissingCommand } else { ScriptReason::Native };
        (line,ordinary,reason)
    }
}

/// Read the target only for an admitted five-argument invocation, retaining
/// each OS operand and the original Bash mode.
pub(crate) fn script_invocation<'a,P,T,R,D>(args:&'a [P], bash3:bool, read:R, dispatch:D)
    -> (out:Result<i32,String>)
    where R:FnOnce()->Option<T>, D:FnOnce((&'a P,&'a P,&'a P,&'a P,&'a P),Option<T>,bool)->i32,
    requires args.len() == 5 ==> read.requires(()),
        forall|target:Option<T>| args.len() == 5 && #[trigger] read.ensures((),target)
            ==> dispatch.requires(((&args[0],&args[1],&args[2],&args[3],&args[4]),target,bash3)),
    ensures if args.len() == 5 {
        exists|target:Option<T>,code:i32| #[trigger] read.ensures((),target)
            && #[trigger] dispatch.ensures(((&args[0],&args[1],&args[2],&args[3],&args[4]),target,bash3),code)
            && out == Ok(code)
    } else {
        out matches Err(e) && e@ == "expected build-template-binary --script LAUNCHER MANIFEST BINARY PLATFORM DESTINATION"@
    },
{
    if args.len() != 5 {
        return Err("expected build-template-binary --script LAUNCHER MANIFEST BINARY PLATFORM DESTINATION".to_string());
    }
    let target = read();
    Ok(dispatch((&args[0],&args[1],&args[2],&args[3],&args[4]),target,bash3))
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize))]
pub struct Receipt<'a> { pub id: &'a str, pub archive: &'a str, pub file: &'a str, pub run: &'a str, pub attempt: &'a str }

pub fn receipt_fields<'a>(id: &'a str, archive: &'a str, file: &'a str, run: &'a str, attempt: &'a str) -> (r: Receipt<'a>)
    ensures r.id@ == id@, r.archive@ == archive@, r.file@ == file@, r.run@ == run@, r.attempt@ == attempt@,
{
    Receipt { id, archive, file, run, attempt }
}

pub(crate) type TemplateFailure = (i32, String);

pub(crate) open spec fn output_keys() -> ReleaseKeys { ("GITHUB_OUTPUT", "OUTPUT_KEY", "ARTIFACT_ID") }
pub(crate) open spec fn artifact_keys() -> ReleaseKeys { ("ARCHIVE_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT") }

/// Each workflow entry gets only its original inputs. Resolving a missing
/// optional Cargo target belongs to the build, after its compile succeeds.
pub(crate) fn run_template<F,T,S,B,R>(operation:&str, read:F, target:T, bind:S, build:B, record:R)
    -> (out:Result<i32,TemplateFailure>)
    where F:Fn(&'static str)->Result<String,TemplateFailure>, T:FnOnce()->Option<String>,
        S:FnOnce(String)->i32, B:FnOnce(String,String,Option<String>)->Result<i32,TemplateFailure>,
        R:FnOnce(String,String,ReleaseValues,ReleaseValues)->Result<(),TemplateFailure>,
    requires
        if operation@ == "bind-template-source"@ { read.requires(("SOURCE_SHA",)) }
        else { read.requires(("RUNNER_TEMP",)) },
        forall|sha:String| operation@ == "bind-template-source"@ && #[trigger] read.ensures(("SOURCE_SHA",),Ok(sha))
            ==> bind.requires((sha,)),
        forall|temp:String| operation@ != "bind-template-source"@ && #[trigger] read.ensures(("RUNNER_TEMP",),Ok(temp))
            ==> read.requires(("PLATFORM",)),
        forall|temp:String,platform:String| operation@ == "build-template-binary"@
            && #[trigger] read.ensures(("RUNNER_TEMP",),Ok(temp)) && #[trigger] read.ensures(("PLATFORM",),Ok(platform))
            ==> target.requires(()),
        forall|temp:String,platform:String,cargo:Option<String>| operation@ == "build-template-binary"@
            && #[trigger] read.ensures(("RUNNER_TEMP",),Ok(temp)) && #[trigger] read.ensures(("PLATFORM",),Ok(platform))
            && #[trigger] target.ensures((),cargo) ==> build.requires((temp,platform,cargo)),
        forall|temp:String,platform:String| operation@ != "bind-template-source"@ && operation@ != "build-template-binary"@
            && #[trigger] read.ensures(("RUNNER_TEMP",),Ok(temp)) && #[trigger] read.ensures(("PLATFORM",),Ok(platform))
            ==> release_environment_ready(output_keys(),read),
        forall|temp:String,platform:String,dest:ReleaseValues| operation@ != "bind-template-source"@ && operation@ != "build-template-binary"@
            && #[trigger] read.ensures(("RUNNER_TEMP",),Ok(temp)) && #[trigger] read.ensures(("PLATFORM",),Ok(platform))
            && #[trigger] release_environment_values(output_keys(),read,dest) ==> release_environment_ready(artifact_keys(),read),
        forall|temp:String,platform:String,dest:ReleaseValues,artifact:ReleaseValues|
            operation@ != "bind-template-source"@ && operation@ != "build-template-binary"@
            && #[trigger] read.ensures(("RUNNER_TEMP",),Ok(temp)) && #[trigger] read.ensures(("PLATFORM",),Ok(platform))
            && #[trigger] release_environment_values(output_keys(),read,dest)
            && #[trigger] release_environment_values(artifact_keys(),read,artifact) ==> record.requires((temp,platform,dest,artifact)),
    ensures if operation@ == "bind-template-source"@ {
        (out matches Err(e) && read.ensures(("SOURCE_SHA",),Err(e)))
        || exists|sha:String| #[trigger] read.ensures(("SOURCE_SHA",),Ok(sha))
            && (out matches Ok(code) && bind.ensures((sha,),code))
    } else {
        (out matches Err(e) && read.ensures(("RUNNER_TEMP",),Err(e)))
        || exists|temp:String| #[trigger] read.ensures(("RUNNER_TEMP",),Ok(temp)) && (
            (out matches Err(e) && read.ensures(("PLATFORM",),Err(e)))
            || exists|platform:String| #[trigger] read.ensures(("PLATFORM",),Ok(platform)) &&
                if operation@ == "build-template-binary"@ {
                    exists|cargo:Option<String>| #[trigger] target.ensures((),cargo)
                        && build.ensures((temp,platform,cargo),out)
                } else {
                    (out matches Err(e) && release_environment_error(output_keys(),read,e))
                    || exists|dest:ReleaseValues| #[trigger] release_environment_values(output_keys(),read,dest) && (
                        (out matches Err(e) && release_environment_error(artifact_keys(),read,e))
                        || exists|artifact:ReleaseValues| #[trigger] release_environment_values(artifact_keys(),read,artifact)
                            && match out {
                                Ok(code) => code == 0 && record.ensures((temp,platform,dest,artifact),Ok(())),
                                Err(e) => record.ensures((temp,platform,dest,artifact),Err(e)),
                            })
                })
    },
{
    if super::same_text(operation,"bind-template-source") {
        let sha = read("SOURCE_SHA")?;
        return Ok(bind(sha));
    }
    let temp = read("RUNNER_TEMP")?;
    let platform = read("PLATFORM")?;
    if super::same_text(operation,"build-template-binary") {
        let cargo = target();
        return build(temp,platform,cargo);
    }
    let dest = read_release_environment(("GITHUB_OUTPUT","OUTPUT_KEY","ARTIFACT_ID"),&read)?;
    let artifact = read_release_environment(("ARCHIVE_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT"),&read)?;
    record(temp,platform,dest,artifact)?;
    Ok(0)
}

/// Bind the measured file to the producer. The append handle is opened only
/// after both the measurement and JSON encoding succeed.
pub(crate) fn record_artifact<P,H,F,M,E,O,W>(output:P, platform:&str, producer:[&str;5],
    binary:F, measure:M, encode:E, open:O, write:W) -> (out:Result<(),TemplateFailure>)
    where F:FnOnce()->Result<String,TemplateFailure>, M:FnOnce(String)->Result<String,TemplateFailure>,
        E:FnOnce(&str,&str,&String,&str,&str)->Result<String,TemplateFailure>, O:FnOnce(P)->Result<H,TemplateFailure>,
        W:FnOnce(H,&str,String)->Result<(),TemplateFailure>,
    requires binary.requires(()),
        forall|b:String,name:String| #[trigger] binary.ensures((),Ok(b)) && #[trigger] name@ == b@ + "-"@ + platform@
            ==> measure.requires((name,)),
        forall|b:String,name:String,digest:String| #[trigger] binary.ensures((),Ok(b)) && name@ == b@ + "-"@ + platform@
            && #[trigger] measure.ensures((name,),Ok(digest))
            ==> encode.requires((producer[1],producer[2],&digest,producer[3],producer[4])),
        forall|b:String,name:String,digest:String,json:String| #[trigger] binary.ensures((),Ok(b)) && name@ == b@ + "-"@ + platform@
            && #[trigger] measure.ensures((name,),Ok(digest))
            && #[trigger] encode.ensures((producer[1],producer[2],&digest,producer[3],producer[4]),Ok(json))
            ==> open.requires((output,)),
        forall|b:String,name:String,digest:String,json:String,h:H| #[trigger] binary.ensures((),Ok(b)) && name@ == b@ + "-"@ + platform@
            && #[trigger] measure.ensures((name,),Ok(digest))
            && #[trigger] encode.ensures((producer[1],producer[2],&digest,producer[3],producer[4]),Ok(json))
            && #[trigger] open.ensures((output,),Ok(h)) ==> write.requires((h,producer[0],json)),
    ensures (out is Err && binary.ensures((),Err(out->Err_0)))
        || exists|b:String,name:String| #[trigger] binary.ensures((),Ok(b)) && #[trigger] name@ == b@ + "-"@ + platform@ && (
            (out is Err && measure.ensures((name,),Err(out->Err_0)))
            || exists|digest:String| #[trigger] measure.ensures((name,),Ok(digest)) && (
                (out is Err && encode.ensures((producer[1],producer[2],&digest,producer[3],producer[4]),Err(out->Err_0)))
                || exists|json:String| #[trigger] encode.ensures((producer[1],producer[2],&digest,producer[3],producer[4]),Ok(json)) && (
                    (out is Err && open.ensures((output,),Err(out->Err_0)))
                    || exists|h:H| #[trigger] open.ensures((output,),Ok(h)) && write.ensures((h,producer[0],json),out)))),
{
    let b = binary()?;
    let name = package_name(b.as_str(),platform);
    let digest = measure(name)?;
    let json = encode(producer[1],producer[2],&digest,producer[3],producer[4])?;
    let handle = open(output)?;
    write(handle,producer[0],json)
}

pub(crate) fn template_completion(result:Result<i32,TemplateFailure>) -> (out:(i32,Option<String>))
    ensures out == match result {
        Ok(code) => (code,None),
        Err((code,message)) => (code,if message@.len() == 0 { None } else { Some(message) }),
    },
{
    match result {
        Ok(code) => (code,None),
        Err((code,message)) => (code,if message.is_empty() { None } else { Some(message) }),
    }
}
}

#[cfg(not(verus_keep_ghost))]
pub mod host {
    use super::{CargoStep, ScriptReason};
    use crate::{codec, files};
    use serde_json::Value;
    use std::{
        env,
        ffi::{OsStr, OsString},
        fs,
        io::{self, Write},
        os::unix::process::ExitStatusExt,
        path::Path,
        process::{Command, Stdio},
    };

    /// Only rev-parse stdout is captured. Both output streams of the host build remain live.
    pub type Invoke<'a> = dyn FnMut(&str, &[&str], bool) -> io::Result<(i32, Vec<u8>)> + 'a;

    // verus-boundary afe40bf220d2dd6c30f36fd06356b845a4f60ae7f103cb676ea4dffb257547e5 Supply the prepared process and raw exit, signal and captured stdout observations to invoke_command.
    fn invoke(program: &str, args: &[&str], capture: bool) -> io::Result<(i32, Vec<u8>)> {
        let mut command = Command::new(program);
        command.args(args);
        super::invoke_command(
            command,
            capture,
            |mut command| {
                let output = command
                    .stdin(Stdio::inherit())
                    .stderr(Stdio::inherit())
                    .output()?;
                Ok((output.status.code(), output.status.signal(), output.stdout))
            },
            |mut command| {
                let status = command.status()?;
                Ok((status.code(), status.signal()))
            },
        )
    }

    // verus-boundary 847f80a93ec7cc358ef739b2bd380c8fc83a64653db67eceeef0511e5cda1ab3 Execute the build process with its arguments and capture native output.
    fn execute(
        invoke: &mut Invoke<'_>,
        program: &str,
        args: &[&str],
        capture: bool,
    ) -> (i32, Vec<u8>) {
        match invoke(program, args, capture) {
            Ok(reply) => reply,
            Err(error) => {
                eprintln!("{program}: {error}");
                (
                    super::launch_error_status(error.kind() == io::ErrorKind::NotFound),
                    Vec::new(),
                )
            }
        }
    }

    // verus-boundary 4c734c4f0e90cd04212e934f22e03d1a30cb13efaeee32f8189e529b05fa99e5 Supply the local executable path and self-release client.
    pub fn stage_self_binary(
        platform: &str,
        target: &Path,
        temp: &Path,
        probe: &mut impl FnMut(&Path, &Path, &Path) -> io::Result<i32>,
        invoke: &mut Invoke<'_>,
    ) -> Result<i32, String> {
        let asset = super::self_asset(platform).ok_or("unknown host-release platform")?;
        let binary = target.join("release/chrono-host-release");
        let stderr = temp.join("error");
        let status = probe(&binary, &temp.join("out"), &stderr).map_err(|e| e.to_string())?;
        let status = execute(
            invoke,
            "cargo",
            &[
                "run",
                "--locked",
                "--quiet",
                "--manifest-path",
                "crates/host-release-tests/Cargo.toml",
                "--example",
                "release_observation",
                "--",
                &status.to_string(),
                stderr.to_str().ok_or("non-UTF-8 error path")?,
            ],
            false,
        )
        .0;
        if status != 0 {
            return Ok(status);
        }
        let dist = temp.join("dist");
        fs::create_dir(&dist).map_err(|e| e.to_string())?;
        fs::copy(binary, dist.join(asset)).map_err(|e| e.to_string())?;
        Ok(0)
    }

    // verus-boundary a27f966d0d494fdcf04f2bb1c69d9465d552b7163bccf4b8deee7e32096d140f Supply the local executable path and self-release client.
    pub fn publish_self_release(
        repo: &str,
        tag: &str,
        preview: &str,
        dist: &Path,
        invoke: &mut Invoke<'_>,
    ) -> Result<i32, String> {
        if !matches!(preview, "true" | "false") {
            return Err("invalid source job prerelease output".into());
        }
        let mut names = Vec::new();
        let mut sums = fs::File::create(dist.join("SHA256SUMS")).map_err(|e| e.to_string())?;
        for platform in ["macos-aarch64", "linux-x86_64", "linux-aarch64"] {
            let asset = super::self_asset(platform).ok_or("unknown host-release platform")?;
            let (digest, _) = files::file_identity(&dist.join(asset))?;
            writeln!(sums, "{digest}  {asset}").map_err(|e| e.to_string())?;
            names.push(asset);
        }
        sums.flush().map_err(|e| e.to_string())?;
        Ok(super::publish_checked(
            repo,
            tag,
            preview == "true",
            &names,
            |_| 0,
            |args| execute(invoke, "gh", &args, false).0,
        ))
    }

    // verus-boundary a9471cfa32f61db735358ff62fd28fb75467a52a121cd89dc901cda919ffafc1 Open SHA256SUMS for admitted components and observe checksum and release commands.
    pub fn publish_assets(
        repo: &str,
        tag: &str,
        preview: &str,
        names: &[&str],
        dist: &Path,
        checksum: &mut impl FnMut(&[&str], fs::File) -> io::Result<i32>,
        invoke: &mut Invoke<'_>,
    ) -> Result<i32, String> {
        let write_manifest = |args: &[&str]| {
            let file = fs::File::create(dist.join("SHA256SUMS"))
                .map_err(|e| format!("SHA256SUMS: {e}"))?;
            Ok(match checksum(args, file) {
                Ok(code) => code,
                Err(error) => {
                    eprintln!("sha256sum: {error}");
                    super::launch_error_status(error.kind() == io::ErrorKind::NotFound)
                }
            })
        };
        super::publish_components(repo, tag, preview, names, write_manifest, |args| {
            execute(invoke, "gh", &args, false).0
        })
    }

    // verus-boundary 7596f6ba8d62e909a27d5a8aa4792bb03b01d19288724e356e09546949726fb1 Supply workflow values and native checksum and release commands to publish_from_environment.
    pub fn run_publish_assets(names: &[String]) -> Result<i32, String> {
        let env = |name| env::var(name).map_err(|e| format!("{name}: {e}"));
        super::publish_from_environment(names, env, |repo, tag, preview, names| {
            publish_assets(
                &repo,
                &tag,
                &preview,
                &names.iter().map(String::as_str).collect::<Vec<_>>(),
                Path::new("."),
                &mut |args, file| {
                    let status = Command::new("sha256sum").args(args).stdout(file).status()?;
                    Ok(super::build_status(status.code(), status.signal()))
                },
                &mut invoke,
            )
        })
    }

    // verus-boundary c8c2112447f707bd9d64052071b0888bd41553dd2d5e8613a92294be86296ef8 Supply native environment reads, staging, and self-publication to the selected release route.
    pub fn run_self_release(operation: &str) -> Result<i32, String> {
        let env = |name| env::var(name).map_err(|e| format!("{name}: {e}"));
        super::self_release_from_environment(
            operation,
            env,
            |platform, target, temp| {
                stage_self_binary(
                    &platform,
                    Path::new(&target),
                    Path::new(&temp),
                    &mut |binary, stdout, stderr| {
                        super::probe_with_files(
                            Command::new(binary),
                            stdout,
                            stderr,
                            fs::File::create,
                            fs::File::create,
                            |mut command, stdout, stderr| {
                                let status = command.stdout(stdout).stderr(stderr).status()?;
                                Ok((status.code(), status.signal()))
                            },
                        )
                    },
                    &mut invoke,
                )
            },
            |repo, tag, preview| {
                publish_self_release(&repo, &tag, &preview, Path::new("."), &mut invoke)
            },
        )
    }

    // verus-boundary aa897cb6569684442179740fa9c701f53b1bdaa0ab962add55965ff8ee6a8d25 Read HEAD from Git and pass the observed bytes to bound_status.
    pub fn bind(source: &str, invoke: &mut Invoke<'_>) -> i32 {
        if !super::workflow_oid(source.as_bytes()) {
            return 1;
        }
        for args in [
            &["merge-base", "--is-ancestor", source, "HEAD"][..],
            &["checkout", "--detach", source],
        ] {
            let (status, _) = execute(invoke, "git", args, false);
            if status != 0 {
                return status;
            }
        }
        let (_, mut head) = execute(invoke, "git", &["rev-parse", "HEAD"], true);
        while head.last() == Some(&b'\n') {
            head.pop();
        }
        super::bound_status(head == source.as_bytes())
    }

    // verus-boundary 0318af1baf5035752ea47a9726e8a87954e12d3e066bd05d6f25948622faf434 Supply filesystem bytes and JSON decoding to read_config.
    fn read_config(config: &Path) -> Result<Value, (i32, String)> {
        super::read_config(fs::read(config).map_err(|e| e.to_string()), |bytes| {
            codec::json(&bytes)
        })
    }

    // verus-boundary 32dfa99741a071ed88928288e277d35a47f6dbff5a5c7691cc6389132f779c6a Project JSON types and materialize the selected text or JSON rendering.
    fn field(value: &Value, name: &str) -> Result<String, (i32, String)> {
        use super::ConfigField;
        let value = &value[name];
        let observed = match value {
            Value::Null => ConfigField::Null,
            Value::Bool(flag) => ConfigField::Bool(*flag),
            Value::String(text) => ConfigField::Text(text),
            _ => ConfigField::Other,
        };
        match super::field(observed)? {
            Some((text, end)) => Ok(text[..end].to_owned()),
            None => Ok(value.to_string()),
        }
    }

    /// Keep the shell's literal slash concatenation, including empty operands
    /// and repeated separators observable by the compiler, executable and cp.
    // verus-boundary d4102ec2cbde753a91e06324e7cf7db5dd1d8fafd57a5aa8827e4d8fec0de484 Extract build text or join the configured filesystem path.
    fn joined(parts: &[&OsStr]) -> OsString {
        let mut result = OsString::new();
        for part in parts {
            result.push(part);
        }
        result
    }

    // verus-boundary 5d9ce80457292edf51ff515d36ceef9744093e787356521bf6ddb14c9f2a9606 Invoke the configured Cargo or shell process with platform-specific arguments.
    fn cargo_build(
        manifest: &OsStr,
        binary: &OsStr,
        platform: &OsStr,
        destination: &OsStr,
        target: Option<&OsStr>,
        mut command: impl FnMut(CargoStep, &OsStr, &[&OsStr]) -> Result<i32, (i32, String)>,
    ) -> Result<i32, (i32, String)> {
        let executable = target.map(|target| joined(&[target, OsStr::new("/release/"), binary]));
        let artifact = joined(&[
            destination,
            OsStr::new("/"),
            binary,
            OsStr::new("-"),
            platform,
        ]);
        super::cargo_steps(
            &mut command,
            manifest,
            executable.as_deref(),
            artifact.as_os_str(),
            |command, manifest| {
                let code = command(
                    CargoStep::Compile,
                    OsStr::new("cargo"),
                    &[
                        OsStr::new("build"),
                        OsStr::new("--release"),
                        OsStr::new("--locked"),
                        OsStr::new("--manifest-path"),
                        manifest,
                    ],
                )?;
                Ok((command, code))
            },
            |command, program| {
                let code = command(CargoStep::Exercise, program, &[OsStr::new("--help")])?;
                Ok((command, code))
            },
            |command, program, output| {
                command(CargoStep::Copy, OsStr::new("cp"), &[program, output])
            },
        )
    }

    // verus-boundary dd28f9846ee7a6c824fea159a685660760c8549da2a2487d2637db6744cb8d05 Invoke the configured Cargo or shell process with platform-specific arguments.
    pub fn script_build(
        launcher: &OsStr,
        manifest: &OsStr,
        binary: &OsStr,
        platform: &OsStr,
        destination: &OsStr,
        target: Option<&OsStr>,
        invoke: &mut impl FnMut(&OsStr, &[&OsStr]) -> io::Result<i32>,
        stderr: &mut impl Write,
    ) -> i32 {
        script_build_for_bash(
            launcher,
            manifest,
            binary,
            platform,
            destination,
            target,
            false,
            invoke,
            stderr,
        )
    }

    // verus-boundary 3bb07895946c4a4a7cc3c9ae760368bbbb5a745bdc208335941885936126a6ea Invoke the configured Cargo or shell process with platform-specific arguments.
    pub fn script_build_for_bash(
        launcher: &OsStr,
        manifest: &OsStr,
        binary: &OsStr,
        platform: &OsStr,
        destination: &OsStr,
        target: Option<&OsStr>,
        bash3: bool,
        invoke: &mut impl FnMut(&OsStr, &[&OsStr]) -> io::Result<i32>,
        stderr: &mut impl Write,
    ) -> i32 {
        use std::os::unix::ffi::OsStrExt;
        let result = cargo_build(
            manifest,
            binary,
            platform,
            destination,
            target,
            |step, program, argv| {
                invoke(program, argv).or_else(|error| {
                    let missing = error.kind() == io::ErrorKind::NotFound;
                    let (line, status, reason) =
                        super::script_launch_failure(step, missing, bash3, || {
                            Path::new(program).is_dir()
                        });
                    let reason = match reason {
                        ScriptReason::Bash3Directory => "is a directory".to_owned(),
                        ScriptReason::Directory => "Is a directory".to_owned(),
                        ScriptReason::MissingCommand => "command not found".to_owned(),
                        ScriptReason::Native => {
                            let message = error.to_string();
                            match error.raw_os_error() {
                                Some(code) => message
                                    .trim_end_matches(&format!(" (os error {code})"))
                                    .to_owned(),
                                None => message,
                            }
                        }
                    };
                    let _ = stderr.write_all(launcher.as_bytes());
                    let _ = write!(stderr, ": line {line}: ");
                    let _ = stderr.write_all(program.as_bytes());
                    let _ = writeln!(stderr, ": {reason}");
                    Ok(status)
                })
            },
        );
        result.unwrap_or_else(|(code, message)| {
            let _ = stderr.write_all(launcher.as_bytes());
            let _ = writeln!(stderr, ": line 6: {message}");
            code
        })
    }

    // verus-boundary f5e2e68308b837453828d88e51929d91a3d8829be59a0e9c14cbac2d79bb970a Bind template arguments and the host command implementation.
    pub fn run_script(args: &[OsString]) -> Result<i32, String> {
        run_script_for_bash(args, false)
    }

    // verus-boundary b547c3d7fb45a7824a34585b2d6c00225b8a0171d8b2681a9fb0c5f609742f4d Supply the original script operands, optional OS target and observed child status to script_invocation.
    pub fn run_script_for_bash(args: &[OsString], bash3: bool) -> Result<i32, String> {
        super::script_invocation(
            args,
            bash3,
            || env::var_os("CARGO_TARGET_DIR"),
            |(launcher, manifest, binary, platform, destination), target, bash3| {
                script_build_for_bash(
                    launcher,
                    manifest,
                    binary,
                    platform,
                    destination,
                    target.as_deref(),
                    bash3,
                    &mut |program, argv| {
                        let status = Command::new(program).args(argv).status()?;
                        Ok(super::build_status(status.code(), status.signal()))
                    },
                    &mut io::stderr().lock(),
                )
            },
        )
    }

    // verus-boundary a5929919e0d60591226cefff07a6128856efe636d54eb04027806aee37e76552 Decode build configuration and invoke the program chosen by builder.
    pub fn build(
        config: &Path,
        dist: &Path,
        platform: &str,
        cargo_target: Option<&str>,
        invoke: &mut Invoke<'_>,
    ) -> Result<i32, (i32, String)> {
        fs::create_dir(dist).map_err(|e| (1, e.to_string()))?;
        let config = read_config(config)?;
        let destination = dist
            .to_str()
            .ok_or_else(|| (1, "non-UTF-8 distribution path".into()))?;
        let declared = config["build"].get("cargo_manifest");
        let manifest = declared.and_then(|v| v.as_str()).filter(|v| !v.is_empty());
        let binary = config["binary"]
            .as_str()
            .filter(|v| Path::new(v).file_name().and_then(|s| s.to_str()) == Some(*v));
        use super::Builder;
        match super::builder(declared.is_some(), manifest.is_some(), binary.is_some()) {
            Builder::InvalidManifest => {
                return Err((2, "build.cargo_manifest must name a Cargo manifest".into()));
            }
            Builder::InvalidBinary => {
                return Err((2, "binary must be an executable filename".into()));
            }
            Builder::Script => (),
            Builder::Cargo => {
                let (manifest, binary) = (manifest.unwrap(), binary.unwrap());
                return cargo_build(
                    OsStr::new(manifest),
                    OsStr::new(binary),
                    OsStr::new(platform),
                    OsStr::new(destination),
                    cargo_target.map(OsStr::new),
                    |_, program, args| {
                        // These values came from the UTF-8 release config and job environment.
                        let argv: Vec<&str> =
                            args.iter().map(|arg| arg.to_str().unwrap()).collect();
                        Ok(execute(invoke, program.to_str().unwrap(), &argv, false).0)
                    },
                );
            }
        }
        let build = field(&config, "build")?;
        Ok(execute(
            invoke,
            &format!("./{build}"),
            &[platform, destination],
            false,
        )
        .0)
    }

    pub struct Producer<'a> {
        pub platform: &'a str,
        pub key: &'a str,
        pub id: &'a str,
        pub archive: &'a str,
        pub run: &'a str,
        pub attempt: &'a str,
    }

    // verus-boundary e7f53912050fd2e0cc84dd7c6c5e37e1e4c8e57f30f80c40b334e48dfa250b79 Supply the real config field, artifact digest, JSON encoder and output appender to record_artifact.
    pub fn receipt(
        config: &Path,
        dist: &Path,
        output: &Path,
        producer: Producer<'_>,
    ) -> Result<(), (i32, String)> {
        super::record_artifact(
            output,
            producer.platform,
            [
                producer.key,
                producer.id,
                producer.archive,
                producer.run,
                producer.attempt,
            ],
            || field(&read_config(config)?, "binary"),
            |name| {
                files::file_identity(&dist.join(name))
                    .map(|(digest, _)| digest)
                    .map_err(|e| (1, e))
            },
            |id, archive, digest, run, attempt| {
                serde_json::to_string(&super::receipt_fields(id, archive, digest, run, attempt))
                    .map_err(|e| (1, e.to_string()))
            },
            |output| {
                fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(output)
                    .map_err(|e| (1, e.to_string()))
            },
            |mut output, key, json| {
                writeln!(output, "{key}={json}").map_err(|e| (1, e.to_string()))
            },
        )
    }

    // verus-boundary b6a6e99897b39064d65951c9858429b54a83d959a1597ae0bbafb3976d63a7c6 Supply the template environment and real bind, build and artifact receipt handlers to run_template.
    fn run_inner(operation: &str) -> Result<i32, (i32, String)> {
        let env = |name: &str| env::var(name).map_err(|_| (1, format!("{name}: unbound variable")));
        let config = Path::new(".chrono-harness/release.json");
        super::run_template(
            operation,
            env,
            || env::var("CARGO_TARGET_DIR").ok(),
            |sha| bind(&sha, &mut invoke),
            |temp, platform, target| {
                build(
                    config,
                    &Path::new(&temp).join("dist"),
                    &platform,
                    target.as_deref(),
                    &mut invoke,
                )
            },
            |temp, platform, (output, key, id), (archive, run, attempt)| {
                receipt(
                    config,
                    &Path::new(&temp).join("dist"),
                    Path::new(&output),
                    Producer {
                        platform: &platform,
                        key: &key,
                        id: &id,
                        archive: &archive,
                        run: &run,
                        attempt: &attempt,
                    },
                )
            },
        )
    }

    // verus-boundary 7dcee9a5393258761135e65003bc993ebf2ec2358fc7a9bcf014dedfa2100a3e Emit only the diagnostic selected by template_completion and return the original status.
    pub fn run(operation: &str) -> i32 {
        let (code, message) = super::template_completion(run_inner(operation));
        if let Some(message) = message {
            eprintln!("{message}");
        }
        code
    }
}

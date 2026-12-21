//! Adapter for the public Copier publish_pin.py command.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub open spec fn digits(s: Seq<u8>) -> bool {
    forall|i:int| 0 <= i < s.len() ==> 48 <= #[trigger] s[i] <= 57
}

fn all_digits(s: &[u8]) -> (ok: bool)
    ensures ok == digits(s@),
{
    let mut i = 0;
    while i < s.len()
        invariant i <= s.len(), forall|j:int| 0 <= j < i ==> 48 <= #[trigger] s@[j] <= 57,
        decreases s.len() - i,
    {
        if s[i] < 48 || s[i] > 57 { return false; }
        i += 1;
    }
    true
}

/// The caller split the part after the leading minus at the first decimal point.
pub fn negative_value(whole: &[u8], fraction: Option<&[u8]>) -> (valid: bool)
    ensures valid == (digits(whole@) && match fraction {
        None => whole.len() != 0,
        Some(f) => f.len() != 0 && digits(f@),
    }),
{
    all_digits(whole) && match fraction {
        None => !whole.is_empty(),
        Some(f) => !f.is_empty() && all_digits(f),
    }
}

pub open spec fn flag_prefix(flag: Seq<u8>, name: Seq<u8>) -> bool {
    name.len() <= flag.len() && forall|i:int| 0 <= i < name.len() ==>
        #[trigger] name[i] == flag[i]
}

fn begins_with(flag: &[u8], name: &[u8]) -> (ok: bool)
    ensures ok == flag_prefix(flag@, name@),
{
    if flag.len() < name.len() { return false; }
    let mut i = 0;
    while i < name.len()
        invariant i <= name.len() <= flag.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] name@[j] == flag@[j],
        decreases name.len() - i,
    {
        if flag[i] != name[i] { return false; }
        i += 1;
    }
    true
}

pub open spec fn abbreviations(flags: Seq<&[u8]>, name: Seq<u8>, n: nat) -> Seq<usize>
    decreases n
{
    if n == 0 { Seq::empty() }
    else {
        let prior = abbreviations(flags, name, (n-1) as nat);
        if flag_prefix(flags[n-1]@, name) { prior.push((n-1) as usize) } else { prior }
    }
}

/// Ambiguity diagnostics preserve every matching option in declaration order.
pub fn matching_flags(flags: &[&[u8]], name: &[u8]) -> (indices: Vec<usize>)
    ensures indices@ == abbreviations(flags@, name@, flags.len() as nat),
        forall|j:int| 0 <= j < indices.len() ==> #[trigger] indices@[j] < flags.len(),
{
    let mut indices = Vec::new();
    let mut i = 0;
    while i < flags.len()
        invariant i <= flags.len(), indices@ == abbreviations(flags@, name@, i as nat),
            forall|j:int| 0 <= j < indices.len() ==> #[trigger] indices@[j] < flags.len(),
        decreases flags.len() - i,
    {
        if begins_with(flags[i], name) { indices.push(i); }
        i += 1;
    }
    indices
}

#[derive(Debug, PartialEq, Eq)]
pub enum FlagKind { Operand, Unknown, Unique(usize), Ambiguous }

pub fn flag_kind(matches: &[usize], spaced: bool) -> (kind: FlagKind)
    ensures
        (kind is Operand) == (matches.len() == 0 && spaced),
        (kind is Unknown) == (matches.len() == 0 && !spaced),
        (kind is Unique) == (matches.len() == 1),
        kind matches FlagKind::Unique(i) ==> i == matches@[0],
        (kind is Ambiguous) == (matches.len() > 1),
{
    if matches.len() > 1 { FlagKind::Ambiguous }
    else if matches.len() == 1 { FlagKind::Unique(matches[0]) }
    else if spaced { FlagKind::Operand }
    else { FlagKind::Unknown }
}

#[derive(Debug, PartialEq, Eq)]
pub enum OptionValue { TakeInline, TakeNext, Flag, Missing, Unexpected }

/// The legacy CLI treats a separate option as a boundary, even when a value is required.
pub fn option_value(takes_value: bool, inline: bool, following_operand: bool) -> (result: OptionValue)
    ensures
        (result is TakeInline) == (takes_value && inline),
        (result is TakeNext) == (takes_value && !inline && following_operand),
        (result is Missing) == (takes_value && !inline && !following_operand),
        (result is Flag) == (!takes_value && !inline),
        (result is Unexpected) == (!takes_value && inline),
{
    if !takes_value {
        if inline { OptionValue::Unexpected } else { OptionValue::Flag }
    } else if inline {
        OptionValue::TakeInline
    } else if following_operand {
        OptionValue::TakeNext
    } else {
        OptionValue::Missing
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum ApiOutcome { Json, Patched, Absent, Rejected }

pub fn api_outcome(success: bool, patch: bool, optional: bool, http_404: bool) -> (out: ApiOutcome)
    ensures
        (out is Json) == (success && !patch),
        (out is Patched) == (success && patch),
        (out is Absent) == (!success && !patch && optional && http_404),
        (out is Rejected) == (!success && (patch || !optional || !http_404)),
{
    if success {
        if patch { ApiOutcome::Patched } else { ApiOutcome::Json }
    } else if !patch && optional && http_404 { ApiOutcome::Absent } else { ApiOutcome::Rejected }
}

/// Python consumes repeated short help flags; a following dash starts an explicit
/// value and is rejected before any of the queued flags can print help.
pub fn short_help_value(tail: &[u8]) -> (at: Option<usize>)
    ensures
        at == Some(1usize) || at is None || at.unwrap() < tail.len(),
        tail.len() > 0 && tail@[0] == 61u8 ==> at == Some(1usize),
        forall|i:int| 0 <= i < tail.len() && tail@[i] == 45u8
            && (forall|j:int| 0 <= j < i ==> tail@[j] == 104u8) ==> at == Some(i as usize),
        at is Some ==> (tail.len() > 0 && tail@[0] == 61u8) ||
            (at.unwrap() < tail.len() && tail@[at.unwrap() as int] == 45u8 &&
             forall|j:int| 0 <= j < at.unwrap() ==> tail@[j] == 104u8),
{
    if tail.len() > 0 && tail[0] == 61u8 { return Some(1); }
    let mut i = 0;
    while i < tail.len() && tail[i] == 104u8
        invariant i <= tail.len(), forall|j:int| 0 <= j < i ==> tail@[j] == 104u8,
        decreases tail.len() - i,
    { i += 1; }
    if i < tail.len() && tail[i] == 45u8 { Some(i) } else { None }
}

pub fn public_result(success: bool) -> (code: i32)
    ensures code == if success { 0i32 } else { 1i32 },
{ if success { 0 } else { 1 } }

pub fn help_indent(width: usize) -> (indent: usize)
    ensures 4 <= indent <= 24,
        indent == if width <= 24 { 4usize } else if width >= 44 { 24usize } else { (width - 20) as usize },
{
    if width <= 24 { 4 } else if width >= 44 { 24 } else { width - 20 }
}
}

#[cfg(not(verus_keep_ghost))]
pub mod host {
    use super::super::component_pin::host::{ComponentApi, Request, publish_component};
    use super::{ApiOutcome, api_outcome};
    use super::{
        FlagKind, OptionValue, flag_kind, help_indent, matching_flags, negative_value, option_value,
    };
    use serde_json::Value;
    use std::path::Path;
    use std::{
        io::{self, Read, Seek, Write},
        process::{Command, Stdio},
        time::Duration,
    };

    #[derive(Debug)]
    pub struct Failure {
        class: &'static str,
        reason: String,
        http_reason: Option<String>,
        native: Option<String>,
        frames: Vec<&'static str>,
        json_source: Option<String>,
        child: Option<(i32, Vec<String>)>,
        undecodable: Option<Vec<u8>>,
    }

    impl Failure {
        // verus-boundary d5dc05f405bb934bb6c489cb9cfee9ed81e8cf789c042d4c7e2022f2a4419f01 Represent native process, HTTP and input failures in the CLI error format.
        pub(crate) fn typed(class: &'static str, reason: impl Into<String>) -> Self {
            Self {
                class,
                reason: reason.into(),
                native: None,
                frames: Vec::new(),
                http_reason: None,
                json_source: None,
                child: None,
                undecodable: None,
            }
        }

        // verus-boundary 58321aebe8d6b27a8f37c0aade2d7f3434cf892e949dab265324ad67d2c3ebe7 Represent native process, HTTP and input failures in the CLI error format.
        pub(crate) fn http(
            status: u16,
            reason: &str,
            method: &str,
            path: &str,
            detail: &str,
            native: String,
        ) -> Self {
            Self {
                class: "urllib.error.HTTPError",
                reason: format!(
                    "HTTP Error {status}: {reason} ({method} {path}): {}",
                    quoted(detail)
                ),
                native: Some(native),
                frames: Vec::new(),
                http_reason: Some(format!("HTTP Error {status}: {reason}")),
                json_source: None,
                child: None,
                undecodable: None,
            }
        }

        // verus-boundary 975ed8db1066ff10ef67d76fafff6fe361e790766ee853309cf8fa136cffde37 Represent native process, HTTP and input failures in the CLI error format.
        pub(crate) fn gh_exit(args: &[String], exit: i32, native: Option<String>) -> Self {
            Self {
                class: "subprocess.CalledProcessError",
                reason: format!(
                    "Command '{}' returned non-zero exit status {exit}.",
                    command_text(args)
                ),
                native,
                frames: Vec::new(),
                http_reason: None,
                json_source: None,
                undecodable: None,
                child: Some((
                    exit,
                    std::iter::once("gh".to_owned())
                        .chain(args.iter().cloned())
                        .collect(),
                )),
            }
        }

        // verus-boundary 7f0e72c4761023d667c8bfca8e2eaecaed781b66af0ffb2f7c6ca44c0294e8fc Represent native process, HTTP and input failures in the CLI error format.
        pub(crate) fn runtime(reason: impl Into<String>) -> Self {
            Self::typed("RuntimeError", reason)
        }

        // verus-boundary 2b1947ad5a84b15247aafe54c3853b06c3711aff65c0398d91aca6b99afe8296 Represent native process, HTTP and input failures in the CLI error format.
        pub(crate) fn key(key: &str) -> Self {
            Self {
                class: "KeyError",
                reason: format!("'{key}'"),
                native: Some(format!("missing {key}")),
                frames: Vec::new(),
                http_reason: None,
                json_source: None,
                child: None,
                undecodable: None,
            }
        }

        // verus-boundary b49a834e281e2498c2da4c4189c2765ce3fece20dba67a9ccfd04c969c54aa67 Represent native process, HTTP and input failures in the CLI error format.
        pub(crate) fn io(error: io::Error, path: &Path) -> Self {
            let class = match error.kind() {
                io::ErrorKind::NotFound => "FileNotFoundError",
                io::ErrorKind::PermissionDenied => "PermissionError",
                io::ErrorKind::IsADirectory => "IsADirectoryError",
                io::ErrorKind::NotADirectory => "NotADirectoryError",
                _ => "OSError",
            };
            let native = error.to_string();
            let reason = match error.raw_os_error() {
                Some(code) => {
                    let suffix = format!(" (os error {code})");
                    let message = native.strip_suffix(&suffix).unwrap_or(&native);
                    format!(
                        "[Errno {code}] {message}: {}",
                        quoted(&path.to_string_lossy())
                    )
                }
                None => native.clone(),
            };
            Self {
                class,
                reason,
                native: Some(native),
                frames: Vec::new(),
                http_reason: None,
                json_source: None,
                child: None,
                undecodable: None,
            }
        }

        // verus-boundary ed2cf36b1657e5af3ddd61a336def64af4e673da5f9083219a900edd26fbb970 Obtain the caller's environment or serialized event input.
        pub(crate) fn event_input(self) -> Self {
            if self.json_source.is_some() {
                self.at("plan.decode_event")
            } else {
                self.at("plan.read_event")
            }
        }

        // verus-boundary 2debf4af18f365daee5bb8b5cd2e100948554145cf344cab78d14e4731d1ebcc Obtain the caller's environment or serialized event input.
        pub(crate) fn source_request(mut self) -> Self {
            if let Some(reason) = self.http_reason.take() {
                self.reason = reason;
            }
            self
        }

        // verus-boundary 5dd670bfe2bd764b45be612a94adb6e07135aaab3fd57fad8df0631aa0a6f04c Represent native process, HTTP and input failures in the CLI error format.
        pub(crate) fn at(mut self, frame: &'static str) -> Self {
            self.frames.push(frame);
            self
        }

        /// Structured receipt shared by the process CLI and in-process command adapters.
        // verus-boundary 7dbbf1dec5ed9d6f44d2e9058503ef64ea463649bc251ccdf4303eb09dd73143 Emit the CLI diagnostic and translate process completion.
        pub fn diagnostic(&self) -> serde_json::Value {
            let mut report = serde_json::json!({"class": self.class, "message": self.reason,
                "frames": self.frames.iter().rev().collect::<Vec<_>>()});
            if let Some(text) = &self.json_source {
                report["json_source"] = serde_json::Value::String(text.clone());
            }
            if let Some(bytes) = &self.undecodable {
                report["undecodable"] = serde_json::json!(bytes);
            }
            if let Some(child) = &self.child {
                report["child"] = serde_json::json!(child);
            }
            report
        }

        // verus-boundary fd0e38c7f76f8f55856ae6f01d2652dd79cd89013d36d13bdf7d8228dfb5c6dc Emit the CLI diagnostic and translate process completion.
        pub(crate) fn native(self) -> String {
            self.native.unwrap_or(self.reason)
        }
    }
    impl From<Failure> for String {
        // verus-boundary 0a6010521bf72f73fec3f8c6d60310989d25a0624f3885ea619149072f5d1715 Represent native process, HTTP and input failures in the CLI error format.
        fn from(reason: Failure) -> Self {
            reason.native()
        }
    }

    // verus-boundary 12a8cb2e859232e2e6ccce119c0dc2bd4dd715e7cb66e28817cb02696479d0fe Obtain the caller's environment or serialized event input.
    pub(crate) fn env(key: &str) -> Result<String, Failure> {
        std::env::var(key).map_err(|_| Failure::key(key))
    }

    // verus-boundary 16978ac4b33ffbc8de3295728cfdd81aab06247e47e92d086b57264800db8e74 Obtain the caller's environment or serialized event input.
    pub(crate) fn read_json(path: &Path) -> Result<Value, Failure> {
        let bytes = std::fs::read(path).map_err(|e| Failure::io(e, path))?;
        let text = utf8(&bytes).map_err(|mut failure| {
            failure.undecodable = Some(bytes.clone());
            failure
        })?;
        json_input(text)
    }

    /// The caller owns the private output file. Business stdout and subprocess diagnostics
    /// keep their original streams and each publication operation executes exactly once.
    // verus-boundary ccabcad90c37c249692362d4150e2bbdec52e3813b0bd3917d286bdfe4f1c18f Emit the CLI diagnostic and translate process completion.
    pub fn finish_diagnostic(result: Result<(), Failure>, output: &Path) -> Result<i32, String> {
        let status = super::public_result(result.is_ok());
        if let Err(error) = result {
            let file = std::fs::OpenOptions::new()
                .write(true)
                .truncate(true)
                .open(output)
                .map_err(|e| e.to_string())?;
            serde_json::to_writer(file, &error.diagnostic()).map_err(|e| e.to_string())?;
        }
        Ok(status)
    }

    // verus-boundary 906cfbfeea96249807f2e1caef9c361daaa66800c3c07f6b6593c0669941f4a1 Emit the CLI diagnostic and translate process completion.
    pub fn finish(result: Result<(), Failure>) -> i32 {
        let status = super::public_result(result.is_ok());
        if let Err(error) = result {
            eprintln!("{error}");
        }
        status
    }

    impl From<String> for Failure {
        // verus-boundary 7c7752ac3886c44283ebd7f5e690575bc050115796bc2f1b60240e238527ee8c Represent native process, HTTP and input failures in the CLI error format.
        fn from(reason: String) -> Self {
            Self::typed("ValueError", reason)
        }
    }
    impl From<&str> for Failure {
        // verus-boundary 887c9cbde73a269dd1d8758cc52e08f71d1e45955bf6c73c7ebabe7aeb06c689 Represent native process, HTTP and input failures in the CLI error format.
        fn from(reason: &str) -> Self {
            Self::typed("ValueError", reason)
        }
    }
    impl std::fmt::Display for Failure {
        // verus-boundary afbbbf2dda67dac9bb2ca542513c4874fa7614d2a653aedb2d0740ec74130913 Represent native process, HTTP and input failures in the CLI error format.
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(f, "{}: {}", self.class, self.reason)
        }
    }

    // verus-boundary ae4eeec23c15763f8645a611fa5a2f27ecfbe8571f319282b12c6dfa5987ca47 Decode CLI bytes and preserve quoting and JSON error locations.
    pub(crate) fn utf8(bytes: &[u8]) -> Result<&str, Failure> {
        std::str::from_utf8(bytes).map_err(|error| {
            let start = error.valid_up_to();
            let len = error.error_len().unwrap_or(bytes.len() - start);
            let reason = if error.error_len().is_none() {
                "unexpected end of data"
            } else if (0xc2..=0xf4).contains(&bytes[start]) {
                "invalid continuation byte"
            } else {
                "invalid start byte"
            };
            let range = if len == 1 {
                format!("byte 0x{:02x} in position {start}", bytes[start])
            } else {
                format!("bytes in position {start}-{}", start + len - 1)
            };
            Failure::typed(
                "UnicodeDecodeError",
                format!("'utf-8' codec can't decode {range}: {reason}"),
            )
        })
    }

    // verus-boundary c9cd4393e03981060eb6e94778fe5548ce93150c9328f0014c075eeb563bb7bb Decode CLI bytes and preserve quoting and JSON error locations.
    pub(crate) fn json_input(text: &str) -> Result<Value, Failure> {
        serde_json::from_str(text).map_err(|error| {
            // serde_json columns count bytes. Python reports a character column and offset.
            let native = error.to_string();
            let diagnostic = native
                .rsplit_once(" at line ")
                .map_or(native.as_str(), |(desc, _)| desc);
            let start = text
                .split_inclusive('\n')
                .take(error.line().saturating_sub(1))
                .map(str::len)
                .sum::<usize>();
            let offset = if error.is_eof() {
                text.len()
            } else {
                start
                    .saturating_add(error.column().saturating_sub(1))
                    .min(text.len())
            };
            let prefix = &text[..text.floor_char_boundary(offset)];
            let line = prefix.bytes().filter(|c| *c == b'\n').count() + 1;
            let col = prefix.rsplit('\n').next().unwrap_or("").chars().count() + 1;
            let reason = match diagnostic {
                "expected value" | "EOF while parsing a value" => "Expecting value",
                "key must be a string" => "Expecting property name enclosed in double quotes",
                "EOF while parsing an object" if prefix.trim_end().ends_with(['{', ',']) => {
                    "Expecting property name enclosed in double quotes"
                }
                "expected `:`" => "Expecting ':' delimiter",
                "expected `,` or `}`"
                | "expected `,` or `]`"
                | "EOF while parsing a list"
                | "EOF while parsing an object" => "Expecting ',' delimiter",
                "trailing characters" => "Extra data",
                _ => diagnostic,
            };
            Failure {
                class: "json.decoder.JSONDecodeError",
                native: Some(native.clone()),
                frames: Vec::new(),
                http_reason: None,
                json_source: Some(text.to_owned()),
                child: None,
                undecodable: None,
                reason: format!(
                    "{reason}: line {line} column {col} (char {})",
                    prefix.chars().count()
                ),
            }
        })
    }

    // verus-boundary 19cf9d01f4eedbab6694aad88099daaf308c0aab56b4db99e3534b50f17dac64 Decode CLI bytes and preserve quoting and JSON error locations.
    fn quoted(value: &str) -> String {
        let quote = if value.contains('\'') && !value.contains('"') {
            '"'
        } else {
            '\''
        };
        let mut result = String::from(quote);
        for ch in value.chars() {
            match ch {
                '\\' => result.push_str("\\\\"),
                '\n' => result.push_str("\\n"),
                '\r' => result.push_str("\\r"),
                '\t' => result.push_str("\\t"),
                c if c == quote => {
                    result.push('\\');
                    result.push(c);
                }
                _ => result.push(ch),
            }
        }
        result.push(quote);
        result
    }

    // verus-boundary d4af0f5c332884c748df58ad0818f6f7a0f53e6eeb5fa0dcf7ae8bc7ed88b2d5 Decode CLI bytes and preserve quoting and JSON error locations.
    fn command_text(args: &[String]) -> String {
        let words = std::iter::once("gh")
            .chain(args.iter().map(String::as_str))
            .map(quoted)
            .collect::<Vec<_>>();
        format!("[{}]", words.join(", "))
    }

    pub struct CopierApi<F>(pub F);

    pub struct Output {
        pub exit: i32,
        pub stdout: Vec<u8>,
        pub stderr: Vec<u8>,
    }

    impl<F> ComponentApi for CopierApi<F>
    where
        F: FnMut(&[String], Option<&Value>, bool) -> Result<Output, Failure>,
    {
        // verus-boundary e92ab8fedad5b0e538a42bd635a68574a7b790660ee3599cbf16b4ba2671320a Exchange serialized requests and exit details with the requested component.
        fn request(
            &mut self,
            method: &str,
            endpoint: String,
            body: Option<Value>,
            optional: bool,
        ) -> Result<Option<Value>, Failure> {
            let patch = method == "PATCH";
            let mut args = vec!["api".to_owned()];
            let stdin = if patch {
                let sha = body
                    .as_ref()
                    .and_then(|b| b["sha"].as_str())
                    .ok_or_else(|| Failure::key("sha"))?;
                args.extend([
                    "--method".into(),
                    "PATCH".into(),
                    endpoint.clone(),
                    "-f".into(),
                    format!("sha={sha}"),
                    "-F".into(),
                    "force=false".into(),
                ]);
                None
            } else {
                args.push(endpoint.clone());
                if body.is_some() {
                    args.extend([
                        "--method".into(),
                        "POST".into(),
                        "--input".into(),
                        "-".into(),
                    ]);
                }
                body.as_ref()
            };
            let out = (self.0)(&args, stdin, patch)?;
            let stdout = utf8(&out.stdout)?;
            let stderr = utf8(&out.stderr)?;
            match api_outcome(
                out.exit == 0,
                patch,
                optional,
                stderr.contains("(HTTP 404)"),
            ) {
                ApiOutcome::Json => json_input(stdout).map(Some),
                ApiOutcome::Patched => Ok(Some(Value::Null)),
                ApiOutcome::Absent => Ok(None),
                ApiOutcome::Rejected if patch => Err(Failure::gh_exit(&args, out.exit, None)),
                ApiOutcome::Rejected => Err(Failure::runtime(format!(
                    "GitHub rejected {endpoint}: {}",
                    stderr.trim()
                ))),
            }
        }
    }

    // verus-boundary df5908746a37a821c6fdb8ad9f4f997cbc69b9631b7defe36fc0cce5a0f6d440 Exchange serialized requests and exit details with the requested component.
    fn execute(args: &[String], body: Option<&Value>, patch: bool) -> Result<Output, Failure> {
        // File-backed pipes keep the 60-second deadline independent of buffer size.
        let temporary = |error| Failure::io(error, &std::env::temp_dir());
        let stdin = match body {
            Some(body) => {
                let mut file = tempfile::tempfile().map_err(temporary)?;
                file.write_all(body.to_string().as_bytes())
                    .map_err(temporary)?;
                file.rewind().map_err(temporary)?;
                Stdio::from(file)
            }
            None if patch => Stdio::inherit(),
            None => Stdio::null(),
        };
        let capture = || -> Result<_, Failure> {
            let file = tempfile::tempfile().map_err(temporary)?;
            let child = Stdio::from(file.try_clone().map_err(temporary)?);
            Ok((file, child))
        };
        let (mut stdout, child_stdout) = capture()?;
        let (mut stderr, child_stderr) = capture()?;
        let mut child = Command::new("gh")
            .args(args)
            .stdin(stdin)
            .stdout(if patch { Stdio::null() } else { child_stdout })
            .stderr(if patch {
                Stdio::inherit()
            } else {
                child_stderr
            })
            .spawn()
            .map_err(|e| Failure::io(e, Path::new("gh")))?;
        let status =
            crate::publication::content::wait_for_child(&mut child, Duration::from_secs(60))
                .map_err(|e| Failure::io(e, Path::new("gh")))?
                .ok_or_else(|| {
                    Failure::typed(
                        "subprocess.TimeoutExpired",
                        format!(
                            "Command '{}' timed out after 60 seconds",
                            command_text(args)
                        ),
                    )
                })?;
        let read = |file: &mut std::fs::File| -> Result<Vec<u8>, Failure> {
            file.rewind().map_err(temporary)?;
            let mut bytes = Vec::new();
            file.read_to_end(&mut bytes).map_err(temporary)?;
            Ok(bytes)
        };
        #[cfg(unix)]
        let exit = {
            use std::os::unix::process::ExitStatusExt;
            status
                .code()
                .unwrap_or_else(|| -status.signal().unwrap_or(1))
        };
        #[cfg(not(unix))]
        let exit = status.code().unwrap_or(1);
        Ok(Output {
            exit,
            stdout: read(&mut stdout)?,
            stderr: read(&mut stderr)?,
        })
    }

    const FLAGS: [&str; 7] = [
        "--repository",
        "--source-sha",
        "--tag",
        "--binary",
        "--companion",
        "--refresh-action",
        "--help",
    ];
    // Python's original ArgumentParser treated each usage fragment as indivisible.
    const USAGE_PARTS: [&str; 7] = [
        "[-h]",
        "--repository REPOSITORY",
        "--source-sha SOURCE_SHA",
        "--tag TAG",
        "[--binary BINARY]",
        "[--companion COMPANION]",
        "[--refresh-action]",
    ];
    const ACTIONS: [(&str, &str); 7] = [
        ("-h, --help", "show this help message and exit"),
        ("--repository REPOSITORY", ""),
        ("--source-sha SOURCE_SHA", ""),
        ("--tag TAG", ""),
        (
            "--binary BINARY",
            "command registered by a publisher that does not use a Copier release plan",
        ),
        (
            "--companion COMPANION",
            "second command published as part of the same release",
        ),
        (
            "--refresh-action",
            "refresh the current version's installation Action",
        ),
    ];

    // verus-boundary 73c1c508b91e0d4876312a7cbdfe14cd36dfb3e628966544d45e627527c65d72 Format the usage and help text for the command line.
    pub fn usage(program: &str, width: usize) -> String {
        let mut out = format!("usage: {program}");
        let own_line = out.len() > width.saturating_mul(3) / 4;
        let indent = if own_line { 7 } else { out.len() + 1 };
        let mut line_len = out.len();
        for (index, part) in USAGE_PARTS.iter().enumerate() {
            if (index == 0 && own_line) || line_len + 1 + part.len() > width {
                out.push('\n');
                out.push_str(&" ".repeat(indent));
                line_len = indent;
            } else {
                out.push(' ');
                line_len += 1;
            }
            out.push_str(part);
            line_len += part.len();
        }
        out
    }

    // All help text is fixed ASCII. Break long words only when the word itself exceeds the column width.
    // verus-boundary 5e6c8d41164932da35ae634e9be0440279ffd0160f5a0775cd4463ea790ba189 Format the usage and help text for the command line.
    fn prose(text: &str, width: usize) -> Vec<String> {
        let mut lines = Vec::new();
        let mut line = String::new();
        for mut word in text.split_whitespace() {
            if !line.is_empty() && line.len() + 1 + word.len() > width && word.len() <= width {
                lines.push(std::mem::take(&mut line));
            }
            if !line.is_empty() && line.len() < width {
                line.push(' ');
            }
            while line.len() + word.len() > width {
                let (part, tail) = word.split_at(width - line.len());
                line.push_str(part);
                lines.push(std::mem::take(&mut line));
                word = tail;
            }
            line.push_str(word);
        }
        if !line.is_empty() {
            lines.push(line);
        }
        lines
    }

    // verus-boundary 7578133c12fba6ed8d72d718e4b0102bb5c5566669a37b9fecbd77e8acffa00d Format the usage and help text for the command line.
    pub fn help(program: &str, width: usize) -> String {
        let mut lines = vec![usage(program, width), String::new()];
        lines.extend(prose(
            "Publish a fixed mise recipe in the component's own repository.",
            width.max(11),
        ));
        lines.extend([String::new(), "options:".to_owned()]);
        let position = help_indent(width);
        let action_width = position - 4;
        let prefix = " ".repeat(position);
        for (name, description) in ACTIONS {
            if description.is_empty() {
                lines.push(format!("  {name}"));
                continue;
            }
            let mut words = prose(description, width.saturating_sub(position).max(11)).into_iter();
            if name.len() <= action_width {
                lines.push(format!(
                    "  {name:<action_width$}  {}",
                    words.next().unwrap()
                ));
            } else {
                lines.push(format!("  {name}"));
            }
            lines.extend(words.map(|line| format!("{prefix}{line}")));
        }
        lines.join("\n")
    }

    enum Token<'a> {
        Operand,
        End,
        Unknown,
        Ambiguous(Vec<&'static str>),
        Option(usize, Option<&'a str>),
    }

    // verus-boundary 8fbdd4229aba5dfe871355b7dafc47209fdf93485041c943af6a86eecdade6cd Split argv strings for short_help_value, negative_value, matching_flags and flag_kind. Map indices to the original flags.
    fn token(arg: &str) -> Token<'_> {
        if arg == "--" {
            return Token::End;
        }
        if let Some(tail) = arg.strip_prefix("-h") {
            return Token::Option(
                6,
                super::short_help_value(tail.as_bytes()).map(|i| &tail[i..]),
            );
        }
        if !arg.starts_with("--") {
            let negative_number =
                arg.strip_prefix('-')
                    .is_some_and(|number| match number.split_once('.') {
                        Some((whole, decimal)) => {
                            negative_value(whole.as_bytes(), Some(decimal.as_bytes()))
                        }
                        None => negative_value(number.as_bytes(), None),
                    });
            return if !arg.starts_with('-') || arg == "-" || arg.contains(' ') || negative_number {
                Token::Operand
            } else {
                Token::Unknown
            };
        }
        let (name, value) = arg
            .split_once('=')
            .map_or((arg, None), |(k, v)| (k, Some(v)));
        let matches = matching_flags(&FLAGS.map(str::as_bytes), name.as_bytes());
        match flag_kind(&matches, arg.contains(' ')) {
            FlagKind::Operand => Token::Operand,
            FlagKind::Unknown => Token::Unknown,
            FlagKind::Unique(index) => Token::Option(index, value),
            FlagKind::Ambiguous => Token::Ambiguous(matches.iter().map(|i| FLAGS[*i]).collect()),
        }
    }

    // verus-boundary fdb1fd4c06e19c4b3418b6f5b59566537420a45c6314e26d7c8513a36c2ee6aa Decode OS argv and option abbreviations with short_help_value and option_value.
    pub fn parse(path: &Path, args: &[String]) -> Result<Option<Request>, String> {
        let mut values: [Option<String>; 5] = Default::default();
        let mut refresh = false;
        let mut unexpected = Vec::new();
        let mut input = args.iter().peekable();
        while let Some(arg) = input.next() {
            let (index, inline) = match token(arg) {
                Token::End => {
                    unexpected.push(arg.as_str());
                    unexpected.extend(input.map(String::as_str));
                    break;
                }
                Token::Ambiguous(flags) => {
                    return Err(format!(
                        "ambiguous option: {arg} could match {}",
                        flags.join(", ")
                    ));
                }
                Token::Operand | Token::Unknown => {
                    unexpected.push(arg.as_str());
                    continue;
                }
                Token::Option(index, inline) => (index, inline),
            };
            let name = if index == 6 {
                "-h/--help"
            } else {
                FLAGS[index]
            };
            let operand = input
                .peek()
                .is_some_and(|next| matches!(token(next), Token::Operand));
            match option_value(index < values.len(), inline.is_some(), operand) {
                OptionValue::TakeInline => values[index] = inline.map(str::to_string),
                OptionValue::TakeNext => values[index] = input.next().cloned(),
                OptionValue::Missing => {
                    return Err(format!("argument {name}: expected one argument"));
                }
                OptionValue::Unexpected => {
                    return Err(format!(
                        "argument {name}: ignored explicit argument {}",
                        quoted(inline.unwrap_or_default())
                    ));
                }
                OptionValue::Flag if index == 6 => return Ok(None),
                OptionValue::Flag => refresh = true,
            }
        }
        let missing: Vec<_> = FLAGS[..3]
            .iter()
            .zip(&values)
            .filter_map(|(flag, v)| v.is_none().then_some(*flag))
            .collect();
        if !missing.is_empty() {
            return Err(format!(
                "the following arguments are required: {}",
                missing.join(", ")
            ));
        }
        if !unexpected.is_empty() {
            return Err(format!("unrecognized arguments: {}", unexpected.join(" ")));
        }
        let [repository, source, tag, binary, companion] = values;
        Ok(Some(Request {
            repository: repository.unwrap(),
            source: source.unwrap(),
            tag: tag.unwrap(),
            binary,
            companion,
            refresh,
            action_template: path.with_file_name("setup-component.yml"),
        }))
    }

    // verus-boundary fcbd7593f12a4e2f5ec6bbd4e2cccd50015e3d253cdfef4ed6e70bcb5290a4f4 Connect the argument parser to the command process.
    pub fn run(path: &Path, columns: usize, args: &[String]) -> i32 {
        let program = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("publish_pin.py");
        let width = columns.saturating_sub(2);
        match parse(path, args) {
            Ok(None) => {
                println!("{}", help(program, width));
                0
            }
            Err(reason) => {
                eprintln!("{}\n{program}: error: {reason}", usage(program, width));
                2
            }
            Ok(Some(request)) => {
                let result = publish_component(&mut CopierApi(execute), &request);
                match result {
                    Ok(commit) => {
                        println!("{commit}");
                        0
                    }
                    Err(error) => {
                        eprintln!("{error}");
                        1
                    }
                }
            }
        }
    }
}

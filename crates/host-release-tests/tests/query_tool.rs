//! Respond only to the exact command declared by the test in its temporary cwd.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn payload_size(len: usize, kind: u8, truncated: bool) -> (sent: usize)
    ensures sent <= len,
        kind == 84u8 && truncated && len > 0 ==> sent + 1 == len,
        kind != 84u8 || !truncated || len == 0 ==> sent == len,
{
    if kind == 84u8 && truncated && len > 0 { len - 1 } else { len }
}
}

#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::{
    env, fs,
    io::{Read, Write},
    process::ExitCode,
};
#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    let replies: Value = serde_json::from_slice(&fs::read("mock.json").unwrap()).unwrap();
    let args: Vec<_> = env::args().skip(1).collect();
    if env::current_exe().unwrap().file_name().unwrap() == "curl" {
        assert_eq!(
            &args[..9],
            [
                "--disable",
                "--proto",
                "=https",
                "--fail",
                "--silent",
                "--show-error",
                "-H",
                "@-",
                "-D"
            ]
        );
        assert_eq!(args.len(), 13);
        assert_eq!(args[10], "-o");
        assert_eq!(
            args[12],
            "https://api.github.com/repos/x/y/releases?per_page=100&page=1"
        );
        assert!(env::var_os("GH_TOKEN").is_none() && env::var_os("GITHUB_TOKEN").is_none());
        let mut input = String::new();
        std::io::stdin().read_to_string(&mut input).unwrap();
        assert_eq!(input, "Authorization: Bearer example\n");
        let headers = std::path::Path::new(&args[9]);
        let body = std::path::Path::new(&args[11]);
        assert_eq!(headers.parent(), body.parent());
        assert_eq!(headers.file_name().unwrap(), "00000000000000000001.headers");
        assert_eq!(body.file_name().unwrap(), "00000000000000000001.json");
        if replies["exit"] == 23 {
            eprintln!("transfer failed");
            return ExitCode::from(23);
        }
        fs::write(headers, b"HTTP/2 200\r\n\r\n").unwrap();
        fs::write(body, b"[]").unwrap();
        return ExitCode::SUCCESS;
    }
    if env::current_exe().unwrap().file_name().unwrap() == "validate-pack" {
        let [mode, directory] = args.as_slice() else {
            panic!("unexpected validator arguments: {args:?}")
        };
        assert!(matches!(
            mode.as_str(),
            "accept-download" | "reject-download"
        ));
        let path = std::path::Path::new(directory);
        assert_ne!(path.canonicalize().unwrap(), env::current_dir().unwrap());
        assert_eq!(fs::read(path.join("pack.zip")).unwrap(), b"data");
        fs::write("validated", mode).unwrap();
        return ExitCode::from(if mode == "accept-download" { 0 } else { 17 });
    }
    if args == ["observed-command-v1"] {
        let mut request = Vec::new();
        std::io::stdin().read_to_end(&mut request).unwrap();
        let split = request.iter().position(|b| *b == b'\n').unwrap();
        let header: Value = serde_json::from_slice(&request[..split]).unwrap();
        let spec = &header["command"];
        let registration = spec["args"] == json!(["execution-methods"]);
        let (program, seconds) = if registration {
            assert_eq!(
                std::path::Path::new(spec["program"].as_str().unwrap())
                    .parent()
                    .unwrap(),
                std::path::Path::new(spec["env"]["PATH"].as_str().unwrap())
            );
            ("chrono-judge-registration", 10)
        } else {
            ("chrono-host-bootstrap", 20)
        };
        assert_eq!(
            std::path::Path::new(spec["program"].as_str().unwrap())
                .file_name()
                .unwrap(),
            program
        );
        for name in ["GH_TOKEN", "GIT_INDEX_FILE", "UNRELATED"] {
            assert!(spec["env"].get(name).is_none());
        }
        assert_eq!(header["timeout"], json!({"secs":seconds,"nanos":0}));
        let reply = &replies[serde_json::to_string(&spec["args"]).unwrap()];
        assert_eq!(
            serde_json::from_slice::<Value>(&request[split + 1..]).unwrap(),
            reply["stdin"]
        );
        let stdout = reply["stdout"].as_str().unwrap().as_bytes();
        let stderr = reply["stderr"].as_str().unwrap().as_bytes();
        let hash = |b: &[u8]| {
            Sha256::digest(b)
                .iter()
                .map(|byte| format!("{byte:02x}"))
                .collect::<String>()
        };
        let mut receipt = json!({"argv":spec["args"],"cwd":env::current_dir().unwrap(),"launcher_pid":std::process::id(),"child_pid":78,"executable":spec["program"],"sha256":header["expected_sha256"],"environment_digest":"env","exit_signal":null,"exit_code":reply["exit"],"failure":null,"stdout_complete":true,"stderr_complete":true,"stdout_size":stdout.len(),"stderr_size":stderr.len(),"stdout_sha256":hash(stdout),"stderr_sha256":hash(stderr)});
        match reply["fault"].as_str() {
            Some("stdout-incomplete") => receipt["stdout_complete"] = json!(false),
            Some("stderr-incomplete") => receipt["stderr_complete"] = json!(false),
            Some("observation-error") => {
                receipt["stdout_complete"] = json!(false);
                receipt["failure"] = json!("bootstrap observation failed");
            }
            Some("digest") => receipt["stdout_sha256"] = json!("changed"),
            Some("child") => receipt["child_pid"] = json!(0),
            Some("launcher") => receipt["launcher_pid"] = json!(0),
            _ => {}
        }
        let terminal = serde_json::to_vec(&receipt).unwrap();
        let mut out = std::io::stdout().lock();
        for (kind, bytes) in [(b'O', stdout), (b'E', stderr), (b'T', terminal.as_slice())] {
            out.write_all(&[kind]).unwrap();
            out.write_all(&(bytes.len() as u64).to_be_bytes()).unwrap();
            let sent = payload_size(bytes.len(), kind, reply["fault"] == "truncated");
            out.write_all(&bytes[..sent]).unwrap();
        }
        if reply["fault"] == "trailing" {
            out.write_all(b"x").unwrap();
        }
        return ExitCode::SUCCESS;
    }
    let args = if args.first().map(String::as_str) == Some("exec-with-descriptors-v1") {
        assert_eq!(
            std::path::Path::new(&args[1]),
            env::current_dir().unwrap().join("git")
        );
        assert!(env::var_os("CHRONO_PROCESS_FDS").is_some());
        &args[2..]
    } else {
        &args[..]
    };
    let mut key_args = args.to_vec();
    let input = match args {
        [.., flag, path] if flag == "--input" => {
            *key_args.last_mut().unwrap() = "<input>".into();
            Some(fs::read(path).unwrap())
        }
        _ => None,
    };
    let key = serde_json::to_string(&key_args).unwrap();
    let reply = replies
        .get(&key)
        .unwrap_or_else(|| panic!("unexpected command {args:?}"));
    if let Some(program) = reply["program"].as_str() {
        assert_eq!(env::current_exe().unwrap().file_name().unwrap(), program);
    }
    if let Some(bytes) = input {
        assert_eq!(
            serde_json::from_slice::<Value>(&bytes).unwrap(),
            reply["input"]
        );
    }
    if let Some(expected) = reply.get("stdin") {
        let mut bytes = Vec::new();
        std::io::stdin().read_to_end(&mut bytes).unwrap();
        assert_eq!(serde_json::from_slice::<Value>(&bytes).unwrap(), *expected);
    }
    for key in ["GH_TOKEN", "GIT_INDEX_FILE", "UNRELATED"] {
        assert!(env::var_os(key).is_none(), "unexpected {key}");
    }
    std::io::stdout()
        .write_all(reply["stdout"].as_str().unwrap().as_bytes())
        .unwrap();
    std::io::stderr()
        .write_all(reply["stderr"].as_str().unwrap_or("").as_bytes())
        .unwrap();
    ExitCode::from(reply["exit"].as_u64().unwrap_or(0) as u8)
}

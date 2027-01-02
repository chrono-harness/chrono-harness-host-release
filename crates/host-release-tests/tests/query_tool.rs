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
fn next_call<'a>(calls: &'a [Value], program: &str, args: &[String]) -> &'a Value {
    let index: usize = fs::read_to_string("calls").unwrap().parse().unwrap();
    fs::write("calls", (index + 1).to_string()).unwrap();
    let call = &calls[index];
    assert_eq!(call["program"], program);
    assert_eq!(call["args"], json!(args));
    call
}

#[cfg(not(verus_keep_ghost))]
fn history(calls: &[Value], mut args: Vec<String>) -> ExitCode {
    use std::path::Path;
    let mut input = Vec::new();
    std::io::stdin().read_to_end(&mut input).unwrap();
    let program = env::current_exe().unwrap();
    let program = program.file_name().unwrap().to_str().unwrap();
    let program = if program == "tool"
        && env::current_exe()
            .unwrap()
            .parent()
            .is_some_and(|p| p.ends_with("payload"))
    {
        "payload/tool"
    } else {
        program
    };
    assert!(matches!(
        program,
        "git" | "gh" | "sha256sum" | "payload/tool"
    ));
    let directory = if args.first().is_some_and(|arg| arg == "-C") {
        let dir = Path::new(&args[1]).canonicalize().unwrap();
        assert!(dir.is_dir());
        assert_eq!(
            dir.parent().unwrap(),
            env::current_dir().unwrap().canonicalize().unwrap()
        );
        if args[2] == "init" {
            fs::write("history", dir.to_str().unwrap()).unwrap();
        } else {
            assert_eq!(dir, Path::new(&fs::read_to_string("history").unwrap()));
        }
        args[1] = "<history>".into();
        Some(dir)
    } else if program == "git" && args.len() == 4 && args[..3] == ["init", "--quiet", "--bare"] {
        let dir = Path::new(&args[3]).canonicalize().unwrap();
        assert_eq!(
            dir.parent().unwrap(),
            env::current_dir().unwrap().canonicalize().unwrap()
        );
        fs::write("history", dir.to_str().unwrap()).unwrap();
        args[3] = "<history>".into();
        Some(dir)
    } else {
        None
    };
    let body = match args.as_mut_slice() {
        [.., flag, path] if program == "gh" && flag == "--input" => {
            let bytes = if path == "-" {
                std::mem::take(&mut input)
            } else {
                let bytes = fs::read(&path).unwrap();
                *path = "<input>".to_owned();
                bytes
            };
            Some(bytes)
        }
        _ => None,
    };
    let reply = next_call(calls, program, &args);
    check_environment(reply);
    if let Some(expected) = reply["raw_stdin"].as_str() {
        assert_eq!(input, expected.as_bytes());
    } else {
        assert!(input.is_empty());
    }
    if let Some(body) = body {
        if let Some(expected) = reply["input_bytes"].as_str() {
            assert_eq!(body, expected.as_bytes());
        } else {
            assert_eq!(
                serde_json::from_slice::<Value>(&body).unwrap(),
                reply["input"]
            );
        }
    }
    if let Some(path) = reply["created_file"].as_str() {
        fs::write(path, reply["created_bytes"].as_str().unwrap()).unwrap();
    }
    if reply["block_request_file"] == true {
        let tmp = Path::new(&env::var_os("TMPDIR").unwrap())
            .canonicalize()
            .unwrap();
        let mut dirs = fs::read_dir(tmp)
            .unwrap()
            .map(|entry| entry.unwrap())
            .filter(|entry| entry.file_type().unwrap().is_dir());
        let request_dir = dirs.next().unwrap().path();
        assert!(dirs.next().is_none());
        fs::create_dir(request_dir.join("request.json")).unwrap();
    }
    if let Some(boundary) = reply["shallow"].as_str() {
        fs::write(directory.unwrap().join("shallow"), boundary).unwrap();
    }
    if let Some(bytes) = reply["stdout_bytes"].as_array() {
        let bytes = bytes
            .iter()
            .map(|n| u8::try_from(n.as_u64().unwrap()).unwrap())
            .collect::<Vec<_>>();
        std::io::stdout().write_all(&bytes).unwrap();
    } else {
        print!("{}", reply["stdout"].as_str().unwrap());
    }
    eprint!("{}", reply["stderr"].as_str().unwrap_or_default());
    if let Some(seconds) = reply["hold_seconds"].as_u64() {
        std::io::stdout().flush().unwrap();
        std::io::stderr().flush().unwrap();
        fs::write("waiting-child", std::process::id().to_string()).unwrap();
        std::thread::sleep(std::time::Duration::from_secs(seconds));
        fs::write("child-returned", b"yes").unwrap();
    }
    if reply["abort"] == true {
        assert!(reply["exit"].is_null());
        std::io::stdout().flush().unwrap();
        std::io::stderr().flush().unwrap();
        std::process::abort();
    }
    ExitCode::from(reply["exit"].as_u64().unwrap_or(0) as u8)
}

#[cfg(not(verus_keep_ghost))]
fn check_environment(reply: &Value) {
    if let Some(cwd) = reply["cwd"].as_str() {
        assert_eq!(
            env::current_dir().unwrap(),
            std::path::Path::new(cwd).canonicalize().unwrap()
        );
    }
    if let Some(environment) = reply["environment"].as_object() {
        for (key, value) in environment {
            assert_eq!(
                env::var_os(key),
                value.as_str().map(std::ffi::OsString::from),
                "{key}"
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn hash(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

// Run the public forwarding entry with a process-local PATH. Each flush
// exposes exactly what a live consumer has received since the last flush.
#[cfg(not(verus_keep_ghost))]
fn capture_frames() {
    use chrono_host_release::observed::{
        CommandSpec, ProcessForward, run_process_observed_forwarded_for,
    };
    use std::{io, sync::Mutex, time::Duration};

    struct Sink<'a>(&'static str, Vec<u8>, &'a Mutex<Vec<Value>>, bool);
    impl Write for Sink<'_> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            self.1.extend_from_slice(bytes);
            Ok(bytes.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            self.2.lock().unwrap().push(json!([self.0, self.1]));
            self.1.clear();
            if self.3 {
                Err(io::Error::other("stderr flush failed"))
            } else {
                Ok(())
            }
        }
    }

    let root = env::current_dir().unwrap();
    assert_eq!(env::var_os("PATH").unwrap(), root.as_os_str());
    let program = root.join("chrono-host-bootstrap");
    let spec = CommandSpec {
        program: program.to_str().unwrap().into(),
        args: vec!["original-report-v1".into()],
        env: Default::default(),
        timeout_seconds: 20,
        output_limit_bytes: 4,
    };
    let digest = hash(&fs::read(program).unwrap());
    let live = Mutex::new(Vec::new());
    let observed = run_process_observed_forwarded_for(
        &root,
        &spec,
        br#"{"operation":"streams"}"#,
        &digest,
        Duration::from_secs(20),
        ProcessForward {
            stdout: &mut Sink("O", vec![], &live, false),
            stderr: &mut Sink("E", vec![], &live, env::var_os("FAIL_FLUSH").is_some()),
        },
    );
    let result = match observed {
        Ok(row) => json!([row.stdout_bytes, row.stderr_bytes, row.exit_code]),
        Err(message) => json!(message),
    };
    println!("{}", json!([live.into_inner().unwrap(), result]));
}

#[cfg(not(verus_keep_ghost))]
fn local_child(reply: &Value, env: &Value) {
    use std::path::Path;
    let id = reply["child"].as_str().unwrap();
    assert_eq!(env["CHRONO_RELEASE_LOCAL"], "1");
    assert_eq!(env["CHRONO_RELEASE_ATTEMPT"], "1");
    assert_eq!(env["CHRONO_RELEASE_JOB"], id);
    let run = env["CHRONO_RELEASE_RUN"].as_str().unwrap();
    assert!(!run.is_empty());
    let dependencies: Value =
        serde_json::from_str(env["CHRONO_RELEASE_DEPENDENCIES"].as_str().unwrap()).unwrap();
    let expected = reply["needs"].as_object().unwrap();
    assert_eq!(dependencies.as_object().unwrap().len(), expected.len());
    for (unit, result) in expected {
        let receipt = Path::new(&format!("{unit}-out")).join("receipt.json");
        assert_eq!(dependencies[unit]["result"], *result);
        if result == "success" {
            let bytes = fs::read(receipt).unwrap();
            assert_eq!(
                dependencies[unit]["outputs"],
                json!({"run_id":run,"attempt":"1","artifact_id":hash(&bytes)})
            );
        } else {
            assert!(!receipt.exists());
            assert_eq!(dependencies[unit]["outputs"], json!({}));
        }
    }
    if id == "collect" {
        assert_eq!(
            serde_json::from_slice::<Value>(&fs::read("metadata").unwrap()).unwrap(),
            dependencies
        );
    } else {
        assert!(!Path::new("metadata").exists());
    }
    if id == "verify" && expected["build"] == "success" {
        use std::os::unix::fs::PermissionsExt;
        let carried = Path::new("build-out/00-files/original");
        assert_eq!(fs::read(carried).unwrap(), b"original\0local\n");
        assert_eq!(
            fs::metadata(carried).unwrap().permissions().mode() & 0o777,
            0o711
        );
    }
    let out = Path::new(reply["args"][1].as_str().unwrap());
    fs::create_dir_all(out.parent().unwrap()).unwrap();
    fs::create_dir(out).unwrap();
    let mut record = json!({"status":"passed","context":{"source_commit":"a".repeat(40)},
        "lineage":{"kind":"local","run_id":run,"attempt":"1","job":id}});
    match reply["change"].as_str().unwrap() {
        "source" => record["context"]["source_commit"] = json!("b".repeat(40)),
        "extra" => record["lineage"]["other"] = json!(true),
        "job" => record["lineage"]["job"] = json!("other"),
        "none" | "exit" => {}
        other => panic!("unexpected child result {other}"),
    }
    fs::write(out.join("receipt.json"), record.to_string()).unwrap();
    if id == "build" {
        use std::os::unix::fs::PermissionsExt;
        let dir = out.join("00-files");
        fs::create_dir(&dir).unwrap();
        let carried = dir.join("original");
        fs::write(&carried, b"original\0local\n").unwrap();
        fs::set_permissions(carried, fs::Permissions::from_mode(0o711)).unwrap();
        if reply["handoff_link"] == true {
            std::os::unix::fs::symlink("00-files/original", out.join("01-link")).unwrap();
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    let replies: Value = serde_json::from_slice(&fs::read("mock.json").unwrap()).unwrap();
    let args: Vec<_> = env::args().skip(1).collect();
    if args == ["capture-frames"] {
        capture_frames();
        return ExitCode::SUCCESS;
    }
    if let Some(calls) = replies.as_array() {
        if args != ["observed-command-v1"] {
            return history(calls, args);
        }
    }
    if env::current_exe().unwrap().file_name().unwrap() == "curl" {
        assert_eq!(
            &args[..6],
            [
                "--disable",
                "--proto",
                "=https",
                "--fail",
                "--silent",
                "--show-error"
            ]
        );
        let rest = if replies["anonymous"] == true {
            &args[6..]
        } else {
            assert_eq!(&args[6..8], ["-H", "@-"]);
            &args[8..]
        };
        let [header_flag, headers, body_flag, body, url] = rest else {
            panic!("unexpected curl arguments: {args:?}");
        };
        assert_eq!(header_flag, "-D");
        assert_eq!(body_flag, "-o");
        assert_eq!(
            url,
            "https://api.github.com/repos/x/y/releases?per_page=100&page=1"
        );
        assert!(env::var_os("GH_TOKEN").is_none() && env::var_os("GITHUB_TOKEN").is_none());
        let mut input = String::new();
        std::io::stdin().read_to_string(&mut input).unwrap();
        let expected = if replies["anonymous"] == true {
            ""
        } else {
            replies["authorization"]
                .as_str()
                .unwrap_or("Authorization: Bearer example\n")
        };
        assert_eq!(input, expected);
        let headers = std::path::Path::new(headers);
        let body = std::path::Path::new(body);
        assert_eq!(headers.parent(), body.parent());
        assert_eq!(headers.file_name().unwrap(), "00000000000000000001.headers");
        assert_eq!(body.file_name().unwrap(), "00000000000000000001.json");
        fs::write("curl-called", b"yes").unwrap();
        if replies["exit"] == 23 || replies["curl_abort"] == true {
            print!("{}", replies["curl_stdout"].as_str().unwrap_or_default());
            eprintln!("transfer failed");
            if replies["curl_abort"] == true {
                std::io::stdout().flush().unwrap();
                std::io::stderr().flush().unwrap();
                std::process::abort();
            }
            return ExitCode::from(23);
        }
        fs::write(headers, b"HTTP/2 200\r\n\r\n").unwrap();
        fs::write(body, b"[]").unwrap();
        return ExitCode::SUCCESS;
    }
    if env::current_exe().unwrap().file_name().unwrap() == "gh"
        && replies.get("install_login").is_some()
    {
        assert_eq!(args, ["auth", "token", "--hostname", "github.com"]);
        assert_eq!(env::var("GH_HOST").unwrap(), "unrelated.example.invalid");
        assert!(env::var_os("GH_TOKEN").is_none() && env::var_os("GITHUB_TOKEN").is_none());
        assert_eq!(std::io::stdin().read(&mut [0]).unwrap(), 0);
        fs::write("login-called", b"yes").unwrap();
        let login = &replies["install_login"];
        print!("{}", login["stdout"].as_str().unwrap());
        eprint!("{}", login["stderr"].as_str().unwrap());
        return ExitCode::from(u8::try_from(login["status"].as_u64().unwrap()).unwrap());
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
        let registration =
            spec["args"] == json!(["execution-methods"]) || spec["args"] == json!(["test-owners"]);
        let reply = if let Some(calls) = replies.as_array() {
            use std::{path::Path, time::Duration};
            let gh = env::current_dir().unwrap().join("gh");
            assert_eq!(
                env::current_exe().unwrap().file_name().unwrap(),
                "chrono-harness"
            );
            assert_eq!(
                Path::new(spec["program"].as_str().unwrap())
                    .canonicalize()
                    .unwrap(),
                gh.canonicalize().unwrap()
            );
            assert_eq!(spec["timeout_seconds"], 120);
            assert_eq!(spec["output_limit_bytes"], 64 * 1024 * 1024);
            assert!(spec["env"].get("GH_TOKEN").is_none());
            let digest = hash(&fs::read(gh).unwrap());
            assert_eq!(header["expected_sha256"], digest);
            assert!(request[split + 1..].is_empty());
            let args: Vec<String> = serde_json::from_value(spec["args"].clone()).unwrap();
            let reply = next_call(calls, "gh", &args);
            let timeout: Duration = serde_json::from_value(header["timeout"].clone()).unwrap();
            assert!(!timeout.is_zero());
            assert!(timeout <= Duration::from_millis(reply["max_ms"].as_u64().unwrap()));
            reply
        } else if replies["units"].is_array() && !registration {
            use std::{os::unix::fs::PermissionsExt, time::Duration};
            let root = env::current_dir().unwrap();
            let program = std::path::Path::new(spec["program"].as_str().unwrap());
            let name = if replies["checkout"] == true {
                program.to_str().unwrap()
            } else {
                program.strip_prefix(&root).unwrap().to_str().unwrap()
            };
            let args = serde_json::from_value::<Vec<String>>(spec["args"].clone()).unwrap();
            let reply = next_call(replies["units"].as_array().unwrap(), name, &args);
            assert_eq!(header["expected_sha256"], hash(&fs::read(program).unwrap()));
            let bootstrap = name == "chrono-host-bootstrap" && args == ["original-report-v1"];
            if bootstrap {
                assert_eq!(header["timeout"], json!({"secs":10,"nanos":0}));
                assert!(spec["env"].get("CHRONO_RELEASE_JOB").is_none());
                assert_eq!(spec["env"]["PATH"], json!(root));
                assert_eq!(
                    serde_json::from_slice::<Value>(&request[split + 1..]).unwrap(),
                    reply["stdin"]
                );
            } else {
                assert!(request[split + 1..].is_empty());
            }
            let timeout: Duration = serde_json::from_value(header["timeout"].clone()).unwrap();
            assert!(!timeout.is_zero() && timeout <= Duration::from_secs(10));
            if let Some(path) = replies.get("unit_path") {
                let path = path.as_str().unwrap();
                let expected = if name == "out/tool" {
                    // Setup and the preceding Git calls already consumed part of this unit.
                    assert!(timeout < Duration::from_secs(10));
                    format!("{}:{path}", root.display())
                } else {
                    path.to_owned()
                };
                assert_eq!(spec["env"]["PATH"], expected);
                assert!(spec["env"].get("CHRONO_PROCESS_FDS").is_none());
            }
            assert_eq!(
                spec["timeout_seconds"],
                timeout.as_secs() + u64::from(timeout.subsec_nanos() != 0)
            );
            assert_eq!(spec["output_limit_bytes"], 64 * 1024 * 1024);
            if let Some(checkout) = reply.get("clone") {
                let directory = std::path::Path::new(args.last().unwrap());
                fs::create_dir(directory).unwrap();
                fs::write(directory.join("mock.json"), checkout.to_string()).unwrap();
                fs::write(directory.join("calls"), "0").unwrap();
            }
            if let Some(fixture) = reply["download_fixture"].as_str() {
                assert_eq!(name, "gh");
                assert_eq!(args[..2], ["run", "download"]);
                assert_eq!(args[7], "--dir");
                fs::rename(fixture, &args[8]).unwrap();
            }
            if let Some(fixture) = reply["assemble_fixture"].as_str() {
                assert_eq!(args[0], "assemble");
                let output = args.iter().position(|arg| arg == "--output").unwrap();
                fs::rename(fixture, &args[output + 1]).unwrap();
            }
            if let Some(expected) = reply["input_bytes"].as_str() {
                assert_eq!(name, "gh");
                let [.., flag, path] = args.as_slice() else {
                    panic!("missing input path")
                };
                assert_eq!(flag, "--input");
                assert_eq!(fs::read(path).unwrap(), expected.as_bytes());
            }
            if reply["child"].is_string() {
                local_child(reply, &spec["env"]);
            } else if !bootstrap {
                assert_eq!(spec["env"]["CHRONO_RELEASE_JOB"], replies["job"]);
            }
            if let Some(target) = reply["build"].as_str() {
                fs::create_dir_all("out").unwrap();
                fs::write(target, target.as_bytes()).unwrap();
                fs::set_permissions(target, fs::Permissions::from_mode(0o755)).unwrap();
            }
            if name == "out/tool" && reply["preview"].is_object() {
                let release = &reply["preview"];
                let plan: Value = serde_json::from_slice(&fs::read(&args[4]).unwrap()).unwrap();
                assert_eq!(plan["version"], release["version"]);
                assert_eq!(plan["assets"], json!({"tool":"out/tool"}));
                assert_eq!(fs::read("bin/tool").unwrap(), b"tool");
                assert_eq!(fs::read("out/tool").unwrap(), b"tool");
                let dir = std::path::Path::new(&args[6]);
                let platform = format!("{}-{}", env::consts::OS, env::consts::ARCH);
                let file = format!("tool-{platform}");
                fs::create_dir(dir).unwrap();
                fs::copy("out/tool", dir.join(&file)).unwrap();
                fs::write(
                    dir.join("release.json"),
                    json!({"schema":"chrono-release/v1",
                    "version":release["version"],"source_commit":release["source_commit"],
                    "source_tree":release["source_tree"],"platforms":{platform:{"tool":{
                    "file":file,"size":4,"sha256":hash(b"tool")}}}})
                    .to_string(),
                )
                .unwrap();
            } else if name == "out/tool" {
                let directory = std::path::Path::new(&args[6]);
                assert!(root.join("bin/tool").is_file());
                let plan: Value = serde_json::from_slice(&fs::read(&args[4]).unwrap()).unwrap();
                assert_eq!(plan["version"], "1.0.0");
                assert_eq!(
                    plan["assets"],
                    json!({"tool":"out/tool","other":"out/other"})
                );
                fs::create_dir(directory).unwrap();
                let platform = format!("{}-{}", env::consts::OS, env::consts::ARCH);
                let mut members = json!({});
                for asset in ["tool", "other"] {
                    let filename = format!("{asset}-{platform}");
                    let source = format!("out/{asset}");
                    let bytes = fs::read(&source).unwrap();
                    assert_eq!(bytes, source.as_bytes());
                    fs::copy(&source, directory.join(&filename)).unwrap();
                    members[asset] =
                        json!({"file":filename,"size":bytes.len(),"sha256":hash(&bytes)});
                }
                let mut release = json!({"schema":"chrono-release/v1",
                    "version":"1.0.0","source_commit":"a".repeat(40),"source_tree":"b".repeat(40),
                    "platforms":{(platform.clone()):members}});
                let assets = &mut release["platforms"][&platform];
                match reply["fault"].as_str() {
                    Some("pack-source") => {
                        *assets = Value::Null;
                        release["source_tree"] = json!("c".repeat(40));
                    }
                    Some("pack-null") => *assets = Value::Null,
                    Some("pack-member") => {
                        assets.as_object_mut().unwrap().remove("tool");
                        fs::write(directory.join("extra"), b"x").unwrap();
                    }
                    Some("pack-extra") => fs::write(directory.join("extra"), b"x").unwrap(),
                    Some("pack-name") => {
                        assets["tool"]["file"] = json!("other");
                        fs::set_permissions(
                            directory.join(format!("tool-{platform}")),
                            fs::Permissions::from_mode(0o600),
                        )
                        .unwrap();
                    }
                    Some("pack-size") => assets["tool"]["size"] = json!(9),
                    Some("pack-hash") => assets["tool"]["sha256"] = json!(hash(b"wrong")),
                    Some("pack-mode") => fs::set_permissions(
                        directory.join(format!("tool-{platform}")),
                        fs::Permissions::from_mode(0o700),
                    )
                    .unwrap(),
                    Some("pack-first") => {
                        assets["other"]["size"] = json!(0);
                        assets["tool"]["file"] = json!("wrong");
                    }
                    // A child can create a destination after the output root was admitted.
                    Some("pack-manifest-exists") => fs::write(
                        directory.parent().unwrap().join("release.json"),
                        b"existing",
                    )
                    .unwrap(),
                    Some("pack-asset-exists") => fs::write(
                        directory.parent().unwrap().join(format!("tool-{platform}")),
                        b"existing",
                    )
                    .unwrap(),
                    Some("pack-asset-link") => std::os::unix::fs::symlink(
                        "missing",
                        directory.parent().unwrap().join(format!("tool-{platform}")),
                    )
                    .unwrap(),
                    _ => {}
                }
                fs::write(directory.join("release.json"), release.to_string()).unwrap();
            }
            if reply["fault"] == "drift" {
                fs::set_permissions("bin/tool", fs::Permissions::from_mode(0o700)).unwrap();
            }
            if reply["fault"] == "stage-mode" {
                fs::set_permissions("out/tool", fs::Permissions::from_mode(0o700)).unwrap();
            }
            if let Some(file) = reply["installed_tool"].as_str() {
                let file = std::path::Path::new(file);
                fs::create_dir_all(file.parent().unwrap()).unwrap();
                fs::write(file, b"tool").unwrap();
                fs::set_permissions(file, fs::Permissions::from_mode(0o755)).unwrap();
            }
            reply
        } else if replies["sequence"].is_array() && spec["args"][0] == "--no-replace-objects" {
            use std::{os::unix::fs::PermissionsExt, time::Duration};
            let args: Vec<String> = serde_json::from_value(spec["args"].clone()).unwrap();
            let reply = next_call(replies["sequence"].as_array().unwrap(), "git", &args);
            assert_eq!(
                spec["program"],
                json!(env::current_dir().unwrap().join("git"))
            );
            assert_eq!(header["expected_sha256"], hash(&fs::read("git").unwrap()));
            assert!(request[split + 1..].is_empty());
            let timeout: Duration = serde_json::from_value(header["timeout"].clone()).unwrap();
            assert!(!timeout.is_zero() && timeout <= Duration::from_secs(10));
            assert_eq!(spec["timeout_seconds"], timeout.as_secs() + 1);
            assert_eq!(spec["output_limit_bytes"], 64 * 1024 * 1024);
            // Workflow verification is after installation observation and before packing.
            if reply["fault"] == "mode" {
                fs::set_permissions(
                    ".chrono-harness/bin/chrono-host-release",
                    fs::Permissions::from_mode(0o700),
                )
                .unwrap();
            }
            reply
        } else {
            let scripted = replies["sequence"].as_array();
            let probe = replies.get("registration_probe");
            let (program, seconds) = if registration {
                let seconds = if let Some(probe) = probe {
                    assert_eq!(spec["env"]["PATH"], probe["runner_directory"]);
                    assert_eq!(spec["program"], probe["executable"]);
                    assert_eq!(header["expected_sha256"], probe["sha256"]);
                    probe["seconds"].as_u64().unwrap()
                } else {
                    assert_eq!(
                        std::path::Path::new(spec["program"].as_str().unwrap())
                            .parent()
                            .unwrap(),
                        std::path::Path::new(spec["env"]["PATH"].as_str().unwrap())
                    );
                    10
                };
                ("chrono-judge-registration", seconds)
            } else {
                (
                    "chrono-host-bootstrap",
                    if scripted.is_some() { 10 } else { 20 },
                )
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
            let reply = if let Some(calls) = scripted {
                let args: Vec<String> = serde_json::from_value(spec["args"].clone()).unwrap();
                assert_eq!(spec["output_limit_bytes"], 64 * 1024 * 1024);
                if registration && probe.is_some() {
                    assert_eq!(spec["timeout_seconds"], seconds);
                    let path = std::path::Path::new(spec["program"].as_str().unwrap());
                    assert_eq!(header["expected_sha256"], hash(&fs::read(path).unwrap()));
                } else {
                    assert_eq!(spec["timeout_seconds"], 10);
                    assert_eq!(header["expected_sha256"], hash(&fs::read(program).unwrap()));
                }
                next_call(calls, program, &args)
            } else {
                &replies[serde_json::to_string(&spec["args"]).unwrap()]
            };
            if reply["bulk"] != true {
                assert_eq!(
                    serde_json::from_slice::<Value>(&request[split + 1..]).unwrap(),
                    reply["stdin"]
                );
            }
            reply
        };
        if let Some(path) = reply["block_receipt"].as_str() {
            fs::create_dir(path).unwrap();
        }
        if let Some(path) = reply["occupied_archive"].as_str() {
            fs::write(path, b"prior").unwrap();
        }
        if let Some(path) = reply["retention_directory_leaf"].as_str() {
            fs::rename(path, format!("{path}-before")).unwrap();
            fs::write(path, b"directory leaf").unwrap();
        }
        let mut wire = Vec::new();
        let stdout = if reply["bulk"] == true {
            use chrono_bulk::{ENV, MAX_BYTES, Receiver};
            assert!(env::var_os(ENV).is_none());
            assert_eq!(spec["args"], json!(["original-report-v1"]));
            let receiver = Receiver::parse(
                "original-report-v1",
                spec["env"][ENV].as_str().unwrap(),
                MAX_BYTES,
                MAX_BYTES,
            )
            .unwrap();
            assert_eq!(request[split + 1..].len(), 80);
            let bytes = receiver.read(&request[split + 1..]).unwrap();
            let value: Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(value["operation"], "streams");
            let report = value["report"].as_str().unwrap();
            assert_eq!(report.len(), 1 << 26);
            assert!(report.bytes().all(|b| b == b'x'));
            drop(value);
            drop(bytes);
            let mut output = vec![b'y'; (1 << 26) + 2];
            output[0] = b'"';
            output[(1 << 26) + 1] = b'"';
            receiver.write(&mut wire, &output).unwrap();
            assert_eq!(wire.len(), 80);
            wire.as_slice()
        } else {
            reply["stdout"].as_str().unwrap().as_bytes()
        };
        let stderr = reply["stderr"].as_str().unwrap().as_bytes();
        let mut receipt = json!({"argv":spec["args"],"cwd":env::current_dir().unwrap(),"launcher_pid":std::process::id(),"child_pid":78,"executable":spec["program"],"sha256":header["expected_sha256"],"environment_digest":"env","exit_signal":null,"exit_code":reply["exit"],"failure":reply["failure"],"stdout_complete":true,"stderr_complete":true,"stdout_size":stdout.len(),"stderr_size":stderr.len(),"stdout_sha256":hash(stdout),"stderr_sha256":hash(stderr)});
        if replies["units"].is_array() {
            receipt["argv"]
                .as_array_mut()
                .unwrap()
                .insert(0, spec["program"].clone());
        }
        match reply["fault"].as_str() {
            Some("stdout-incomplete") => receipt["stdout_complete"] = json!(false),
            Some("stderr-incomplete") => receipt["stderr_complete"] = json!(false),
            Some("observation-error") => {
                receipt["stdout_complete"] = json!(false);
                receipt["failure"] = json!("bootstrap observation failed");
            }
            Some("digest") => receipt["stdout_sha256"] = json!("changed"),
            Some("err-digest") => receipt["stderr_sha256"] = json!(hash(stdout)),
            Some("out-size") => receipt["stdout_size"] = json!(3),
            Some("err-size") => receipt["stderr_size"] = json!(3),
            Some("child") => receipt["child_pid"] = json!(0),
            Some("launcher") => receipt["launcher_pid"] = json!(0),
            _ => {}
        }
        let terminal = serde_json::to_vec(&receipt).unwrap();
        let mut out = std::io::stdout().lock();
        if reply["split"] == true {
            if spec["output_limit_bytes"] == 4 {
                assert_eq!(spec["timeout_seconds"], 20);
                assert_eq!(spec["args"], json!(["original-report-v1"]));
                assert_eq!(
                    header["expected_sha256"],
                    hash(&fs::read("chrono-host-bootstrap").unwrap())
                );
            }
            let mut wire = Vec::new();
            let mut frame = |kind, len: u64, bytes: &[u8]| {
                wire.push(kind);
                wire.extend_from_slice(&len.to_be_bytes());
                wire.extend_from_slice(bytes);
            };
            frame(b'O', 2, &stdout[..2]);
            frame(b'E', 2, &stderr[..2]);
            if reply["fault"] == "short-out" || reply["fault"] == "short-err" {
                let tag = if reply["fault"] == "short-out" {
                    b'O'
                } else {
                    b'E'
                };
                frame(tag, 2, b"x");
                out.write_all(&wire).unwrap();
                return ExitCode::SUCCESS;
            }
            frame(b'O', 2, &stdout[2..]);
            frame(b'E', 2, &stderr[2..]);
            frame(b'O', 0, &[]);
            match reply["fault"].as_str() {
                Some("out-limit") => frame(b'O', 1, &[]),
                Some("err-limit") => frame(b'E', 1, &[]),
                Some("terminal-limit") => frame(b'T', 2_097_153, &[]),
                Some("unknown") => frame(b'?', 0, &[]),
                Some("missing") => (),
                Some("decode") => frame(b'T', 1, b"{"),
                Some("partial") => frame(b'T', 3, b"{}"),
                _ => frame(b'T', terminal.len() as u64, &terminal),
            }
            if reply["fault"] == "trailing" {
                wire.push(b'x');
            }
            out.write_all(&wire).unwrap();
            return ExitCode::SUCCESS;
        }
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
    let reply = if replies["ordered_snapshot_git"] == true {
        next_call(replies["sequence"].as_array().unwrap(), "git", args)
    } else {
        replies
            .get(&key)
            .unwrap_or_else(|| panic!("unexpected command {args:?}"))
    };
    if let Some(program) = reply["program"].as_str() {
        assert_eq!(env::current_exe().unwrap().file_name().unwrap(), program);
    }
    check_environment(reply);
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

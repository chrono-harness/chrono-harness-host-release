#[cfg(not(verus_keep_ghost))]
fn release_inputs() -> chrono_host_release::recipe::Loaded {
    use chrono_host_release::recipe::{Loaded, ReleasePlan, StageRow};
    Loaded {
        recipe: serde_json::from_value(json!({
            "schema":"chrono-release-build/v5", "projects":"registry", "tools":{},
            "rust_toolchain":"1.100.1", "rust_components":[], "manifests":["Cargo.toml"],
            "verification_operations":["check"], "consumer_staging":{
                "release_plan":"plan", "host_config":"host",
                "bindings":[{"asset":"tool","destinations":["bin/tool"]}]},
            "units":[{"kind":"build","id":"build","manifest":"Cargo.toml","asset":"tool",
                "needs":[],"handoff":"build-out"},
                {"kind":"verify","id":"verify","needs":["build"],"operation":"check",
                "rust_toolchain":false,"handoff":"verify-out"}],
            "collector":{"id":"collect","needs":["build","verify"],"package_asset":"tool",
                "dependency_metadata":"metadata"},
            "local_workers":1,"native_jobs":{},"native_frontends":{},"unit_costs":{},
            "limits":{"unit_seconds":10,"platform_seconds":20}
        }))
        .unwrap(),
        plan: ReleasePlan {
            schema: "chrono-release-plan/v1".into(),
            version: "1.0.0".into(),
            assets: [("tool".into(), "out/tool".into())].into(),
        },
        actions: Default::default(),
        contracts: Default::default(),
        staging: vec![StageRow {
            asset: "tool".into(),
            source: "out/tool".into(),
            destination: "bin/tool".into(),
        }],
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn promotion_reads_the_selected_attempt_and_rechecks_the_public_inventory() {
    use chrono_host_release::{
        delivery::{Config, promotion::prepare},
        identity::{Channel, Identity},
        publication::{Commands, Reply},
    };
    use sha2::{Digest, Sha256};
    fn digest(bytes: &[u8]) -> String {
        Sha256::digest(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    }

    const SOURCE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const TREE: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    const WORKFLOW: &str = ".github/workflows/release.yml";

    struct Archive<'a> {
        root: &'a Path,
        fault: &'a str,
        step: usize,
        public: Vec<Value>,
    }
    impl Commands for Archive<'_> {
        fn body(&mut self, _: &Value) -> Result<String, String> {
            panic!("promotion of an existing preview must only read")
        }
        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            self.step += 1;
            let tag = format!("v1.0.0-dev.11.3.g{SOURCE}");
            let get = |suffix: &str| {
                assert_eq!(program, "gh");
                assert_eq!(
                    args,
                    ["api", "--method", "GET", &format!("repos/x/y/{suffix}")]
                );
            };
            let mut release = json!({"schema":"chrono-release/v1","version":tag,
                "source_commit":SOURCE,"source_tree":TREE,"platforms":{"linux-x64":{"tool":"v"}}});
            if self.fault == "version" {
                release["version"] = json!("v1.0.1");
            }
            let published = json!({"id":41,"prerelease":true,"draft":false,"target_commitish":SOURCE,"tag_name":tag});
            let row = match self.step {
                1 => {
                    get("actions/runs/29/attempts/2");
                    let mut run = json!({"id":29,"run_attempt":2,"workflow_id":8,
                        "repository":{"full_name":"x/y"},"event":"workflow_dispatch",
                        "path":WORKFLOW,"head_sha":SOURCE,"status":"completed","conclusion":"success"});
                    match self.fault {
                        "unavailable" => run["conclusion"] = json!("failure"),
                        "attempt" => run["run_attempt"] = json!(1),
                        "other-failure" => {
                            run["id"] = json!(28);
                            run["conclusion"] = json!("failure");
                        }
                        "api" => return Err("preview transport".into()),
                        _ => {}
                    }
                    run
                }
                2 => {
                    assert_eq!(program, "git");
                    assert_eq!(
                        args,
                        [
                            "--no-replace-objects",
                            "rev-parse",
                            "--verify",
                            "--end-of-options",
                            &format!("{SOURCE}:{WORKFLOW}")
                        ]
                    );
                    return Ok(Reply {
                        exit: 0,
                        stdout: format!("{TREE}\n").into_bytes(),
                    });
                }
                3 | 5 | 6 | 8 => {
                    let (name, id) = if self.step <= 5 {
                        ("published-29-2", 51)
                    } else {
                        ("compiled-29-1", 52)
                    };
                    get(&format!(
                        "actions/runs/29/artifacts?name={name}&per_page=100"
                    ));
                    let id = match (self.fault, self.step) {
                        ("changed-publication-id", 5)
                        | ("wrong-package-id", 6)
                        | ("changed-package-id", 8) => 53,
                        _ => id,
                    };
                    let mut row = json!({"name":name,"id":id,"expired":false,
                        "size_in_bytes":255,"workflow_run":{"id":29,"head_sha":SOURCE}});
                    match (self.fault, self.step) {
                        ("missing", 6) | ("gone", 5) => json!({"total_count":0,"artifacts":[]}),
                        ("no-list", 3) => json!({"total_count":0}),
                        ("extra", 3) => json!({"total_count":1,"artifacts":[row,row]}),
                        ("ambiguous", 8) => json!({"total_count":2,"artifacts":[row]}),
                        ("reread-api", 5) => return Err("second request failed".into()),
                        (fault, step) => {
                            match (fault, step) {
                                ("changed-publication", 5) | ("changed-package", 8) => {
                                    row["digest"] = json!("different");
                                }
                                ("expired", 3)
                                | ("expired-again", 5)
                                | ("expired-package", 6)
                                | ("other-name", 3)
                                | ("other-head", 3)
                                | ("other-run", 3)
                                | ("bad-count", 3) => {
                                    row["expired"] = json!(true);
                                    match fault {
                                        "other-name" => row["name"] = json!("other"),
                                        "other-head" => {
                                            row["workflow_run"]["head_sha"] = json!(TREE)
                                        }
                                        "other-run" => row["workflow_run"]["id"] = json!(30),
                                        "expired-package" => row["id"] = json!(53),
                                        _ => {}
                                    }
                                }
                                _ => {}
                            }
                            let count = if fault == "bad-count" && step == 3 {
                                0
                            } else {
                                1
                            };
                            json!({"total_count":count,"artifacts":[row]})
                        }
                    }
                }
                4 | 7 => {
                    assert_eq!(program, "gh");
                    let (name, path) = if self.step == 4 {
                        ("published-29-2", "publication")
                    } else {
                        ("compiled-29-1", "platforms/test")
                    };
                    let dest = self.root.join("out/origin").join(path);
                    assert_eq!(
                        args,
                        [
                            "run",
                            "download",
                            "29",
                            "--repo",
                            "x/y",
                            "--name",
                            name,
                            "--dir",
                            dest.to_str().unwrap()
                        ]
                    );
                    if self.step == 4 && matches!(self.fault, "download-exit" | "no-directory") {
                        return Ok(Reply {
                            exit: if self.fault == "download-exit" { 7 } else { 0 },
                            stdout: vec![],
                        });
                    }
                    fs::create_dir(&dest).unwrap();
                    if self.step == 4 {
                        let dir = dest.join("release");
                        fs::create_dir(&dir).unwrap();
                        let mut assets = json!({});
                        for (file, contents) in [
                            ("install.sh", "install".to_owned()),
                            ("release.json", release.to_string()),
                            ("tool-linux-x64", "bytes".to_owned()),
                        ] {
                            let hash = digest(contents.as_bytes());
                            fs::write(dir.join(file), &contents).unwrap();
                            assets[file] = json!({"sha256":hash,"size":contents.len()});
                            self.public.push(json!({"name":file,"state":"uploaded","digest":format!("sha256:{hash}"),"size":contents.len()}));
                        }
                        if self.fault == "membership" {
                            assets.as_object_mut().unwrap().remove("tool-linux-x64");
                        }
                        if self.fault == "names" {
                            assets.as_object_mut().unwrap().remove("tool-linux-x64");
                            assets["wrong"] = json!({});
                        }
                        if self.fault == "size" {
                            assets["tool-linux-x64"]["size"] = json!(3);
                        }
                        if self.fault == "bytes" {
                            fs::write(dir.join("tool-linux-x64"), "other").unwrap();
                        }
                        let stream = |name: &str| {
                            fs::write(dest.join(name), b"ok").unwrap();
                            json!({"path":name,"size":2,"sha256":digest(b"ok")})
                        };
                        let mut receipt = json!({
                            "schema":"chrono-release-publication/v1","status":"passed",
                            "identity":{"channel":"preview","version":tag,"source_commit":SOURCE,
                                "source_tree":TREE,"verified_ci":{"run_id":11,"attempt":3}},
                            "lineage":{"kind":"github","run_id":"29","attempt":"2","job":"publish"},
                            "dependencies":{"package":{"result":"success","outputs":{
                                "artifact_id":"52","run_id":"29","attempt":"1"}}},
                            "result":{"release":published,"assets":assets},
                            "processes":[{"stdout":stream("stdout"),"stderr":stream("stderr"),"exit_code":0,
                                "observation":{"failure":null,"exit_signal":null,"engine_exit_code":0}}]
                        });
                        match self.fault {
                            "lineage" => receipt["lineage"]["attempt"] = json!("1"),
                            "future" => {
                                receipt["dependencies"]["package"]["outputs"]["attempt"] =
                                    json!("3")
                            }
                            "draft" => receipt["result"]["release"]["draft"] = json!(true),
                            "stream" => fs::write(dest.join("stderr"), "no").unwrap(),
                            "stable" => receipt["result"]["release"]["prerelease"] = json!(false),
                            _ => {}
                        }
                        fs::write(dest.join("receipt.json"), receipt.to_string()).unwrap();
                    } else {
                        let mut manifest = release;
                        if self.fault == "platform" {
                            manifest["platforms"]["linux-x64"] = json!({});
                        }
                        fs::write(dest.join("release.json"), manifest.to_string()).unwrap();
                    }
                    return Ok(Reply {
                        exit: 0,
                        stdout: vec![],
                    });
                }
                9 => {
                    get("actions/runs/11/attempts/3");
                    let attempt = if self.fault == "landing-attempt" {
                        11
                    } else {
                        3
                    };
                    json!({"id":11,"run_attempt":attempt,"workflow_id":1,"path":".github/workflows/check.yml",
                        "repository":{"full_name":"x/y"},"head_branch":"dev","event":"push",
                        "head_sha":SOURCE,"status":"completed","conclusion":"success"})
                }
                10 => {
                    get(&format!("releases/tags/{tag}"));
                    let mut current = published;
                    if self.fault == "public-source" {
                        current["target_commitish"] = json!("f".repeat(40));
                    }
                    if self.fault == "replaced" {
                        current["id"] = json!(42);
                    }
                    if self.fault == "public-draft" {
                        current["draft"] = json!(true);
                    }
                    if self.fault == "public-draft-type" {
                        current["draft"] = json!("false");
                    }
                    current
                }
                11 => {
                    get(&format!(
                        "releases/{}/assets?per_page=100",
                        if self.fault == "replaced" { 42 } else { 41 }
                    ));
                    if self.fault == "incomplete" {
                        self.public.pop();
                    }
                    let mut rows = self.public.clone();
                    for row in &mut rows {
                        row["checksum"] = row["digest"].clone();
                    }
                    if self.fault == "public-digest" {
                        let row = rows
                            .iter_mut()
                            .find(|r| r["name"] == "tool-linux-x64")
                            .unwrap();
                        row["digest"] = json!(format!("SHA256:{}", digest(b"bytes")));
                    }
                    json!(rows)
                }
                12 => {
                    get(&format!("git/ref/tags/{tag}"));
                    json!({"object":{"type":"commit","sha":SOURCE}})
                }
                step => panic!("unexpected step {step}: {args:?}"),
            };
            Ok(Reply {
                exit: 0,
                stdout: row.to_string().into_bytes(),
            })
        }
    }
    let mut loaded = release_inputs();
    loaded.plan.version = "v1.0.0".into();
    loaded
        .recipe
        .native_jobs
        .insert("test".into(), [("collect".into(), "package".into())].into());
    let config:Config=serde_json::from_value(json!({
        "schema":"chrono-release-delivery/v1",
        "publication":{"repository":"x/y","workflow_id":1,"workflow_path":".github/workflows/check.yml",
            "branch":"dev","stable_branch":"main"},
        "packages":{"test":{"directory":"package","platform":"linux-x64"}},
        "frontend":"release","tools":{},"curl":"curl",
        "installation":{"publisher":"publisher","directory":"bin","shell":"sh"},
        "promotion":{"workflow_id":8,"workflow_config":"workflow.json"}
    })).unwrap();
    let stable = Identity {
        channel: Channel::Stable,
        source_commit: SOURCE.into(),
        source_tree: TREE.into(),
        version: "v1.0.0".into(),
        verified_ci: None,
    };
    let environment: Environment = [
        ("CHRONO_RELEASE_PREVIEW_RUN", "29"),
        ("CHRONO_RELEASE_PREVIEW_ATTEMPT", "2"),
        ("CHRONO_RELEASE_RUN", "30"),
        ("CHRONO_RELEASE_SOURCE", SOURCE),
        ("CHRONO_RELEASE_CI_RUN_ID", "11"),
        ("CHRONO_RELEASE_CI_ATTEMPT", "3"),
    ]
    .into_iter()
    .map(|(k, v)| (k.into(), v.into()))
    .collect();
    // The registered workflow is read before any of the three run inputs.
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let mut missing = environment.clone();
    for key in [
        "CHRONO_RELEASE_PREVIEW_RUN",
        "CHRONO_RELEASE_PREVIEW_ATTEMPT",
        "CHRONO_RELEASE_RUN",
    ] {
        missing.remove(std::ffi::OsStr::new(key));
    }
    let mut mock = Archive {
        root,
        fault: "api",
        step: 0,
        public: vec![],
    };
    for (bytes, expected) in [
        (&b"!"[..], "expected value at line 1 column 1"),
        (
            &b"{}"[..],
            "E_RELEASE_PROMOTION: missing CHRONO_RELEASE_PREVIEW_RUN",
        ),
    ] {
        fs::write(root.join("workflow.json"), bytes).unwrap();
        let rejection = prepare(
            root,
            &root.join("out"),
            &config,
            &loaded,
            &stable,
            &missing,
            &mut mock,
        );
        assert_eq!(rejection.err().as_deref(), Some(expected));
        assert_eq!(mock.step, 0);
        assert!(!root.join("out").exists());
    }
    // Missing workflow fields must not mask a bad run or attempt. Even a
    // syntactically valid pair cannot start a request without both fields.
    let invalid = "E_RELEASE_PROMOTION: explicit positive preview run and attempt required";
    let missing_path = "E_RELEASE_PROMOTION: missing workflow path";
    let missing_publisher = "E_RELEASE_PROMOTION: missing publisher";
    {
        use std::os::unix::ffi::OsStringExt;
        let mut env = environment.clone();
        env.insert(
            "CHRONO_RELEASE_PREVIEW_ATTEMPT".into(),
            std::ffi::OsString::from_vec(vec![0xff]),
        );
        let result = prepare(
            root,
            &root.join("out"),
            &config,
            &loaded,
            &stable,
            &env,
            &mut mock,
        );
        assert_eq!(
            result.err().as_deref(),
            Some("E_RELEASE_PROMOTION: missing CHRONO_RELEASE_PREVIEW_ATTEMPT")
        );
        assert_eq!(mock.step, 0);
        assert!(!root.join("out").exists());
    }
    for (run, attempt, workflow, expected) in [
        ("29", "0", json!({}), invalid),
        ("0", "2", json!({}), invalid),
        ("", "2", json!({}), invalid),
        ("+29", "2", json!({}), invalid),
        ("29", "02", json!({}), invalid),
        ("29", "18446744073709551616", json!({}), invalid),
        ("184467440737095516160", "2", json!({}), invalid),
        ("29", "2", json!({}), missing_path),
        (
            "29",
            "2",
            json!({"workflow_path":WORKFLOW}),
            missing_publisher,
        ),
        (
            "30",
            "0",
            json!({}),
            "E_RELEASE_PROMOTION: preview must be a completed earlier run",
        ),
    ] {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        fs::write(root.join("workflow.json"), workflow.to_string()).unwrap();
        let mut env = environment.clone();
        env.insert("CHRONO_RELEASE_PREVIEW_RUN".into(), run.into());
        env.insert("CHRONO_RELEASE_PREVIEW_ATTEMPT".into(), attempt.into());
        let mut mock = Archive {
            root,
            fault: "api",
            step: 0,
            public: vec![],
        };
        let result = prepare(
            root,
            &root.join("out"),
            &config,
            &loaded,
            &stable,
            &env,
            &mut mock,
        );
        assert_eq!(result.err().as_deref(), Some(expected), "{run}/{attempt}");
        assert_eq!(mock.step, 0);
    }

    let unavailable = "required original preview run or artifact is unavailable";
    // Reject the workflow before requesting a list for the affected job. An
    // unusable second row still makes the first producer ambiguous.
    let publish = json!({"id":"publish","artifact_name":"published"});
    let package = json!({"id":"package","artifact_name":"compiled"});
    let publisher_error = "E_RELEASE_PROMOTION: missing or ambiguous registered job publish";
    let package_error = "E_RELEASE_PROMOTION: missing or ambiguous registered job package";
    let bad_prefix = "E_RELEASE_PROMOTION: artifact prefix must be an explicit literal name";
    for (jobs, calls, expected) in [
        (
            json!([publish,package,{"id":"publish"}]),
            2,
            publisher_error,
        ),
        (json!([package,publish,{"id":"package"}]), 5, package_error),
        (json!([{"id":42},{"id":"Publish"}]), 2, publisher_error),
        (json!({}), 2, "E_RELEASE_PROMOTION: missing workflow jobs"),
        (
            json!([publish,{"id":"package","artifact_name":3}]),
            5,
            "E_RELEASE_PROMOTION: missing artifact name",
        ),
        (json!([{"id":"publish","artifact_name":""}]), 2, bad_prefix),
        (
            json!([publish,{"id":"package","artifact_name":"compiled."}]),
            5,
            bad_prefix,
        ),
        (
            json!([{"id":"publish","artifact_name":"pré"}]),
            2,
            bad_prefix,
        ),
    ] {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let workflow =
            json!({"workflow_path":WORKFLOW,"delivery":{"publisher":"publish"},"jobs":jobs});
        fs::write(root.join("workflow.json"), workflow.to_string()).unwrap();
        fs::create_dir(root.join("out")).unwrap();
        let mut mock = Archive {
            root,
            fault: "ok",
            step: 0,
            public: vec![],
        };
        let result = prepare(
            root,
            &root.join("out"),
            &config,
            &loaded,
            &stable,
            &environment,
            &mut mock,
        );
        assert_eq!(result.err().as_deref(), Some(expected), "{jobs}");
        assert_eq!(mock.step, calls, "{jobs}");
    }

    let wrong = "original preview workflow attempt is not successful or has another identity";
    let bad = "original publication is not the matching successful preview";
    let mismatch = "original artifact identity, expiry or selected producer differs";
    let changed = "original artifact metadata changed during download";
    let ambiguous = "original artifact is missing or ambiguous";
    for (fault, calls, error) in [
        ("ok", 12, ""),
        ("api", 1, "preview transport"),
        ("attempt", 1, wrong),
        ("unavailable", 1, unavailable),
        ("other-failure", 1, wrong),
        ("lineage", 5, bad),
        ("stable", 5, bad),
        ("missing", 6, unavailable),
        ("changed-publication", 5, changed),
        ("changed-package", 8, changed),
        ("expired", 3, unavailable),
        ("expired-package", 6, unavailable),
        ("other-name", 3, mismatch),
        ("other-run", 3, mismatch),
        ("other-head", 3, mismatch),
        ("no-list", 3, "missing artifacts"),
        ("extra", 3, ambiguous),
        ("bad-count", 3, ambiguous),
        ("gone", 5, ambiguous),
        ("expired-again", 5, mismatch),
        ("ambiguous", 8, ambiguous),
        ("download-exit", 4, "original artifact download exited 7"),
        (
            "no-directory",
            4,
            "original artifact download produced no directory",
        ),
        ("reread-api", 5, "second request failed"),
        ("changed-publication-id", 5, mismatch),
        ("wrong-package-id", 6, mismatch),
        ("changed-package-id", 8, mismatch),
        ("future", 5, "current dependency cannot select package"),
        (
            "membership",
            8,
            "original publication asset membership differs",
        ),
        ("bytes", 8, "original publication asset bytes differ"),
        (
            "platform",
            8,
            "original package differs from the public preview binaries",
        ),
        ("draft", 5, bad),
        ("stream", 5, "original process/input bytes changed"),
        ("names", 8, "original publication asset membership differs"),
        ("size", 8, "original publication asset bytes differ"),
        (
            "version",
            8,
            "original public manifest identity or platforms differ",
        ),
        (
            "incomplete",
            11,
            "origin must remain a complete public release",
        ),
        (
            "landing-attempt",
            9,
            "original landing CI does not qualify this fixed source",
        ),
        (
            "public-draft",
            10,
            "origin must remain a complete public release",
        ),
        (
            "public-draft-type",
            10,
            "existing release has another source, tag or channel",
        ),
        (
            "public-digest",
            11,
            "remote asset identity conflicts: tool-linux-x64",
        ),
        (
            "public-source",
            10,
            "existing release has another source, tag or channel",
        ),
        ("replaced", 12, "original public release was replaced"),
    ] {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let output = root.join("out");
        fs::create_dir(&output).unwrap();
        fs::write(
            root.join("workflow.json"),
            json!({"workflow_path":WORKFLOW,
            "delivery":{"publisher":"publish"},"jobs":[{"id":"publish","artifact_name":"published"},
                {"id":"package","artifact_name":"compiled"}]})
            .to_string(),
        )
        .unwrap();
        let mut mock = Archive {
            root,
            fault,
            step: 0,
            public: vec![],
        };
        let result = prepare(
            root,
            &output,
            &config,
            &loaded,
            &stable,
            &environment,
            &mut mock,
        );
        match result {
            Ok(prepared) => {
                assert_eq!(fault, "ok");
                assert_eq!(prepared.selections["test"].attempt, "1");
                assert_eq!(prepared.observation["run"]["run_attempt"], 2);
                assert_eq!(prepared.observation["publication_artifact"]["id"], 51);
                assert_eq!(prepared.observation["package_artifacts"]["test"]["id"], 52);
            }
            Err(detail) => assert!(
                !error.is_empty() && detail.ends_with(error),
                "{fault}: {detail}"
            ),
        }
        assert_eq!(mock.step, calls, "{fault}");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recipe_path_errors_precede_json_and_incremental_requires_a_present_boolean() {
    use chrono_host_release::recipe::{CONFIG, Loaded, Recipe, read_json};
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let target = root.join("real");
    fs::create_dir(&target).unwrap();
    fs::write(target.join("bad.json"), b"{").unwrap();
    std::os::unix::fs::symlink(&target, root.join("alias")).unwrap();
    assert_eq!(
        read_json(root, "alias/bad.json").unwrap_err(),
        format!(
            "symlink path is not allowed: {}",
            root.join("alias").display()
        )
    );
    let malformed = read_json(root, "real/bad.json").unwrap_err();
    assert!(malformed.contains("EOF"), "{malformed}");
    let missing = read_json(root, "real/missing.json").unwrap_err();
    assert!(missing.starts_with(&format!(
        "E_RELEASE_RECIPE: {}: ",
        root.join("real/missing.json").display()
    )));

    let mut recipe = serde_json::to_value(release_inputs().recipe).unwrap();
    assert!(recipe.get("rust_incremental").is_none());
    assert_eq!(
        serde_json::from_value::<Recipe>(recipe.clone())
            .unwrap()
            .rust_incremental,
        None
    );
    for value in [false, true] {
        recipe["rust_incremental"] = json!(value);
        assert_eq!(
            serde_json::from_value::<Recipe>(recipe.clone())
                .unwrap()
                .rust_incremental,
            Some(value)
        );
    }
    let path = root.join(CONFIG);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    for bad in [Value::Null, json!(0), json!("false")] {
        recipe["rust_incremental"] = bad;
        fs::write(&path, recipe.to_string()).unwrap();
        let error = Loaded::load(root).unwrap_err();
        assert!(
            error.starts_with("E_RELEASE_RECIPE: invalid type:")
                && error.ends_with("expected a boolean"),
            "{error}"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recipe_registration_binds_the_child_digest_and_the_recipe_timeout() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let command = "template-next-version-v1";
    let host = root.join(command);
    fs::create_dir(&host).unwrap();
    let runner_dir = root.join("runner");
    let registration_dir = root.join("registration");
    fs::create_dir(&runner_dir).unwrap();
    fs::create_dir(&registration_dir).unwrap();
    fs::copy(
        env!("CARGO_BIN_EXE_chrono-release-query-mock"),
        runner_dir.join("chrono-harness"),
    )
    .unwrap();
    // The Rust runner mock observes the launch header without executing this file.
    let executable = registration_dir.join("chrono-judge-registration");
    fs::write(&executable, b"registration fixture bytes").unwrap();
    let path = std::env::join_paths([&runner_dir, &registration_dir]).unwrap();
    let mut loaded = release_inputs();
    loaded.recipe.limits.unit_seconds = 37;
    let methods = recipe_files(&host, loaded).to_string();

    for (failure, exit, stdout, stderr, diagnostic) in [
        (
            Some("observation timed out"),
            7,
            "{",
            "child diagnostic\n",
            "observation timed out",
        ),
        (None, 7, "{", "child diagnostic\n", "child diagnostic"),
        (
            None,
            0,
            methods.as_str(),
            "",
            "E_RELEASE_RECIPE: missing tool binding: git",
        ),
    ] {
        fs::write(host.join("calls"), b"0").unwrap();
        let script = json!({
            "registration_probe":{
                "runner_directory":runner_dir, "executable":executable,
                "sha256":"ea00c6d00b447016b088adedfe95d075ed70961d64d092e4e5aa44e0bdd7b2d5",
                "seconds":37
            },
            "sequence":[{
                "program":"chrono-judge-registration", "args":["execution-methods"],
                "stdin":{}, "exit":exit, "stdout":stdout, "stderr":stderr, "failure":failure
            }]
        });
        fs::write(host.join("mock.json"), script.to_string()).unwrap();
        let out = run_cli(
            &root,
            command,
            &["out", "--collect"],
            b"",
            &[("PATH", path.to_str().unwrap())],
        );
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty(), "{out:?}");
        assert_eq!(out.stderr, format!("{diagnostic}\n").as_bytes());
        assert_eq!(fs::read(host.join("calls")).unwrap(), b"1");
        assert!(!root.join("out").exists());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recipe_overlap_uses_components_in_both_directions() {
    use chrono_host_release::recipe::overlaps;
    for (left, right, expected) in [
        ("bin", "bin/tool", true),
        ("bin/", "bin//./tool", true),
        ("bin/tool", "bin/tool", true),
        ("bin", "binary", false),
        ("bin/tool", "bin/tools", false),
    ] {
        assert_eq!(overlaps(left, right), expected);
        assert_eq!(overlaps(right, left), expected);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recipe_checks_destination_owners_before_reading_projects() {
    use chrono_host_release::recipe::{CONFIG, Loaded};
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let loaded = release_inputs();
    fs::create_dir_all(root.join(CONFIG).parent().unwrap()).unwrap();
    fs::write(
        root.join(CONFIG),
        serde_json::to_vec(&loaded.recipe).unwrap(),
    )
    .unwrap();
    fs::write(root.join("plan"), serde_json::to_vec(&loaded.plan).unwrap()).unwrap();
    let owner = json!({"path":"bin/","tracked":false});
    for invalid in [
        json!([]),
        json!([{"path":"bin/","tracked":true}]),
        json!([{"path":"bin/"}]),
        json!([owner,{"path":"bin/tool","tracked":false}]),
    ] {
        fs::write(root.join("host"), json!({"artifacts":invalid}).to_string()).unwrap();
        assert!(
            Loaded::load(root)
                .unwrap_err()
                .contains("one untracked artifact")
        );
    }
    // Missing projects input stops the loader before the external registration command.
    fs::write(root.join("host"), json!({"artifacts":[owner]}).to_string()).unwrap();
    assert!(Loaded::load(root).unwrap_err().contains("/registry:"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recipe_checks_each_path_group_before_starting_the_collector() {
    use chrono_host_release::recipe::CONFIG;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let command = "template-next-version-v1";
    let host = root.join(command);
    fs::create_dir(&host).unwrap();
    let methods = recipe_files(&host, release_inputs());
    mock(root, "chrono-judge-registration");
    replies(
        &host,
        &[(
            &["execution-methods"],
            json!({"stdin":{},"exit":0,"stdout":methods.to_string(),"stderr":""}),
        )],
    );
    let mut base: Value = serde_json::from_slice(&fs::read(host.join(CONFIG)).unwrap()).unwrap();
    base["native_jobs"] = json!({"os":{"build":"compile","verify":"test","collect":"pack"}});
    base["native_frontends"] = json!({"os":{"job":"prepare","directory":"tools",
        "executable":"tool","bootstrap_report":"report","cost":"fixed",
        "bootstrap_profile":".chrono-harness/ci/profile"}});
    fs::write(
        host.join("host"),
        json!({"artifacts":[
            {"path":"bin/","tracked":false},{"path":"out/","tracked":false},
            {"path":"logs/","tracked":false},{"path":"src/","tracked":true}
        ]})
        .to_string(),
    )
    .unwrap();
    let check = |recipe: &Value, expected: &str| {
        fs::write(host.join(CONFIG), recipe.to_string()).unwrap();
        let out = cli(root, command, &["out", "--collect"], b"");
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty() && !root.join("out").exists());
        assert_eq!(
            String::from_utf8(out.stderr).unwrap(),
            format!("E_RELEASE_RECIPE: {expected}\n"),
            "{recipe}"
        );
    };
    // A valid recipe reaches subsequent tool resolution. No real tool runs.
    let accepted = "missing tool binding: git";
    check(&base, accepted);
    let destination = "overlapping consumer destination";
    let invalid = "duplicate consumer asset or invalid destinations";
    for (paths, result) in [
        (json!(["bin/tool", "bin/toolbox"]), accepted),
        (json!(["bin/tool", "bin/tool/report"]), destination),
        (json!(["bin/tool/report", "bin/tool"]), destination),
        (
            json!(["bin/one", "bin/tool", "bin/./tool//report"]),
            destination,
        ),
        (json!(["bin/tool", "out/tool"]), destination),
        (json!(["bin/tool", "bin/tool"]), invalid),
        (json!([]), invalid),
    ] {
        let mut recipe = base.clone();
        recipe["consumer_staging"]["bindings"][0]["destinations"] = paths;
        check(&recipe, result);
    }
    let mut repeated = base.clone();
    repeated["consumer_staging"]["bindings"]
        .as_array_mut()
        .unwrap()
        .push(json!({"asset":"tool","destinations":["bin/b"]}));
    check(&repeated, invalid);
    let handoff = "overlapping release handoff directory";
    let frontend = "invalid or overlapping native frontend binding";
    let jobs = "native jobs need explicit exact unique unit bindings";
    let evidence = "failure evidence needs nonoverlapping untracked artifact owners";
    let mut unknown = base.clone();
    unknown["consumer_staging"]["bindings"][0] = json!({"asset":"unknown","destinations":[]});
    check(&unknown, "unknown consumer asset");
    let mut missing = base.clone();
    missing["consumer_staging"]["bindings"] = json!([]);
    check(&missing, "release staging must cover every asset");
    let mut second = base.clone();
    second["native_jobs"]["two"] = base["native_jobs"]["os"].clone();
    second["native_frontends"]["two"] = base["native_frontends"]["os"].clone();
    check(&second, frontend);
    second["native_frontends"]["two"]["job"] = json!("second");
    check(&second, accepted);
    second["native_jobs"]["two"]["collect"] = json!("test");
    check(&second, jobs);
    let mut failed = base.clone();
    failed["failure_evidence"] = json!({"check":["logs/ok/","src/bad/","missing-slash"]});
    check(&failed, evidence);
    for (pointer, value, expected) in [
        ("/units/1/handoff", json!("build-out/unit"), handoff),
        ("/units/1/handoff", json!("out/tool"), handoff),
        ("/units/1/handoff", json!("bin"), handoff),
        (
            "/collector/dependency_metadata",
            json!("verify-out/info"),
            "collector metadata overlaps handoff",
        ),
        ("/native_jobs/os/collect", json!("compile"), jobs),
        (
            "/native_jobs/os",
            json!({"build":"compile","verify":"test"}),
            jobs,
        ),
        (
            "/native_frontends",
            json!({}),
            "native frontends need exact platform membership",
        ),
        ("/native_frontends/os/job", json!("pack"), frontend),
        (
            "/native_frontends/os/directory",
            json!("bin/tool"),
            frontend,
        ),
        (
            "/native_frontends/os/directory",
            json!("metadata"),
            frontend,
        ),
        ("/native_frontends/os/directory", json!("out"), frontend),
        (
            "/native_frontends/os/directory",
            json!("build-out"),
            frontend,
        ),
        (
            "/native_frontends/os/bootstrap_report",
            json!("tool/log"),
            frontend,
        ),
        (
            "/failure_evidence",
            json!({"check":["logs/a/","logs/ab/"]}),
            accepted,
        ),
        ("/failure_evidence", json!({"check":["src/a/"]}), evidence),
        ("/failure_evidence", json!({"check":["absent/"]}), evidence),
        (
            "/failure_evidence",
            json!({"check":["logs/a/","logs/a/b/"]}),
            evidence,
        ),
        (
            "/failure_evidence",
            json!({"check":["logs/b"]}),
            "failure evidence needs directories ending in /",
        ),
        (
            "/failure_evidence",
            json!({"other":["logs/"]}),
            "invalid failure evidence operation or directories",
        ),
    ] {
        let mut recipe = base.clone();
        *recipe.pointer_mut(pointer).unwrap() = value;
        check(&recipe, expected);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn dependency_selection_binds_local_and_native_producers_before_reading_rows() {
    use chrono_host_release::{
        receipt::{Kind, Lineage, select},
        recipe::{NativeFrontend, Scope},
    };
    let mut loaded = release_inputs();
    let mut source = Lineage {
        kind: Kind::Local,
        run_id: "50".into(),
        attempt: "2".into(),
        job: "verify".into(),
    };
    let scope = Scope::Unit("verify");
    let row =
        json!({"result":"success","outputs":{"artifact_id":"10","run_id":"50","attempt":"1"}});
    let bytes = |rows: Value| serde_json::to_vec(&rows).unwrap();
    let local = select(&loaded, scope, &source, &bytes(json!({"build":row}))).unwrap();
    assert_eq!(local.units["build"].job, "build");
    assert!(local.frontend.is_none());
    source.job = "test".into();
    let reject = |result: Result<_, String>, message: &str| {
        assert!(result.unwrap_err().contains(message));
    };
    reject(
        select(&loaded, scope, &source, b"?"),
        "local producing job differs",
    );
    source.kind = Kind::Github;
    reject(
        select(&loaded, scope, &source, b"?"),
        "ambiguous native producing job",
    );
    let bindings = std::collections::BTreeMap::from([
        ("build".into(), "compile".into()),
        ("verify".into(), "test".into()),
    ]);
    loaded
        .recipe
        .native_jobs
        .insert("one".into(), bindings.clone());
    loaded.recipe.native_jobs.insert("two".into(), bindings);
    reject(
        select(&loaded, scope, &source, b"?"),
        "ambiguous native producing job",
    );
    // A different producing job for the same unit is not a second match.
    loaded
        .recipe
        .native_jobs
        .get_mut("two")
        .unwrap()
        .insert("verify".into(), "other-test".into());
    loaded.recipe.native_frontends.insert(
        "one".into(),
        NativeFrontend {
            job: "tool".into(),
            directory: "bin".into(),
            executable: "release".into(),
            bootstrap_profile: "minimal".into(),
            bootstrap_report: "report".into(),
            cost: "read".into(),
        },
    );
    for rows in [
        json!({"compile":row}),
        json!({"compile":row, "other":row}),
        json!({"compile":row, "tool":row, "extra":row}),
    ] {
        reject(
            select(&loaded, scope, &source, &bytes(rows)),
            "membership differs",
        );
    }
    let jobs = bytes(json!({"compile":row, "tool":row}));
    let remote = select(&loaded, scope, &source, &jobs).unwrap();
    assert_eq!(remote.units["build"].job, "compile");
    assert_eq!(remote.frontend.unwrap().job, "tool");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn receipt_recomputes_mixed_dependencies_before_reading_frontend_metadata() {
    use chrono_host_release::{
        receipt::{self, Kind, Lineage, Selection},
        recipe::{NativeFrontend, Unit},
    };
    use sha2::{Digest, Sha256};

    let mut loaded = release_inputs();
    let Unit::Verify { needs, .. } = &mut loaded.recipe.units[1] else {
        unreachable!()
    };
    needs.push("second".into());
    loaded.recipe.units.insert(
        1,
        Unit::Build {
            id: "second".into(),
            manifest: "other.toml".into(),
            asset: "other".into(),
            needs: vec![],
            handoff: "second-out".into(),
        },
    );
    loaded.recipe.native_jobs.insert(
        "one".into(),
        [
            ("build".into(), "compile".into()),
            ("second".into(), "compile2".into()),
            ("verify".into(), "test".into()),
            ("collect".into(), "aggregate".into()),
        ]
        .into(),
    );
    loaded.recipe.native_frontends.insert(
        "one".into(),
        NativeFrontend {
            job: "tool".into(),
            directory: "bin".into(),
            executable: "release".into(),
            bootstrap_profile: ".chrono-harness/ci/bootstrap.json".into(),
            bootstrap_report: "report".into(),
            cost: "read".into(),
        },
    );
    let unit = &loaded.recipe.units[2];
    let parent = Lineage {
        kind: Kind::Github,
        job: "aggregate".into(),
        run_id: "50".into(),
        attempt: "2".into(),
    };
    let selection = Selection {
        job: "test".into(),
        run_id: "50".into(),
        attempt: "2".into(),
        artifact_id: "13".into(),
    };
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let dir = root.join("verify-out");
    fs::create_dir(&dir).unwrap();
    let original = |path: &str, bytes: &[u8]| {
        fs::write(dir.join(path), bytes).unwrap();
        let sha = Sha256::digest(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>();
        json!({"path":path,"size":bytes.len(),"sha256":sha})
    };
    let old = json!({"job":"compile","run_id":"40","attempt":"1","artifact_id":"10"});
    let current = json!({"job":"compile2","run_id":"50","attempt":"1","artifact_id":"11"});
    let frontend = json!({"job":"tool","run_id":"50","attempt":"1","artifact_id":"12"});
    let rows = json!({"compile":{"result":"skipped","outputs":{"artifact_id":""}},
        "compile2":{"result":"success","outputs":{"run_id":"50","attempt":"1","artifact_id":"11"}},
        "tool":{"result":"success","outputs":{"run_id":"50","attempt":"1","artifact_id":"12"}}});
    let expected_unit = json!({"kind":"verify","id":"verify","needs":["build","second"],
        "operation":"check","rust_toolchain":false,"handoff":"verify-out"});
    assert_eq!(unit.value(), expected_unit);
    assert_eq!(
        loaded.recipe.units[0].value(),
        json!({"kind":"build","id":"build",
        "manifest":"Cargo.toml","asset":"tool","needs":[],"handoff":"build-out"})
    );
    let receipt = json!({"schema":"chrono-release-unit/v1","status":"passed","failure":null,
        "context":{},"unit":expected_unit,"lineage":{"kind":"github","job":"test","run_id":"50","attempt":"2"},
        "started_ns":1,"finished_ns":2,"processes":[{"exit_code":0,
            "stdout":original("stdout",b""),"stderr":original("stderr",b"")}],
        "retained_selections":{"compile":old},"selected":{"build":old,"second":current},
        "frontend_selection":frontend});
    let check = |rows: &Value, mut record: Value, expected: &str| {
        record["dependency_input"] = original(
            "dependency-context.json",
            &serde_json::to_vec(rows).unwrap(),
        );
        fs::write(
            dir.join("receipt.json"),
            serde_json::to_vec(&record).unwrap(),
        )
        .unwrap();
        let result = receipt::read(&loaded, &root, &json!({}), &parent, unit, &selection);
        assert_eq!(
            result.err().unwrap(),
            format!("E_RELEASE_RECEIPT: {expected}")
        );
    };
    // Deliberately omit the next input. No frontend command should be reached.
    let mut changed = receipt.clone();
    changed["unit"]["rust_toolchain"] = json!(true);
    check(&rows, changed, "incompatible or failed selected receipt");
    check(
        &rows,
        receipt.clone(),
        "missing original frontend metadata reference",
    );
    // The caller has no source fields. The reference and the retained
    // bytes must both pass before looking for a commit or starting a query.
    let mut declared = receipt.clone();
    declared["frontend_input"] = original("other.json", b"{}");
    check(
        &rows,
        declared.clone(),
        "missing original frontend metadata reference",
    );
    fs::create_dir(dir.join("frontend")).unwrap();
    declared["frontend_input"] = original("frontend/frontend.json", b"{}");
    check(&rows, declared.clone(), "missing source_commit");
    fs::write(dir.join("frontend/frontend.json"), b"[]").unwrap();
    check(&rows, declared, "original process/input bytes changed");
    let mut wrong = receipt.clone();
    wrong["frontend_selection"]["artifact_id"] = json!("14");
    check(
        &rows,
        wrong,
        "selected dependencies differ from original current input",
    );
    let mut extra = receipt.clone();
    extra["retained_selections"]["tool"] = frontend;
    check(
        &rows,
        extra.clone(),
        "retained producer is not a registered dependency",
    );
    let mut bad_frontend = rows.clone();
    bad_frontend["tool"]["result"] = json!("failure");
    check(
        &bad_frontend,
        receipt.clone(),
        "failed or incompatible current dependency: tool",
    );
    check(
        &bad_frontend,
        extra.clone(),
        "retained producer is not a registered dependency",
    );
    let mut broken = rows.clone();
    broken["compile"]["outputs"]["artifact_id"] = json!("10");
    let first = "skipped dependency differs from retained producer: compile";
    check(&broken, receipt.clone(), first);
    broken["compile2"]["result"] = json!("failure");
    check(&broken, extra.clone(), first);
    broken["compile"] = rows["compile"].clone();
    check(
        &broken,
        extra,
        "failed or incompatible current dependency: compile2",
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn compiler_check_only_reads_the_selector_after_a_matching_version() {
    use chrono_host_release::receipt::compiler_observations;
    for observation in [Err("version"), Ok(false)] {
        assert_eq!(
            compiler_observations(|| observation, || panic!()),
            observation
        );
    }
    for observation in [Err("path"), Ok(false), Ok(true)] {
        assert_eq!(
            compiler_observations(|| Ok(true), || observation),
            observation
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn selected_assets_keep_all_destinations_in_plan_order_and_the_first_error() {
    use chrono_host_release::{recipe::StageRow, staging::Staging};
    let mut loaded = release_inputs();
    loaded
        .plan
        .assets
        .insert("other".into(), "out/other".into());
    loaded.staging.push(StageRow {
        asset: "other".into(),
        source: "out/other".into(),
        destination: "bin/other".into(),
    });
    let mut alias = loaded.staging[0].clone();
    alias.destination = "bin/alias".into();
    loaded.staging.push(alias);
    let valid = json!({"path":"out/tool","error":null,"sha256":"a".repeat(64),"size":9,"mode":493});
    let mut assets = json!({"tool":{"identity":valid}});
    let tmp = tempfile::tempdir().unwrap();
    let mut empty = Staging::selected(&loaded, &json!({})).unwrap();
    assert!(empty.destinations().is_empty());
    empty.copy(tmp.path()).unwrap();
    assert!(empty.observe(tmp.path(), "staged", None));
    assert_eq!(
        empty.receipt()["observations"],
        json!([{"phase":"staged","operation":null,"matches":true,"files":[]}])
    );
    let mut chosen = Staging::selected(&loaded, &assets).unwrap();
    assert_eq!(chosen.destinations(), ["bin/tool", "bin/alias"]);
    // The shared missing source is recorded once, both destinations still appear.
    assert!(!chosen.observe(tmp.path(), "staged", None));
    let failed = chosen.receipt();
    let files = failed["observations"][0]["files"].as_array().unwrap();
    assert_eq!(
        files
            .iter()
            .map(|f| f["path"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["bin/alias", "bin/tool", "out/tool"]
    );
    assert!(
        files
            .iter()
            .all(|f| f["error"].is_string() && f["mode"].is_null())
    );
    assets["other"] = assets["tool"].clone();
    assets["other"]["identity"]["path"] = json!("out/other");
    let both = Staging::selected(&loaded, &assets).unwrap();
    assert_eq!(both.destinations(), ["bin/tool", "bin/other", "bin/alias"]);
    let failure = |v: &serde_json::Value| Staging::selected(&loaded, v).err().unwrap();
    assets["other"]["identity"]["sha256"] = json!("");
    assert_eq!(
        failure(&assets),
        "E_RELEASE_TRANSPORT: invalid executable digest"
    );
    assets["tool"]["identity"]["error"] = json!("read failed");
    assert_eq!(
        failure(&assets),
        "E_RELEASE_STAGING: selected source identity differs from release plan"
    );
    assets["unknown"] = json!({});
    assert_eq!(
        failure(&assets),
        "E_RELEASE_STAGING: unknown selected release asset"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn consumption_resolves_needs_before_rejecting_the_mapping_or_staging() {
    use chrono_host_release::{
        receipt::{Verified, verify_consumption},
        recipe::Unit,
    };
    let mut loaded = release_inputs();
    let mut check = |needs: &[&str], assets: Value| {
        let Unit::Verify { needs: ids, .. } = &mut loaded.recipe.units[1] else {
            unreachable!()
        };
        *ids = needs.iter().map(|s| s.to_string()).collect();
        let original = Verified {
            directory: Default::default(),
            sha256: String::new(),
            receipt: json!({"unit":{"id":"verify"},"assets":{},"selected":{}}),
        };
        verify_consumption(&loaded, &original, &assets).unwrap_err()
    };
    // A loaded recipe rejects these malformed dependencies earlier. At the
    // receipt boundary they distinguish doing lookups in order from sorting,
    // reversing, or checking an incomplete association too early.
    assert_eq!(
        check(&["missing", "build"], json!({})),
        "E_RELEASE_RECIPE: unknown explicit release unit: missing"
    );
    assert_eq!(
        check(&["build", "verify"], json!({})),
        "E_RELEASE_RECEIPT: missing selected build asset"
    );
    assert_eq!(
        check(&["build", "verify"], json!({"tool":{}})),
        "E_RELEASE_RECEIPT: verifier dependency is not a build"
    );
    assert_eq!(
        check(&["build"], json!({"tool":{}})),
        "E_RELEASE_RECEIPT: selected binary or producer lineage changed after verification"
    );
    assert_eq!(
        check(&[], json!({})),
        "E_RELEASE_RECEIPT: missing consumer staging observations"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn consumption_uses_asset_and_producer_names_in_their_own_maps() {
    use chrono_host_release::{
        receipt::{Verified, verify_consumption},
        recipe::{StageRow, Unit},
    };
    let mut loaded = release_inputs();
    // The recipe has unique unit ids and unique assets, but the two sets
    // need not be disjoint. Neither map is indexed by iteration position.
    loaded.recipe.units.push(Unit::Build {
        id: "tool".into(),
        manifest: "other.toml".into(),
        asset: "build".into(),
        needs: vec![],
        handoff: "second-out".into(),
    });
    loaded
        .plan
        .assets
        .insert("build".into(), "out/build".into());
    loaded.staging.push(StageRow {
        asset: "build".into(),
        source: "out/build".into(),
        destination: "bin/build".into(),
    });
    let Unit::Verify { needs, .. } = &mut loaded.recipe.units[1] else {
        unreachable!()
    };
    needs.insert(0, "tool".into());
    let file = |path: &str, size: u64| {
        json!({"path":path, "size":size,"mode":493,"error":null,
        "sha256":if size==1 {"a".repeat(64)} else {"b".repeat(64)}})
    };
    let assets = json!({
        "tool":{"identity":file("out/tool",1),"selection":{"job":"first"}},
        "build":{"identity":file("out/build",2),"selection":{"job":"second"}}
    });
    let files = json!([
        file("out/tool", 1),
        file("bin/build", 2),
        file("out/build", 2),
        file("bin/tool", 1)
    ]);
    let receipt = json!({"unit":{"id":"verify"},"assets":assets,
    "selected":{"build":{"job":"first"},"tool":{"job":"second"}},
    "consumer_staging":{"observations":[
        {"phase":"staged","operation":null,"matches":true,"files":files},
        {"phase":"before-verification","operation":"check","matches":true,"files":files},
        {"phase":"after-verification","operation":"check","matches":true,"files":files}
    ]}});
    let check = |receipt| {
        verify_consumption(
            &loaded,
            &Verified {
                directory: Default::default(),
                sha256: String::new(),
                receipt,
            },
            &assets,
        )
    };
    check(receipt.clone()).unwrap();
    for field in ["assets", "selected"] {
        let mut changed = receipt.clone();
        changed[field]["build"] = receipt[field]["tool"].clone();
        changed[field]["tool"] = receipt[field]["build"].clone();
        assert_eq!(
            check(changed).unwrap_err(),
            "E_RELEASE_RECEIPT: selected binary or producer lineage changed after verification"
        );
    }
    let mut bad = receipt.clone();
    bad["consumer_staging"]["observations"][0]["matches"] = json!(false);
    bad["consumer_staging"]["observations"][1]["files"][0]["path"] = Value::Null;
    bad["consumer_staging"]["observations"][2]["files"] = Value::Null;
    assert_eq!(check(bad).unwrap_err(), "E_RELEASE_RECEIPT: missing path");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn verifier_consumes_one_source_and_every_destination_only_for_its_own_build() {
    use chrono_host_release::{
        receipt::{Verified, verify_consumption},
        recipe::StageRow,
    };
    let mut loaded = release_inputs();
    let mut alias = loaded.staging[0].clone();
    alias.destination = "alt/tool".into();
    loaded.staging.push(alias);
    loaded.staging.insert(
        0,
        StageRow {
            asset: "other".into(),
            source: "out/other".into(),
            destination: "bin/other".into(),
        },
    );
    let file =
        |path: &str| json!({"path":path,"sha256":"a".repeat(64),"mode":493,"size":9,"error":null});
    let selected = json!({"job":"first"});
    let asset = json!({"identity":file("out/tool"),"selection":selected});
    // The observation is deliberately out of order. The collector also has
    // another build whose identity must never enter this verifier's trace.
    let files = [file("bin/tool"), file("out/tool"), file("alt/tool")];
    let rows = ["staged", "before-verification", "after-verification"].map(|phase| {
        json!({"phase":phase, "matches":true, "files":files,
            "operation":if phase == "staged" {None} else {Some("check")}})
    });
    let check = |asset: &Value, rows: Value| {
        let receipt = json!({"unit":{"id":"verify"}, "assets":{"tool":asset},
            "selected":{"build":selected},"consumer_staging":{"observations":rows}});
        verify_consumption(
            &loaded,
            &Verified {
                directory: Default::default(),
                sha256: String::new(),
                receipt,
            },
            &json!({"tool":asset, "other":{"identity":null}}),
        )
    };
    check(&asset, json!(rows)).unwrap();
    let mismatch =
        "E_RELEASE_RECEIPT: verification staging phase, file membership or identity differs";
    for index in 0..3 {
        let mut missing = json!(rows);
        missing[index]["files"]
            .as_array_mut()
            .unwrap()
            .remove(index);
        assert_eq!(check(&asset, missing).unwrap_err(), mismatch);
        let mut extra = json!(rows);
        extra[index]["files"]
            .as_array_mut()
            .unwrap()
            .push(files[index].clone());
        assert_eq!(check(&asset, extra).unwrap_err(), mismatch);
    }
    let mut unrelated = json!(rows);
    unrelated[0]["files"]
        .as_array_mut()
        .unwrap()
        .push(file("bin/other"));
    assert_eq!(check(&asset, unrelated).unwrap_err(), mismatch);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn selected_source_errors_precede_decode_even_when_the_associations_agree() {
    use chrono_host_release::receipt::{Verified, verify_consumption};
    let loaded = release_inputs();
    let check = |identity: Value, observations: Value| {
        let assets = json!({"tool":{"identity":identity, "selection":{}}});
        let receipt = json!({"unit":{"id":"verify"}, "assets":assets, "selected":{"build":{}},
            "consumer_staging":{"observations":observations}});
        verify_consumption(
            &loaded,
            &Verified {
                directory: Default::default(),
                sha256: String::new(),
                receipt,
            },
            &assets,
        )
        .unwrap_err()
    };
    let malformed = json!([{"files":null},{"files":[{"path":""}]}]);
    for identity in [
        json!({"path":"out/other","error":null}),
        json!({"error":null}),
        json!({"path":"out/tool"}),
        json!({"path":"out/tool","error":"read failed"}),
    ] {
        assert_eq!(
            check(identity, malformed.clone()),
            "E_RELEASE_RECEIPT: selected build source differs from staging"
        );
    }
    assert_eq!(
        check(json!({"path":"out/tool","error":null}), malformed),
        "E_RELEASE_RECEIPT: missing staging file vector"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn collector_checks_every_input_in_all_three_observations() {
    use chrono_host_release::{
        receipt::{Verified, verify_consumption},
        staging::Staging,
        transport,
    };
    use std::os::unix::fs::PermissionsExt;
    let loaded = release_inputs();
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir(root.join("out")).unwrap();
    fs::write(root.join("out/tool"), b"tool").unwrap();
    fs::set_permissions(root.join("out/tool"), fs::Permissions::from_mode(0o755)).unwrap();
    let selection = json!({"job":"builder","artifact_id":"7"});
    let source = transport::observe(root, "out/tool")
        .unwrap()
        .receipt("out/tool");
    let assets = json!({"tool":{"identity":source,"selection":selection}});
    assert!(Staging::selected(&loaded, &json!({"unknown":{}})).is_err());
    let mut staging = Staging::selected(&loaded, &assets).unwrap();
    staging.copy(root).unwrap();
    assert!(staging.observe(root, "staged", None));
    assert!(staging.observe(root, "before-verification", Some("check")));
    assert!(staging.observe(root, "after-verification", Some("check")));
    let receipt = json!({"unit":{"id":"verify"},"assets":assets,"selected":{"build":selection},
        "consumer_staging":staging.receipt()});
    // The collector can have a second build that this verifier never requested.
    let mut collected = assets.clone();
    collected["other"] = json!({"identity":source,"selection":{"job":"other"}});
    let check = |receipt| {
        verify_consumption(
            &loaded,
            &Verified {
                directory: Default::default(),
                sha256: String::new(),
                receipt,
            },
            &collected,
        )
    };
    check(receipt.clone()).unwrap();
    for (field, key) in [("assets", "tool"), ("selected", "build")] {
        for fault in ["missing", "wrong-key", "extra", "not-object"] {
            let mut changed = receipt.clone();
            let value = changed[field][key].clone();
            match fault {
                "missing" => changed[field] = json!({}),
                "wrong-key" => changed[field] = json!({"other":value}),
                "extra" => changed[field]["other"] = value,
                _ => changed[field] = json!([value]),
            }
            assert_eq!(
                check(changed).unwrap_err(),
                "E_RELEASE_RECEIPT: selected binary or producer lineage changed after verification",
                "{field}: {fault}"
            );
        }
    }
    let mut mutated = Staging::selected(&loaded, &assets).unwrap();
    assert!(mutated.observe(root, "staged", None));
    assert!(mutated.observe(root, "before-verification", Some("check")));
    fs::set_permissions(root.join("bin/tool"), fs::Permissions::from_mode(0o700)).unwrap();
    assert!(!mutated.observe(root, "after-verification", Some("check")));
    let mut bad_mode = receipt.clone();
    bad_mode["consumer_staging"] = mutated.receipt();
    assert!(check(bad_mode).is_err());
    let mut changed = receipt.clone();
    changed["selected"]["build"]["artifact_id"] = json!("8");
    assert!(check(changed).unwrap_err().contains("lineage changed"));
    for index in 0..3 {
        for fault in [
            "phase",
            "operation",
            "matches",
            "duplicate",
            "digest",
            "mode",
            "size",
            "error",
        ] {
            let mut changed = receipt.clone();
            let row = &mut changed["consumer_staging"]["observations"][index];
            match fault {
                "phase" => {
                    row["phase"] = json!(if index == 1 {
                        "after-verification"
                    } else {
                        "before-verification"
                    })
                }
                "operation" => row["operation"] = json!("other"),
                "matches" => row["matches"] = json!(false),
                "duplicate" => row["files"][0] = row["files"][1].clone(),
                "digest" => row["files"][0]["sha256"] = json!("b".repeat(64)),
                "mode" => row["files"][1]["mode"] = json!(420),
                "size" => row["files"][0]["size"] = json!(5),
                _ => {
                    row["files"][1].as_object_mut().unwrap().remove("error");
                }
            }
            assert!(check(changed).is_err(), "{index} {fault}");
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn compatible_update_binds_commit_and_exact_output() {
    use chrono_host_release::{
        publication::{Commands, Reply},
        verified_recipe::compatible_update::{
            command_result,
            host::{NOTICE, admit, classify},
        },
    };
    struct Api(Result<Reply, String>);
    impl Commands for Api {
        fn body(&mut self, _: &Value) -> Result<String, String> {
            panic!("no write request")
        }
        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            assert_eq!(program, "gh");
            assert_eq!(args, ["api", "repos/o/r/commits/abcdef"]);
            std::mem::replace(&mut self.0, Err("duplicate request".into()))
        }
    }
    let pull = json!({"head":{"sha":"abcdef","ref":"dependabot/cargo/api/dev/foo-1.10.0"},
        "commits":1, "base":{"ref":"dev"}, "changed_files":1});
    let update = json!({"packageEcosystem":"cargo","dependencyGroup":"","maintainerChanges":false,
        "dependencyType":"direct:production","prevVersion":"1.9.9","newVersion":"1.10.0",
        "updateType":"version-update:semver-minor","targetBranch":"dev",
        "dependencyName":"foo","directory":"/api/dev"});
    let commit = json!({"sha":"abcdef","author":{"login":"dependabot[bot]"},
        "commit":{"verification":{"verified":true},
        "message":"Bumps [foo](https://example.org) from 1.9.9 to 1.10.0.\n- dependency-name: foo"},
        "files":[{"status":"modified","filename":"api/Cargo.lock"}]});
    let updates = json!([update]);
    let api = || {
        Api(Ok(Reply {
            exit: 0,
            stdout: serde_json::to_vec(&commit).unwrap(),
        }))
    };
    let tmp = tempfile::tempdir().unwrap();
    let out = tmp.path().join("output");
    fs::write(&out, b"previous\n").unwrap();
    let check = |data: &Value, mut cmd: Api| {
        let mut stdout = Vec::new();
        classify(
            "o/r",
            &pull,
            data,
            &mut cmd,
            || Ok(out.clone()),
            &mut stdout,
        )
        .map(|()| stdout)
    };
    assert_eq!(check(&updates, api()).unwrap(), b"");
    assert_eq!(
        check(&json!([]), api()).unwrap(),
        format!("{NOTICE}\n").as_bytes()
    );
    assert_eq!(command_result(Ok(())), (0, None));
    let failed = check(
        &updates,
        Api(Ok(Reply {
            exit: 22,
            stdout: vec![],
        })),
    );
    assert_eq!(
        command_result(failed.map(drop)),
        (1, Some("gh api exited with status 22".into()))
    );
    assert_eq!(
        command_result(check(&updates, Api(Err("timeout".into()))).map(drop)),
        (1, Some("timeout".into()))
    );
    assert_eq!(fs::read(out).unwrap(), b"previous\neligible=true\n");
    // The eligibility flag controls a separate write job. A later bad file
    // must leave existing output untouched, even with a valid first entry.
    let pair = |second: Value, count: usize, eligible: bool| {
        let mut event = pull.clone();
        event["changed_files"] = json!(count);
        let mut two = commit.clone();
        two["files"].as_array_mut().unwrap().push(second);
        let mut api = Api(Ok(Reply {
            exit: 0,
            stdout: serde_json::to_vec(&two).unwrap(),
        }));
        let mut notice = Vec::new();
        let mut requested = false;
        let target = tmp.path().join("pair");
        fs::write(&target, b"retained=1\n").unwrap();
        classify(
            "o/r",
            &event,
            &updates,
            &mut api,
            || {
                requested = true;
                Ok(target.clone())
            },
            &mut notice,
        )
        .unwrap();
        assert!(matches!(api.0, Err(ref s) if s == "duplicate request"));
        assert_eq!(requested, eligible, "{two}");
        if eligible {
            assert_eq!(fs::read(target).unwrap(), b"retained=1\neligible=true\n");
            assert!(notice.is_empty());
        } else {
            assert_eq!(fs::read(target).unwrap(), b"retained=1\n");
            assert_eq!(notice, format!("{NOTICE}\n").as_bytes());
        }
    };
    let manifest = json!({"filename":"api/Cargo.toml","status":"modified"});
    pair(manifest.clone(), 2, true);
    pair(
        json!({"filename":"other/Cargo.toml","status":"modified"}),
        2,
        false,
    );
    pair(
        json!({"filename":"api/Cargo.toml","status":"added"}),
        2,
        false,
    );
    pair(
        json!({"filename":"api/lib.rs","status":"modified"}),
        2,
        false,
    );
    pair(
        json!({"filename":"api/package.json","status":"modified"}),
        2,
        false,
    );
    pair(json!({"status":"modified"}), 2, false);
    pair(manifest.clone(), 1, false);
    pair(manifest, 3, false);
    let mut root_pull = pull.clone();
    root_pull["head"]["ref"] = json!("dependabot/cargo/foo-1.10.0");
    let mut root_update = updates.clone();
    root_update[0]["directory"] = json!("/");
    let mut root = commit.clone();
    root["files"][0]["filename"] = json!("Cargo.lock");
    assert!(admit(&root_pull, &root, &root_update));
    root["files"][0]["filename"] = json!("/Cargo.lock");
    assert!(!admit(&root_pull, &root, &root_update));

    let mut literal_subject = commit.clone();
    let mut literal_update = updates.clone();
    literal_update[0]["dependencyName"] = json!("[foo](broken");
    literal_subject["commit"]["message"] =
        json!("Bumps [foo](broken from 1.9.9 to 1.10.0.\n- dependency-name: [foo](broken");
    assert!(admit(&pull, &literal_subject, &literal_update));
    literal_subject["commit"]["message"] =
        json!("Bumps [foo](broken from 1.9.9\u{a0} to 1.10.0.\n- dependency-name: [foo](broken");
    assert!(!admit(&pull, &literal_subject, &literal_update));
    literal_subject["commit"]["message"] = json!(
        "Bumps [foo from partial to word](url) from 1.9.9 to 1.10.0.\n- dependency-name: different"
    );
    literal_update[0]["dependencyName"] = json!("foo from partial to word");
    assert!(admit(&pull, &literal_subject, &literal_update));

    let cli_root = tmp.path();
    mock(cli_root, "gh");
    let event = cli_root.join("event");
    fs::write(&event, b"{}").unwrap();
    fs::write(cli_root.join("calls"), b"0").unwrap();
    let invoke =
        |vars: &[(&str, &str)]| run_cli(cli_root, "classify-compatible-update", &[], b"", vars);
    let before_updates = invoke(&[("GITHUB_EVENT_PATH", "event")]);
    assert_eq!(before_updates.status.code(), Some(1));
    assert_eq!(before_updates.stderr, b"missing pull_request\n");
    assert!(before_updates.stdout.is_empty());
    assert_eq!(fs::read(cli_root.join("calls")).unwrap(), b"0");
    fs::write(event, json!({"pull_request":pull}).to_string()).unwrap();
    let raw_updates = updates.to_string();
    let mut vars = [
        ("GITHUB_EVENT_PATH", "event"),
        ("UPDATES", raw_updates.as_str()),
        ("GITHUB_REPOSITORY", "o/r"),
        ("GITHUB_OUTPUT", "output"),
    ];
    let responses = [json!({
        "program":"gh","args":["api","repos/o/r/commits/abcdef"],"stdout":commit.to_string()
    })];
    fs::write(
        cli_root.join("mock.json"),
        serde_json::to_vec(&responses).unwrap(),
    )
    .unwrap();
    let allowed = invoke(&vars);
    assert_eq!(allowed.status.code(), Some(0), "{allowed:?}");
    assert!(allowed.stdout.is_empty() && allowed.stderr.is_empty());
    assert_eq!(fs::read(cli_root.join("calls")).unwrap(), b"1");
    assert_eq!(
        fs::read(cli_root.join("output")).unwrap(),
        b"previous\neligible=true\neligible=true\n"
    );
    vars[1].1 = "[]";
    fs::write(cli_root.join("calls"), b"0").unwrap();
    let denied = invoke(&vars[..3]);
    assert_eq!(denied.status.code(), Some(0), "{denied:?}");
    assert_eq!(denied.stdout, format!("{NOTICE}\n").as_bytes());
    assert!(denied.stderr.is_empty());
    assert_eq!(fs::read(cli_root.join("calls")).unwrap(), b"1");
    for count in [Value::Null, json!("1"), json!(1.5), json!(-1)] {
        let mut wrong_count = pull.clone();
        wrong_count["changed_files"] = count;
        assert!(!admit(&wrong_count, &commit, &updates));
    }

    for key in [
        "dependencyGroup",
        "maintainerChanges",
        "dependencyName",
        "directory",
        "targetBranch",
    ] {
        let mut absent = updates.clone();
        absent[0].as_object_mut().unwrap().remove(key).unwrap();
        assert!(!admit(&pull, &commit, &absent), "{key}");
    }
    let mut unverified = commit.clone();
    unverified["commit"]["verification"]["verified"] = Value::Null;
    assert!(!admit(&pull, &unverified, &updates));
    let mut extra = commit.clone();
    extra["commit"]["message"] =
        json!("Bumps foo from 1.9.9 to 1.10.0.\n- dependency-name: foo\n- dependency-name: other");
    assert!(!admit(&pull, &extra, &updates));
    let mut several = pull.clone();
    several["commits"] = json!(2);
    assert!(!admit(&several, &commit, &updates));
    assert!(!admit(&pull, &commit, &json!([updates[0], updates[0]])));
    let mut literal = commit.clone();
    literal["files"][0]["filename"] = json!("api/dev/Cargo.lock");
    assert!(admit(&pull, &literal, &updates));
    let mut npm = updates.clone();
    npm[0]["packageEcosystem"] = json!("npm_and_yarn");
    npm[0]["newVersion"] = json!("1.9.10");
    npm[0]["updateType"] = json!("version-update:semver-patch");
    let mut branch = pull.clone();
    branch["head"]["ref"] = json!("dependabot/npm_and_yarn/api/dev/foo-1.9.10");
    let mut patch = commit.clone();
    patch["files"][0]["filename"] = json!("api/package-lock.json");
    patch["commit"]["message"] = json!("Bumps foo from 1.9.9 to 1.9.10.\n- dependency-name: foo");
    assert!(admit(&branch, &patch, &npm));
    assert!(!admit(&pull, &patch, &npm));
    for (key, value) in [
        ("sha", json!("stale")),
        ("author", Value::Null),
        (
            "files",
            json!([{"status":"modified","filename":"api/other/Cargo.lock"}]),
        ),
        (
            "files",
            json!([{"status":"added","filename":"api/Cargo.toml"}]),
        ),
    ] {
        let mut bad = commit.clone();
        bad[key] = value;
        assert!(!admit(&pull, &bad, &updates));
    }
    for msg in [
        "Bumps bar from 1.9.9 to 1.10.0.",
        "Bumps foo from 1.9.9 to 1.10.0.\nBumps x from 1 to 2.",
        "Bumps foo from 1.9.9 to 1.10.0.\ndependency-group: test",
    ] {
        let mut bad = commit.clone();
        bad["commit"]["message"] = json!(format!("{msg}\n- dependency-name: foo"));
        assert!(!admit(&pull, &bad, &updates));
    }
    for (old, new, expected) in [
        ("0.9.9", "0.10.0", false),
        ("1.9.9", "1.09.10", false),
        ("1.0.0", "2.0.0", false),
        ("1.0.0", "1.0.1", false),
        ("1.9.0", "1.8.0", false),
        ("1.0.0", "1.2.0-beta", false),
        ("1.9.0", "1.100000000000000000000.0", true),
    ] {
        let mut evidence = commit.clone();
        evidence["commit"]["message"] = json!(format!(
            "Bumps foo from {old} to {new}.\n- dependency-name: foo"
        ));
        let mut data = updates.clone();
        data[0]["prevVersion"] = json!(old);
        data[0]["newVersion"] = json!(new);
        assert_eq!(admit(&pull, &evidence, &data), expected);
    }
}

#[cfg(not(verus_keep_ghost))]
use chrono_host_release::{bootstrap, committed::Committed, execution::Environment};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{ffi::OsString, fs, os::unix::ffi::OsStringExt, path::Path};

#[cfg(not(verus_keep_ghost))]
fn mock(root: &Path, name: &str) -> Environment {
    fs::copy(
        env!("CARGO_BIN_EXE_chrono-release-query-mock"),
        root.join(name),
    )
    .unwrap();
    fs::copy(
        env!("CARGO_BIN_EXE_chrono-release-query-mock"),
        root.join("chrono-harness"),
    )
    .unwrap();
    [
        ("PATH".into(), root.as_os_str().to_owned()),
        ("GH_TOKEN".into(), "unused".into()),
        ("GIT_INDEX_FILE".into(), "outside".into()),
        ("UNRELATED".into(), OsString::from_vec(vec![255])),
    ]
    .into_iter()
    .collect()
}

#[cfg(not(verus_keep_ghost))]
fn replies(root: &Path, commands: &[(&[&str], Value)]) {
    let map: serde_json::Map<String, Value> = commands
        .iter()
        .map(|(args, reply)| (serde_json::to_string(args).unwrap(), reply.clone()))
        .collect();
    fs::write(root.join("mock.json"), serde_json::to_vec(&map).unwrap()).unwrap();
}

#[test]
fn report_query_preserves_stdin_diagnostics_and_isolates_unrelated_environment() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let env = mock(root, "chrono-host-bootstrap");
    let request = json!({"operation":"streams","report":"raw\nbytes"});
    for (exit, stdout, stderr, expected) in [
        (0, "[]", "", None),
        (0, "invalid", "", Some("expected value")),
        (2, "", "original changed\n", Some("original changed")),
    ] {
        replies(
            root,
            &[(
                &["original-report-v1"],
                json!({"stdin":request, "stdout":stdout,"stderr":stderr,"exit":exit}),
            )],
        );
        let result: Result<Vec<Value>, _> = bootstrap::query(root, &env, &request, 20);
        if let Some(expected) = expected {
            assert!(result.unwrap_err().contains(expected));
        } else {
            assert!(result.unwrap().is_empty());
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn interleaved_frames_forward_only_new_bytes_and_bind_both_originals() {
    use std::process::Command;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let env = mock(&root, "chrono-host-bootstrap");
    let request = json!({"operation":"streams"});
    let script = |fault, exit| {
        replies(
            &root,
            &[(
                &["original-report-v1"],
                json!({"stdin":request, "stdout":"[12]", "stderr":"abcd",
                "exit":exit, "split":true, "fault":fault}),
            )],
        );
    };
    let capture = |fault, fail_flush| {
        script(fault, 23);
        let mut child = Command::new(env!("CARGO_BIN_EXE_chrono-release-query-mock"));
        child
            .arg("capture-frames")
            .current_dir(&root)
            .env_clear()
            .env("PATH", &root);
        if fail_flush {
            child.env("FAIL_FLUSH", "1");
        }
        let result = child.output().unwrap();
        assert!(
            result.status.success() && result.stderr.is_empty(),
            "{result:?}"
        );
        serde_json::from_slice::<(Vec<Value>, Value)>(&result.stdout).unwrap()
    };
    let trace = [
        json!(["O", b"[1"]),
        json!(["E", b"ab"]),
        json!(["O", b"2]"]),
        json!(["E", b"cd"]),
        json!(["O", []]),
    ];
    let (live, original) = capture("", false);
    assert_eq!(live, trace);
    assert_eq!(original, json!([b"[12]", b"abcd", 23]));
    for (fault, expected) in [
        ("out-limit", "observed output exceeds command limit"),
        ("err-limit", "observed output exceeds command limit"),
        ("terminal-limit", "oversize observed terminal record"),
        ("unknown", "unknown observed command frame"),
        ("missing", "truncated observed command"),
        ("partial", "fill whole buffer"),
        ("decode", "EOF"),
        ("trailing", "trailing bytes after observed terminal record"),
        ("digest", "observed terminal stream identity differs"),
        ("err-digest", "observed terminal stream identity differs"),
        ("out-size", "observed terminal stream identity differs"),
        ("err-size", "observed terminal stream identity differs"),
    ] {
        let (live, failure) = capture(fault, false);
        assert_eq!(live, trace, "{fault}");
        assert!(
            failure.as_str().is_some_and(|s| s.contains(expected)),
            "{fault}: {failure}"
        );
    }
    for fault in ["short-out", "short-err"] {
        let (live, failure) = capture(fault, false);
        assert_eq!(live, trace[..2]);
        assert!(failure.as_str().unwrap().contains("fill whole buffer"));
    }
    let (live, failure) = capture("unknown", true);
    assert_eq!(live, trace[..2]);
    assert_eq!(failure, "stderr flush failed");

    script("", 0);
    let decoded: Vec<u8> = bootstrap::query(&root, &env, &request, 20).unwrap();
    assert_eq!(decoded, [12]);
    script("", 23);
    let failure = bootstrap::query::<Vec<u8>>(&root, &env, &request, 20).unwrap_err();
    assert_eq!(failure, "bootstrap original report exited 23: abcd");
}

#[test]
fn bootstrap_query_checks_large_originals_before_decode_and_preserves_failures() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let env = mock(root, "chrono-host-bootstrap");
    let query = |value: &Value, reply| {
        replies(root, &[(&["original-report-v1"], reply)]);
        bootstrap::query::<String>(root, &env, value, 20)
    };
    let op = json!({"operation":"streams"});
    for exit in [0, 2] {
        let error = query(
            &op,
            json!({"stdin":op,"exit":exit,"stderr":"report lost","stdout":"chrono-bulk-v1 unbound\n"}),
        )
        .unwrap_err();
        if exit == 0 {
            assert!(error.contains("receipt mismatch"), "{error}");
        } else {
            assert_eq!(error, "bootstrap original report exited 2: report lost");
        }
    }
    let start = std::time::Instant::now();
    let request = json!({"operation":"streams","report":"x".repeat(1 << 26)});
    let result = query(
        &request,
        json!({"bulk":true,"exit":0,"stderr":"","stdout":""}),
    )
    .unwrap();
    eprintln!("original-report-v1 two files in {:?}", start.elapsed());
    assert_eq!(result.len(), 1 << 26);
    assert!(result.bytes().all(|b| b == b'y'));
}

#[test]
fn bootstrap_report_rejects_changed_or_incomplete_process_evidence() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let env = mock(root, "chrono-host-bootstrap");
    let request = json!({"operation":"streams","report":"bound"});
    for (fault, expected) in [
        ("stdout-incomplete", "incomplete bootstrap original report"),
        ("stderr-incomplete", "incomplete bootstrap original report"),
        ("observation-error", "bootstrap observation failed"),
        ("digest", "stream identity differs"),
        ("child", "process identity differs"),
        ("launcher", "process identity differs"),
        ("truncated", "fill whole buffer"),
        ("trailing", "trailing bytes"),
    ] {
        replies(
            root,
            &[(
                &["original-report-v1"],
                json!({"stdin":request,"stdout":"[]","stderr":"","exit":0,"fault":fault}),
            )],
        );
        let result: Result<Vec<Value>, _> = bootstrap::query(root, &env, &request, 20);
        let error = result.unwrap_err();
        assert!(error.contains(expected), "{fault}: {error}");
    }
}

#[test]
fn release_reads_only_a_regular_file_from_the_requested_git_tree() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let mut env = mock(root, "git");
    env.insert("HOME".into(), "source-home".into());
    env.insert("XDG_CONFIG_HOME".into(), "source-config".into());
    env.insert("GIT_DIR".into(), "foreign-git-dir".into());
    let reply = |stdout: &str, exit: u8| {
        json!({"stdout":stdout,"exit":exit,"stderr":if exit == 0 { "" } else { "original Git failure" },
            "cwd":root,
            "environment":{"PATH":root,"HOME":"source-home","XDG_CONFIG_HOME":"source-config","GIT_DIR":null}})
    };
    let commit = "1".repeat(40);
    let tree = "2".repeat(40);
    let path = "inputs/[literal] with spaces";
    let revision = format!("{commit}^{{tree}}");
    let object = format!("{tree}:{path}");
    let flags = [
        "--no-optional-locks",
        "--no-replace-objects",
        "--literal-pathspecs",
    ];
    let rev = [flags.as_slice(), &["rev-parse", "--verify", &revision]].concat();
    let list = [
        flags.as_slice(),
        &["ls-tree", "--format=%(objectmode)", &tree, "--", path],
    ]
    .concat();
    let blob = [flags.as_slice(), &["cat-file", "blob", &object]].concat();
    replies(root, &[(&rev, reply(&format!("{tree}\n"), 9))]);
    assert_eq!(
        Committed::new(root, &env, &commit, &tree).err().unwrap(),
        "release source Git failed (exit status: 9): original Git failure"
    );
    for output in [format!("{commit}\n"), tree.clone(), format!("{tree}\n\n")] {
        replies(root, &[(&rev, json!({"stdout":output}))]);
        assert_eq!(
            Committed::new(root, &env, &commit, &tree).err().unwrap(),
            "immutable producer tree differs"
        );
    }
    for mode in [
        "", "120000\n", "160000\n", "040000\n", "100644\n", "100755\n",
    ] {
        let mut commands = vec![
            (rev.as_slice(), reply(&format!("{tree}\n"), 0)),
            (list.as_slice(), reply(mode, 0)),
        ];
        let regular = matches!(mode, "100644\n" | "100755\n");
        if regular {
            commands.push((blob.as_slice(), reply("fixed bytes\n", 0)));
        }
        replies(root, &commands);
        let reader = Committed::new(root, &env, &commit, &tree).unwrap();
        let read = reader.read(path);
        if regular {
            assert_eq!(read.unwrap(), b"fixed bytes\n");
        } else {
            assert!(read.unwrap_err().contains("not a regular file"));
        }
    }
}

#[test]
fn roadmap_queries_use_github_objects_and_return_the_owned_issue_number() {
    use chrono_host_release::verified_recipe::roadmap::run;
    let query = |request: Value| -> Value {
        let mut output = Vec::new();
        assert_eq!(
            run(
                serde_json::to_vec(&request).unwrap().as_slice(),
                &mut output
            )
            .unwrap(),
            0
        );
        serde_json::from_slice(&output).unwrap()
    };
    let releases = json!([
        {"draft":true, "tag_name":"v1.0.0-r", "prerelease":true, "published_at":"2026-03-01"},
        {"draft":false, "tag_name":"v1.0.0-a", "prerelease":true, "published_at":"2026-01-01"},
        {"draft":false, "tag_name":"v1.0.0-b", "prerelease":true, "published_at":"2026-01-01"},
        {"draft":false, "tag_name":"v1.0.01-a", "prerelease":true, "published_at":"2026-02-01"},
        {"draft":false, "tag_name":"v1.0.0", "prerelease":false, "published_at":"2026-01-05"},
        {"draft":false, "tag_name":"v1.0.0", "prerelease":false, "published_at":"2026-01-04"}
    ]);
    for (event, tag) in [
        (json!(null), "v1.0.01-a"),
        (json!(""), "v1.0.01-a"),
        (json!("v2.0.0"), "v2.0.0"),
    ] {
        assert_eq!(
            query(
                json!({"operation":"release-selection","event_tag":event,"milestones":["v1.0.0","v2.0.0"],"releases":releases})
            ),
            {
                let mut titles = json!({"v1.0.0":{"final":5,"preview":1},"v2.0.0":{"final":null,"preview":null}});
                if tag == "v1.0.01-a" {
                    titles["v1.0.01"] = json!({"final":null,"preview":3});
                }
                json!({"tag":tag,"milestones":titles,"destination":"Backlog"})
            }
        );
    }
    assert_eq!(
        query(json!({"operation":"release-selection","milestones":[],"releases":[]})),
        json!({"tag":null,"milestones":{},"destination":"Backlog"})
    );
    let releases = json!([
        {"tag_name":"v2.0.0","draft":true,"published_at":"2026-01-04"},
        {"tag_name":"v2.0.0-preview","draft":false,"prerelease":true,"published_at":"2026-01-03"},
        {"tag_name":"v2.0.01","draft":false,"published_at":"2026-01-02"},
        {"tag_name":"v3.0.0","draft":false,"published_at":"2026-01-01"}
    ]);
    for (target, expected) in [("v2.0.0", "v2.0.0"), ("v3.0.0", "Backlog")] {
        let selection = query(json!({
            "operation":"release-selection","target":target,"milestones":[],"releases":releases
        }));
        assert_eq!(selection["destination"], expected);
    }
    let marker = "<!-- chrono-harness release-run 123 -->";
    let bot = json!({"login":"github-actions[bot]"});
    let history = json!([
        {"number":1,"state":"open","user":{"login":"reporter"},"body":marker},
        {"number":2,"state":"open","user":bot,"body":marker,"pull_request":{}},
        {"number":3,"state":"open","user":bot,"body":"<!-- chrono-harness release-run 1230 -->"},
        {"number":4,"state":"open","user":bot,"body":format!("{marker}\n\noriginal run")}
    ]);
    assert_eq!(
        query(
            json!({"operation":"release-issue","status":"completed","conclusion":"success","run_id":123,"issues":history})
        ),
        json!({"action":"close","issue":4})
    );
    assert_eq!(
        query(json!({"operation":"release-run","status":"in_progress","conclusion":null})),
        json!(false)
    );
    assert_eq!(
        query(
            json!({"operation":"published","releases":[{"draft":false,"published_at":null},{"draft":true,"published_at":"time"},{"draft":false,"published_at":"time"}]})
        ),
        json!([2])
    );
    assert_eq!(
        query(
            json!({"operation":"unassigned","issues":[{"number":5,"state":"open","milestone":null,"author_association":"MEMBER"},{"number":6,"state":"open","milestone":{"number":1}}]})
        ),
        json!([5])
    );
    let mut output = Vec::new();
    assert!(
        run(
            br#"{"operation":"milestone","final_release":true,"open_issues":-1}"#.as_slice(),
            &mut output
        )
        .is_err()
    );
    assert!(output.is_empty());
}

#[test]
fn roadmap_reconciliation_returns_only_observable_changes() {
    use chrono_host_release::verified_recipe::roadmap::run;
    let query = |request: Value| -> Result<Value, String> {
        let mut output = Vec::new();
        run(
            serde_json::to_vec(&request).unwrap().as_slice(),
            &mut output,
        )?;
        Ok(serde_json::from_slice(&output).unwrap())
    };
    let mode = |plan: Value| query(json!({"operation":"rolling-plan","plan":plan}));
    assert_eq!(mode(json!(null)).unwrap(), false);
    assert_eq!(
        mode(json!({"version":"0.1.2","version_policy":"something_else"})).unwrap(),
        false
    );
    assert_eq!(
        mode(json!({"version":"0.1.2","kind":"copier","version_policy":"next_patch"})).unwrap(),
        true
    );
    assert!(
        mode(json!({"version":"0.1.2","kind":"binary","version_policy":"next_patch"}))
            .unwrap_err()
            .contains("Copier")
    );
    for version in [
        json!(3),
        json!("01.2.3"),
        json!("1.2"),
        json!("1.2.3-alpha.1"),
    ] {
        assert!(
            mode(json!({"version":version}))
                .unwrap_err()
                .contains("Expected version")
        );
    }
    let selection = query(json!({"operation":"release-selection","reconcile":true,
        "event_tag":"v2.0.0-rc.1","target":"v1.2.0","milestones":["Backlog","v01.0.0"],
        "releases":[{"tag_name":"v2.0.0-rc.1","prerelease":true,"draft":false,"published_at":"1"},
                    {"tag_name":"v01.0.0","draft":false,"published_at":"2"}]}))
    .unwrap();
    assert_eq!(
        selection,
        json!({"ensure":["v1.2.0","v2.0.0"],"refresh":{"v2.0.0":{"final":null,"preview":0}},"destination":"v1.2.0"})
    );
    for (event, titles) in [("wrong", json!(["v1.2.0"])), ("v1.2.0", json!(["v1.2.0"]))] {
        let selection=query(json!({"operation":"release-selection","reconcile":true,"target":"v1.2.0","event_tag":event,"milestones":[],"releases":[]})).unwrap();
        assert_eq!(selection["ensure"], titles);
    }
    let original = "<!-- chrono-harness release -->\npreview\n<!-- /chrono-harness release -->";
    let update = |body, state| {
        query(json!({"operation":"milestone-update","milestone":3,
        "original":body,"lines":["preview"],"state":state,"final_release":true,"open_issues":0}))
    };
    assert_eq!(update(original, "closed").unwrap(), Value::Null);
    assert_eq!(
        update(original, "open").unwrap(),
        json!({"description":original,"state":"closed"})
    );
    assert_eq!(
        update("", "closed").unwrap(),
        json!({"description":original,"state":"closed"})
    );
    assert!(update("<!-- chrono-harness release -->", "open").is_err());
    for (body, expected) in [
        ("first", "first\n\n恢复"),
        ("first\n\n恢复", "first\n\n恢复"),
    ] {
        assert_eq!(
            query(json!({"operation":"recovery-body","original":body,"recovery":"恢复"})).unwrap(),
            expected
        );
    }
}

#[test]
fn roadmap_release_block_preserves_text_outside_the_first_pair() {
    use chrono_host_release::verified_recipe::roadmap::run;
    let begin = "<!-- chrono-harness release -->";
    let end = "<!-- /chrono-harness release -->";
    let block = format!("{begin}\n测试版 🍃\n正式版\n{end}");
    let request = |original: &str, lines: &[&str], output: &mut Vec<u8>| {
        let body =
            json!({"operation":"release-block","milestone":7,"original":original,"lines":lines});
        run(serde_json::to_vec(&body).unwrap().as_slice(), output)
    };
    for (original, lines, expected) in [
        (String::new(), vec![], format!("{begin}\n{end}")),
        (
            "前言\r\n".into(),
            vec!["测试版 🍃", "正式版"],
            format!("前言\r\n\n\n{block}"),
        ),
        (
            format!("🍃{begin}{begin}old{end}尾{begin}原样{end}"),
            vec!["测试版 🍃", "正式版"],
            format!("🍃{block}尾{begin}原样{end}"),
        ),
        (block.clone(), vec!["测试版 🍃", "正式版"], block.clone()),
    ] {
        let mut output = Vec::new();
        assert_eq!(request(&original, &lines, &mut output).unwrap(), 0);
        assert_eq!(serde_json::from_slice::<String>(&output).unwrap(), expected);
    }
    for original in [
        begin.to_string(),
        end.to_string(),
        format!("{end}{begin}{end}"),
    ] {
        let mut output = Vec::new();
        assert_eq!(
            request(&original, &[], &mut output).unwrap_err(),
            "Incomplete release block in milestone 7"
        );
        assert!(output.is_empty());
    }
}

#[test]
fn installation_is_bound_to_this_launchers_entire_stdout_and_the_installed_bytes() {
    use chrono_host_release::{
        delivery::verify_installation_stdout,
        identity::{Channel, Identity},
    };
    use std::{collections::BTreeSet, os::unix::fs::PermissionsExt};
    let dir = tempfile::tempdir().unwrap();
    let host = dir.path();
    let rel = ".chrono-harness/bin/tool";
    let file = host.join(rel);
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    fs::write(&file, b"tool").unwrap();
    fs::set_permissions(&file, fs::Permissions::from_mode(0o755)).unwrap();
    let hash = "7c9bbe5ec9b3fb774e8fa0f54247e93c34ddf8e5d16fe3073420de0ae81a262d";
    let members = BTreeSet::from(["tool".to_string()]);
    let tools = json!({"tool":{"sha256":hash,"size":4}});
    let identity = Identity {
        channel: Channel::Build,
        version: "v1.2.3".into(),
        source_commit: "a".repeat(40),
        source_tree: "b".repeat(40),
        verified_ci: None,
    };
    let adopted = json!({"version":identity.version,"lock":".chrono-harness/distribution.json","bootstrap":".chrono-harness/install.sh"});
    let report = json!({"schema":"chrono-install-result/v1","version":identity.version,"source_commit":identity.source_commit,"source_tree":identity.source_tree,"platform":"macos-aarch64","installed":[{"name":"tool","size":4,"sha256":hash,"path":rel}]});
    let verify = |channel, input: &str| {
        verify_installation_stdout(
            input.as_bytes(),
            host,
            &Identity {
                channel,
                ..identity.clone()
            },
            "macos-aarch64",
            &members,
            tools.as_object().unwrap(),
        )
    };
    let one = report.to_string();
    let both = format!("{adopted}\n{report}\n");
    assert_eq!(verify(Channel::Build, &one).unwrap(), report);
    assert_eq!(verify(Channel::Preview, &both).unwrap(), report);
    assert_eq!(verify(Channel::Stable, &both).unwrap(), report);
    for (channel, input) in [
        (Channel::Build, "!\nextra".to_owned()),
        (Channel::Stable, format!("{adopted}\n!\nextra")),
    ] {
        assert_eq!(
            verify(channel, &input).unwrap_err(),
            "expected value at line 1 column 1"
        );
    }
    fs::create_dir_all(host.join(".chrono-harness/state")).unwrap();
    fs::write(host.join(".chrono-harness/state/distribution.json"), &one).unwrap();
    for (channel, input) in [
        (Channel::Build, "".into()),
        (Channel::Build, both.clone()),
        (Channel::Stable, one.clone()),
        (Channel::Stable, format!("{report}\n{adopted}")),
        (Channel::Preview, both.clone() + "extra"),
        (Channel::Preview, format!("{{}}\n{report}")),
        (Channel::Build, format!("{{\"schema\":null,{}", &one[1..])),
    ] {
        assert!(verify(channel, &input).is_err(), "{input}");
    }
    for (field, other) in [
        ("/schema", json!("unknown")),
        ("/version", json!("v2.0.0")),
        ("/source_commit", json!("c".repeat(40))),
        ("/source_tree", json!("d".repeat(40))),
        ("/platform", json!("other")),
        ("/installed/0/path", json!("elsewhere")),
        ("/installed/0/sha256", json!("f".repeat(64))),
        ("/installed/0/size", json!(0)),
        ("/installed/0/name", json!("different")),
        ("/installed", json!([])),
    ] {
        let mut changed = report.clone();
        *changed.pointer_mut(field).unwrap() = other;
        assert!(
            verify(Channel::Build, &changed.to_string()).is_err(),
            "{field}"
        );
    }
    fs::set_permissions(&file, fs::Permissions::from_mode(0o644)).unwrap();
    assert!(verify(Channel::Preview, &both).is_err());
    fs::set_permissions(&file, fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(&file, b"changed").unwrap();
    assert!(verify(Channel::Build, &one).is_err());
}

#[test]
fn failure_evidence_uses_the_first_stream_marker_and_shares_the_copy_budget() {
    use chrono_host_release::evidence::{BOUND, retain};
    let root = tempfile::tempdir().unwrap();
    let nested = tempfile::Builder::new()
        .prefix("chrono-native-publication-failure-")
        .tempdir()
        .unwrap();
    for (name, data) in [
        ("stdout", &[0, 255][..]),
        ("stderr", &[10][..]),
        ("process.json", b"{}"),
    ] {
        fs::write(nested.path().join(name), data).unwrap();
    }
    let valid = format!(
        "original native publication process evidence: {}\n",
        nested.path().display()
    );
    let invalid = format!(
        "original native publication process evidence: {}\n",
        root.path().display()
    );
    let input = root.path().join("diagnostics");
    fs::create_dir(&input).unwrap();
    let excess = fs::File::create(input.join("a-large")).unwrap();
    excess.set_len(BOUND - 4).unwrap();
    fs::write(input.join("b-small"), [0u8, 254]).unwrap();
    let directories = ["diagnostics/".to_owned(), "absent/".to_owned()];
    let output = tempfile::tempdir().unwrap();
    let stdout = [
        b"\xff prefix ".as_slice(),
        valid.as_bytes(),
        invalid.as_bytes(),
    ]
    .concat();
    let got = retain(
        root.path(),
        output.path(),
        "verification",
        &directories,
        &stdout,
        invalid.as_bytes(),
    );
    assert!(got.failures.is_empty(), "{:?}", got.failures);
    let n = got.nested.unwrap();
    assert_eq!((&n["status"], &n["bytes"]), (&json!("retained"), &json!(5)));
    let r = got.registered.unwrap();
    assert_eq!(r["status"], "partial");
    assert_eq!(r["bound_bytes"], BOUND - 5);
    assert_eq!(r["bytes"], 2);
    assert_eq!(
        r["sources"],
        json!([{"source":"diagnostics/","status":"observed"},{"source":"absent/","status":"absent"}])
    );
    assert_eq!(
        r["files"][0],
        json!({"source":"diagnostics/a-large","status":"omitted","reason":"bounded evidence limit","bytes":BOUND-4})
    );
    for (record, expected, sha256) in [
        (
            &n["files"][0],
            &[0u8, 255][..],
            "06eb7d6a69ee19e5fbdf749018d3d2abfa04bcbd1365db312eb86dc7169389b8",
        ),
        (
            &n["files"][1],
            &[10][..],
            "01ba4719c80b6fe911b091a7c05124b64eeece964e09c058ef8f9805daca546b",
        ),
        (
            &n["files"][2],
            b"{}",
            "44136fa355b3678a1146ad16f7e8649e94fb4fc21fe77e8310c060f61caaff8a",
        ),
        (
            &r["files"][1],
            &[0, 254][..],
            "dcc3494d498009f15481bc423aeabcc2f8f5b0e6109192491eda8458032c8db6",
        ),
    ] {
        let contents = fs::read(output.path().join(record["path"].as_str().unwrap())).unwrap();
        assert_eq!(contents, expected);
        assert_eq!(record["bytes"], expected.len());
        assert_eq!(record["sha256"], sha256);
    }
    for (stdout, stderr, status) in [
        (invalid.as_bytes(), valid.as_bytes(), "unavailable"),
        (&[][..], valid.as_bytes(), "retained"),
        (
            b"original native publication process evidence: \xff\n".as_slice(),
            valid.as_bytes(),
            "unavailable",
        ),
    ] {
        let output = tempfile::tempdir().unwrap();
        let result = retain(root.path(), output.path(), "verify", &[], stdout, stderr);
        let evidence = result.nested.unwrap();
        assert_eq!(evidence["status"], status);
        if status == "unavailable" {
            assert_eq!(result.failures, [evidence["reason"].as_str().unwrap()]);
        }
        assert!(result.registered.is_none());
    }

    // Visiting a nonempty directory must not consume pending siblings.
    let preparation = nested.path().join("state/collection/preparation");
    let registered = root.path().join("registered");
    for dir in [&preparation, &registered] {
        for (name, byte) in [("b/deep/last", 255u8), ("a/other", 10), ("a/deep/first", 0)] {
            let path = dir.join(name);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, [byte]).unwrap();
        }
    }
    let output = tempfile::tempdir().unwrap();
    let r = retain(
        root.path(),
        output.path(),
        "verify",
        &["missing/".into(), "registered/".into()],
        &[],
        valid.as_bytes(),
    );
    assert!(r.failures.is_empty(), "{:?}", r.failures);
    for (group, start, prefix, path) in [
        (
            r.nested.unwrap(),
            3,
            "state/collection/preparation",
            "failure-evidence/verify",
        ),
        (
            r.registered.unwrap(),
            0,
            "registered",
            "failure-evidence/registered/verify",
        ),
    ] {
        assert_eq!(group["status"], "retained");
        let rows = group["files"].as_array().unwrap();
        assert_eq!(rows.len(), start + 3, "{group}");
        assert_eq!(group["bytes"], if start == 3 { 8 } else { 3 });
        for (row, (leaf, byte)) in
            rows[start..]
                .iter()
                .zip([("a/deep/first", 0u8), ("a/other", 10), ("b/deep/last", 255)])
        {
            let name = format!("{prefix}/{leaf}");
            assert_eq!(row["source"], name);
            assert_eq!(row["status"], "retained");
            assert_eq!(row["bytes"], 1);
            assert_eq!(row["path"], format!("{path}/{name}"));
            let bytes = fs::read(output.path().join(row["path"].as_str().unwrap())).unwrap();
            assert_eq!(bytes, [byte]);
            assert_eq!(
                row["sha256"],
                match byte {
                    0 => "6e340b9cffb37a989ca544e6bb780a2c78901d3fb33738768511a30617afa01d",
                    10 => "01ba4719c80b6fe911b091a7c05124b64eeece964e09c058ef8f9805daca546b",
                    255 => "a8100ae6aa1940d0b663bb31cd466142ebbdbd5187131b92d93818987832eb89",
                    _ => unreachable!(),
                }
            );
        }
    }

    // A later bad source or entry changes the group, even after a success.
    fs::write(root.path().join("plain"), b"x").unwrap();
    fs::write(registered.join("z"), b"x").unwrap();
    std::os::unix::fs::symlink("z", registered.join("bad")).unwrap();
    let output = tempfile::tempdir().unwrap();
    let both = retain(
        root.path(),
        output.path(),
        "verify",
        &["registered/".into(), "missing/".into()],
        &[],
        &[],
    );
    let g = both.registered.unwrap();
    assert!(both.nested.is_none());
    assert_eq!(g["status"], "partial");
    assert_eq!(g["files"][3]["source"], "registered/bad");
    assert_eq!(g["files"][3]["status"], "unavailable");
    assert_eq!(g["files"][4]["source"], "registered/z");
    assert_eq!(g["files"][4]["status"], "retained");
    assert_eq!(both.failures, [g["files"][3]["reason"].as_str().unwrap()]);
    let last = retain(
        root.path(),
        output.path(),
        "verify",
        &["missing/".into(), "plain/".into()],
        &[],
        &[],
    );
    let g = last.registered.unwrap();
    assert_eq!(g["status"], "partial");
    assert_eq!(g["sources"][0]["status"], "absent");
    assert_eq!(g["sources"][1]["status"], "unavailable");
    assert_eq!(g["files"], json!([]));
}

#[test]
fn source_failure_precedes_archive_creation_and_a_collision_never_replaces_bytes() {
    use chrono_host_release::transport::pack;
    use std::os::unix::fs::PermissionsExt;

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let source = root.join("tool");
    let archive = root.join("executable.tar");
    fs::write(&source, b"tool").unwrap();
    fs::set_permissions(&source, fs::Permissions::from_mode(0o644)).unwrap();
    let failure = || {
        pack(root, "tool", &archive)
            .err()
            .expect("packing must stop")
    };
    let invalid = "E_RELEASE_TRANSPORT: not a regular executable: tool";
    assert_eq!(failure(), invalid);
    assert!(!archive.exists());
    fs::write(&archive, b"prior").unwrap();
    assert_eq!(failure(), invalid);
    fs::set_permissions(&source, fs::Permissions::from_mode(0o755)).unwrap();
    let occupied = fs::File::create_new(&archive).unwrap_err();
    assert_eq!(failure(), format!("E_RELEASE_TRANSPORT: {occupied}"));
    assert_eq!(fs::read(&archive).unwrap(), b"prior");
}

#[test]
fn archive_identity_precedes_copy_and_only_verified_permissions_reach_the_target() {
    use chrono_host_release::transport::{self, ArchiveIdentity};
    use sha2::{Digest, Sha256};
    use std::os::unix::fs::{PermissionsExt, symlink};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let source = root.join("source");
    let archive = root.join("tool.tar");
    let link = root.join("link");
    let dest = root.join("dest");
    fs::write(&source, b"other").unwrap();
    fs::set_permissions(&source, fs::Permissions::from_mode(0o751)).unwrap();
    let packed = transport::pack(root, "source", &archive).unwrap();
    let expected = &packed.executable;
    assert_eq!(expected.mode, 0o751);
    fs::write(&dest, b"prior").unwrap();
    fs::set_permissions(&dest, fs::Permissions::from_mode(0o600)).unwrap();
    let unchanged = || {
        assert_eq!(fs::read(&dest).unwrap(), b"prior");
        assert_eq!(
            fs::metadata(&dest).unwrap().permissions().mode() & 0o7777,
            0o600
        );
    };
    let reject = |path: &Path, identity: &ArchiveIdentity, reason: &str| {
        let message = format!("E_RELEASE_TRANSPORT: {reason}");
        assert_eq!(
            transport::validate(path, identity, expected).unwrap_err(),
            message
        );
        assert_eq!(
            transport::import(path, identity, expected, root, "dest").unwrap_err(),
            message
        );
        unchanged();
    };
    let short = ArchiveIdentity {
        size: packed.archive.size - 1,
        ..packed.archive.clone()
    };
    reject(&archive, &short, "selected executable archive mismatch");

    // Even a failing archive must not create a directory through a link.
    // Checking only after create_dir_all would return the same error too late.
    let physical = root.join("physical");
    let redirect = root.join("redirect");
    fs::create_dir(&physical).unwrap();
    symlink(&physical, &redirect).unwrap();
    assert_eq!(
        transport::import(&archive, &short, expected, root, "redirect/new/tool").unwrap_err(),
        format!("symlink path is not allowed: {}", redirect.display())
    );
    assert!(!physical.join("new").try_exists().unwrap());
    assert_eq!(
        transport::import(&archive, &short, expected, root, "physical").unwrap_err(),
        format!("publication target is not a file: {}", physical.display())
    );

    // Creating a missing parent precedes archive verification. An existing
    // regular file, even read-only, is replaceable via its writable parent.
    let nested = physical.join("new/tool");
    let import =
        |identity| transport::import(&archive, identity, expected, root, "physical/new/tool");
    let mismatch = "E_RELEASE_TRANSPORT: selected executable archive mismatch";
    assert_eq!(import(&short).unwrap_err(), mismatch);
    assert!(physical.join("new").is_dir());
    assert!(!nested.try_exists().unwrap());
    fs::write(&nested, b"previous").unwrap();
    fs::set_permissions(&nested, fs::Permissions::from_mode(0o444)).unwrap();
    assert_eq!(import(&short).unwrap_err(), mismatch);
    assert_eq!(fs::read(&nested).unwrap(), b"previous");
    assert_eq!(
        fs::metadata(&nested).unwrap().permissions().mode() & 0o7777,
        0o444
    );
    assert_eq!(&import(&packed.archive).unwrap(), expected);
    assert_eq!(fs::read(&nested).unwrap(), b"other");
    assert_eq!(
        fs::metadata(&nested).unwrap().permissions().mode() & 0o7777,
        0o751
    );
    symlink(&archive, &link).unwrap();
    reject(&link, &packed.archive, "archive is not a regular file");
    reject(&link, &short, "archive is not a regular file");
    assert_eq!(
        transport::import(&link, &short, expected, root, "link").unwrap_err(),
        format!("symlink path is not allowed: {}", link.display())
    );

    // Change only the tar name. Rebind its header checksum and the outer digest.
    let mut bytes = fs::read(&archive).unwrap();
    bytes[0] = b'X';
    bytes[148..156].fill(b' ');
    let sum: u32 = bytes[..512].iter().map(|b| u32::from(*b)).sum();
    bytes[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
    let wrong = root.join("other.tar");
    fs::write(&wrong, &bytes).unwrap();
    let rebound = ArchiveIdentity {
        sha256: Sha256::digest(&bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect(),
        size: bytes.len() as u64,
    };
    reject(
        &wrong,
        &packed.archive,
        "selected executable archive mismatch",
    );
    reject(
        &wrong,
        &rebound,
        "invalid executable archive member/path/mode",
    );

    assert_eq!(
        &transport::validate(&archive, &packed.archive, expected).unwrap(),
        expected
    );
    unchanged();
    assert_eq!(
        &transport::import(&archive, &packed.archive, expected, root, "dest").unwrap(),
        expected
    );
    assert_eq!(fs::read(&dest).unwrap(), b"other");
    assert_eq!(
        fs::metadata(&dest).unwrap().permissions().mode() & 0o7777,
        0o751
    );
}

#[test]
fn transport_checks_exactly_one_member_before_installing() {
    use chrono_host_release::transport::{self, ArchiveIdentity};
    use sha2::{Digest, Sha256};
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let source = root.join("source");
    let archive = root.join("tool.tar");
    let dest = root.join("dest");
    fs::write(&source, b"payload").unwrap();
    fs::set_permissions(&source, fs::Permissions::from_mode(0o755)).unwrap();
    let packed = transport::pack(root, "source", &archive).unwrap();
    let original = fs::read(&archive).unwrap();
    let expected = &packed.executable;
    let replace = |bytes: &[u8]| {
        fs::write(&archive, bytes).unwrap();
        ArchiveIdentity {
            sha256: Sha256::digest(bytes)
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect(),
            size: bytes.len() as u64,
        }
    };
    fs::write(&dest, b"prior").unwrap();
    let reject = |identity: &ArchiveIdentity, reason: &str| {
        let error = format!("E_RELEASE_TRANSPORT: {reason}");
        assert_eq!(
            transport::validate(&archive, identity, expected).unwrap_err(),
            error
        );
        assert_eq!(
            transport::import(&archive, identity, expected, root, "dest").unwrap_err(),
            error
        );
        assert_eq!(fs::read(&dest).unwrap(), b"prior");
    };
    let empty = replace(&[0u8; 1024]);
    reject(&packed.archive, "selected executable archive mismatch");
    reject(&empty, "missing executable entry");

    // A single header and one padded data block precede the end marker.
    let mut changed = original.clone();
    changed[512] ^= 1;
    reject(
        &replace(&changed),
        "transported executable identity mismatch",
    );
    let duplicate = [&changed[..1024], original.as_slice()].concat();
    reject(&replace(&duplicate), "multiple executable archive entries");
    let wrong_mode = transport::ExecutableIdentity {
        mode: 0o700,
        ..expected.clone()
    };
    assert_eq!(
        transport::validate(&archive, &replace(&original), &wrong_mode).unwrap_err(),
        "E_RELEASE_TRANSPORT: invalid executable archive member/path/mode"
    );
    assert_eq!(
        &transport::validate(&archive, &packed.archive, expected).unwrap(),
        expected
    );
    assert_eq!(
        &transport::import(&archive, &packed.archive, expected, root, "dest").unwrap(),
        expected
    );
    assert_eq!(fs::read(&dest).unwrap(), b"payload");
}

#[test]
fn path_walk_checks_the_first_symlink_and_preserves_the_metadata_error() {
    use chrono_host_release::evidence::retain;
    use std::os::unix::fs::symlink;
    let root = tempfile::tempdir().unwrap();
    let output = tempfile::tempdir().unwrap();
    let base = root.path();
    fs::create_dir(base.join("outer")).unwrap();
    let link = base.join("outer/link");
    symlink("absent", &link).unwrap();
    fs::write(base.join("outer/file"), b"file").unwrap();
    let retained = retain(
        base,
        output.path(),
        "verification",
        &[
            "outer/link/".into(),
            "outer//./link/more/".into(),
            "outer/missing/new/".into(),
            "outer/file/child/leaf/".into(),
            "outer/link/../forbidden/".into(),
        ],
        &[],
        b"",
    );
    let registered = retained.registered.unwrap();
    let sources = &registered["sources"];
    let reason = format!("symlink path is not allowed: {}", link.display());
    assert_eq!(sources[0]["reason"], reason);
    assert_eq!(sources[1]["reason"], reason);
    assert_eq!(sources[2]["status"], "absent");
    assert!(!base.join("outer/missing").exists());
    let error = fs::symlink_metadata(base.join("outer/file/child")).unwrap_err();
    assert_eq!(sources[3]["reason"], error.to_string());
    assert_eq!(
        sources[4]["reason"],
        "invalid relative path: \"outer/link/../forbidden\""
    );
}

#[test]
fn registered_and_nested_read_errors_keep_the_source_and_original_reason() {
    use chrono_host_release::evidence::retain;
    use std::os::unix::fs::symlink;
    let root = tempfile::tempdir().unwrap();
    let nested = tempfile::Builder::new()
        .prefix("chrono-native-publication-failure-")
        .tempdir()
        .unwrap();
    let output = tempfile::tempdir().unwrap();
    fs::write(root.path().join("file"), b"input").unwrap();
    symlink(root.path().join("file"), root.path().join("link")).unwrap();
    let marker = format!(
        "original native publication process evidence: {}",
        nested.path().display()
    );
    let retained = retain(
        root.path(),
        output.path(),
        "verification",
        &["file/".into(), "link/".into(), "missing/".into()],
        &[],
        marker.as_bytes(),
    );
    let n = retained.nested.unwrap();
    assert_eq!(n["status"], "partial");
    assert_eq!(n["bytes"], 0);
    for (record, name) in
        n["files"]
            .as_array()
            .unwrap()
            .iter()
            .zip(["stdout", "stderr", "process.json"])
    {
        let error = fs::metadata(nested.path().join(name))
            .unwrap_err()
            .to_string();
        assert_eq!(
            record,
            &json!({"source":name,"status":"unavailable","reason":error})
        );
        assert!(retained.failures.contains(&error));
    }
    let r = retained.registered.unwrap();
    assert_eq!(r["status"], "partial");
    assert_eq!(r["bytes"], 0);
    assert_eq!(r["sources"][0]["reason"], "not a regular directory");
    let reason = format!(
        "symlink path is not allowed: {}",
        root.path().join("link").display()
    );
    assert_eq!(
        r["sources"][1],
        json!({"source":"link/","status":"unavailable","reason":reason})
    );
    assert!(retained.failures.contains(&reason));
    assert_eq!(
        r["sources"][2],
        json!({"source":"missing/","status":"absent"})
    );
    assert!(
        retain(
            root.path(),
            output.path(),
            "verify",
            &[],
            b"original native publication process\n evidence: ",
            b""
        )
        .nested
        .is_none()
    );
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
/// Decode each emitted pair independently and recover the original byte.
fn wire_hex_roundtrips(digest: &[u8; 32], index: usize)
    requires index < 32,
{
    let text = super::policy::files::digest_ascii(digest);
    let hi = text[2*index];
    let lo = text[2*index+1];
    assert(48u8 <= hi <= 57u8 || 97u8 <= hi <= 102u8);
    assert(48u8 <= lo <= 57u8 || 97u8 <= lo <= 102u8);
    let high = if hi <= 57u8 { hi - 48u8 } else { hi - 97u8 + 10 };
    let low = if lo <= 57u8 { lo - 48u8 } else { lo - 97u8 + 10 };
    assert(high as int * 16 + low as int == digest@[index as int] as int);
}
}

#[test]
fn template_landing_binds_both_jobs_to_the_wrapper_attempt_and_the_selected_sha() {
    use chrono_host_release::template_run::{check, promotion};
    use serde_json::{Value, json};
    let repository = "chrono-harness/chrono-harness-copier";
    let selected = "9798705dd5eb436307b5c84b56e9b086fdfedc3d";
    let wrapper = "bacdf785fd25dfa9f619a85dbd77159e29e5003c";
    let run = json!({"id":45916682140_u64,"run_attempt":1,"run_number":15,"event":"workflow_dispatch",
        "repository":{"full_name":repository},"head_repository":{"full_name":repository},
        "path":".github/workflows/copier.yml","head_branch":"dev","head_sha":wrapper,
        "status":"completed","conclusion":"success","display_title":"CodeQL 45895050659/1"});
    let job = |name: &str, step: &str| {
        json!({"run_id":45916682140_u64,"run_attempt":1,
        "head_sha":wrapper,"name":name,"status":"completed","conclusion":"success",
        "steps":[{"name":step,"conclusion":"success"}]})
    };
    let landing = json!({"id":45916682140_u64,"attempt":1,"event":"workflow_dispatch",
        "codeql_run":45895050659_u64,"codeql_attempt":1,
        "jobs":[job("Select landed dependency", "Select the landed commit"),
                job(&format!("Check landed {selected}"), "Check the landed commit")]});
    let query = json!({"repository":repository,"workflow":"copier.yml","branch":"dev","sha":selected,
        "run":run,"landing":landing});
    let verify = |q: &Value| check(serde_json::to_vec(q).unwrap().as_slice());
    verify(&query).unwrap();
    let mut native = query.clone();
    native["run"]["event"] = json!("workflow_run");
    native["landing"]["event"] = json!("workflow_run");
    verify(&native).unwrap();
    for (pointer, value) in [
        ("/branch", json!("main")),
        ("/sha", json!(wrapper)),
        ("/run/event", json!("pull_request")),
        ("/run/head_repository/full_name", json!("elsewhere/fork")),
        ("/run/path", json!(".github/workflows/other.yml")),
        ("/run/display_title", json!("CodeQL 45895050659/2")),
        ("/landing/id", json!(10)),
        ("/landing/jobs/0/conclusion", json!("skipped")),
        ("/landing/jobs/1/run_attempt", json!(2)),
        ("/landing/jobs/1/head_sha", json!(selected)),
        ("/landing/jobs/1/run_id", json!(10)),
        ("/landing/jobs/1/steps/0/conclusion", json!("skipped")),
    ] {
        let mut wrong = query.clone();
        *wrong.pointer_mut(pointer).unwrap() = value;
        assert!(verify(&wrong).is_err(), "{pointer}");
    }
    let mut duplicate = query.clone();
    duplicate["landing"]["jobs"]
        .as_array_mut()
        .unwrap()
        .push(landing["jobs"][1].clone());
    assert!(verify(&duplicate).is_err());
    let stable = json!({"kind":"adopted","selected":selected,"tag":"v0.1.0-alpha.15","version":"0.1.0",
        "repository":repository,"workflow":"copier.yml","origin":run,"landing":landing,
        "development":{"status":"ahead"},"main":{"status":"ahead"}});
    let promote = |q: &Value| promotion(serde_json::to_vec(q).unwrap().as_slice());
    promote(&stable).unwrap();
    let head = "1111111111111111111111111111111111111111";
    let first = "2222222222222222222222222222222222222222";
    let branch = "dependabot/github_actions/dev/actions";
    let mut checked = query.clone();
    checked["run"]["display_title"] = json!("PR check 771/2");
    checked["run"]["event"] = json!("workflow_run");
    checked["run"]["path"] = json!(".github/workflows/dependency-landing.yml");
    checked["landing"] = json!({
        "id":run["id"], "attempt":1, "event":"workflow_run", "jobs":landing["jobs"],
        "pr_check_run":771, "pr_check_attempt":2,
        "pr_check":{"id":771, "run_attempt":2, "run_number":37, "event":"pull_request", "head_sha":head,
            "path":".github/workflows/copier.yml", "head_branch":branch, "status":"completed",
            "conclusion":"success", "repository":{"full_name":repository},
            "head_repository":{"full_name":repository}, "pull_requests":[]},
        "pull_request":{"number":5, "merged":true, "merged_at":"2026-11-29T16:00:00Z",
            "merge_commit_sha":selected, "base":{"ref":"dev", "repo":{"full_name":repository}},
            "head":{"sha":head, "ref":branch, "repo":{"full_name":repository}},
            "user":{"login":"dependabot[bot]"}, "merged_by":{"login":"github-actions[bot]"},
            "auto_merge":{"enabled_by":{"login":"github-actions[bot]"}}},
        "commit":{"sha":selected, "parents":[{"sha":first},{"sha":head}]}
    });
    verify(&checked).unwrap();
    let mut pr_promotion = stable.clone();
    pr_promotion["origin"] = checked["run"].clone();
    pr_promotion["landing"] = checked["landing"].clone();
    assert!(promote(&pr_promotion).is_err());
    pr_promotion["tag"] = json!("v0.1.0-alpha.37");
    promote(&pr_promotion).unwrap();
    for (pointer, value) in [
        ("/run/path", json!(".github/workflows/copier.yml")),
        ("/run/display_title", json!("CodeQL 771/2")),
        ("/landing/event", json!("workflow_dispatch")),
        ("/landing/pr_check/run_attempt", json!(1)),
        ("/landing/pr_check/run_number", json!(0)),
        ("/landing/pr_check/head_branch", json!("other")),
        ("/landing/pr_check/head_sha", json!(first)),
        (
            "/landing/pr_check/path",
            json!(".github/workflows/untrusted.yml"),
        ),
        ("/landing/pr_check/event", json!("push")),
        (
            "/landing/pr_check/head_repository/full_name",
            json!("other/fork"),
        ),
        ("/landing/pull_request/merged", json!(false)),
        ("/landing/pull_request/merge_commit_sha", json!(head)),
        ("/landing/pull_request/base/ref", json!("main")),
        ("/landing/pull_request/user/login", json!("someone")),
        ("/landing/pull_request/merged_by/login", json!("someone")),
        (
            "/landing/pull_request/auto_merge/enabled_by/login",
            json!("someone"),
        ),
        ("/landing/commit/parents/0/sha", json!("bad")),
        ("/landing/commit/parents/1/sha", json!(first)),
        ("/landing/commit/parents", json!([{"sha":head}])),
    ] {
        let mut wrong = checked.clone();
        *wrong.pointer_mut(pointer).unwrap() = value;
        assert!(verify(&wrong).is_err(), "{pointer}");
    }
    let mut ambiguous = checked;
    ambiguous["landing"]["codeql_run"] = json!(771);
    ambiguous["landing"]["codeql_attempt"] = json!(2);
    assert!(verify(&ambiguous).is_err());
    for (pointer, value) in [
        ("/tag", json!("v0.1.0-alpha.16")),
        ("/selected", json!(wrapper)),
        ("/development/status", json!("diverged")),
        ("/main/status", json!("behind")),
    ] {
        let mut wrong = stable.clone();
        *wrong.pointer_mut(pointer).unwrap() = value;
        assert!(promote(&wrong).is_err(), "{pointer}");
    }
}

#[test]
fn process_receipt_binds_each_stream_and_preserves_the_original_signal() {
    use chrono_host_release::process::{CapturedProcess, CapturedStream};
    let mut child = CapturedProcess {
        pid: 41,
        argv: vec!["tool".into(), "two words".into()],
        cwd: "/fixed/root".into(),
        started_ns: 51,
        finished_ns: Some(72),
        duration_seconds: 0.25,
        child_exit: Some(-9),
        stdout: CapturedStream {
            bytes: b"abc".to_vec(),
            path: None,
            failures: vec!["retention: first".into(), "retention: second".into()],
            complete: true,
        },
        stderr: CapturedStream {
            bytes: vec![],
            path: Some("processes/4.stderr".into()),
            failures: vec![],
            complete: true,
        },
        failures: vec![],
        observation: json!({"launcher_pid":30,"exit_signal":9,"engine_exit_code":137}),
    };
    let mut expected = json!({
        "phase":"verify","operation":"lint","argv":["tool","two words"],"cwd":"/fixed/root",
        "pid":41,"started_ns":51,"finished_ns":72,"exit_code":-9,
        "stdout":{"size":3,"sha256":"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            "status":"unavailable","error":"retention: first; retention: second","bytes":[97,98,99]},
        "stderr":{"size":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            "path":"processes/4.stderr"},
        "observation":{"launcher_pid":30,"exit_signal":9,"engine_exit_code":137}
    });
    assert_eq!(child.receipt("verify", Some("lint")), expected);
    assert_eq!(child.exit_code(), 137);
    child.stdout.complete = false;
    child.finished_ns = None;
    child.child_exit = None;
    expected["stdout"]["status"] = json!("incomplete");
    expected["finished_ns"] = Value::Null;
    expected["exit_code"] = Value::Null;
    expected["operation"] = Value::Null;
    assert_eq!(child.receipt("verify", None), expected);
    assert_eq!(child.exit_code(), 2);
}

#[test]
fn incomplete_output_keeps_observed_bytes_and_prevents_a_successful_unit() {
    use chrono_host_release::process::{CapturedProcess, CapturedStream};
    let incomplete = CapturedStream {
        bytes: vec![10],
        path: None,
        failures: vec![],
        complete: false,
    };
    let receipt = incomplete.receipt();
    assert_eq!(receipt["bytes"], json!([10]));
    assert_eq!(receipt["status"], "incomplete");
    assert!(receipt.get("path").is_none());
    let child = CapturedProcess {
        pid: 9,
        argv: vec![],
        cwd: ".".into(),
        started_ns: 1,
        finished_ns: Some(2),
        duration_seconds: 0.0,
        child_exit: Some(0),
        stdout: incomplete,
        stderr: CapturedStream {
            bytes: vec![],
            path: Some("stderr".into()),
            failures: vec![],
            complete: true,
        },
        failures: vec![],
        observation: Value::Null,
    };
    assert!(!child.passed());
    assert_eq!(child.exit_code(), 2);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn template_cli_preserves_json_lines_and_silent_acceptance() {
    let tmp = tempfile::tempdir().unwrap();
    let run = |cmd, request: Value| cli(tmp.path(), cmd, &[], request.to_string().as_bytes());
    let sha = "a".repeat(40);
    let repo = "x/y";
    let cases = [
        (
            "template-run-v1",
            json!({"repository":repo,"branch":"dev","workflow":"check.yml","sha":sha,
            "run":{"repository":{"full_name":repo},"head_repository":{"full_name":repo},
            "path":".github/workflows/check.yml","head_branch":"dev","head_sha":sha,
            "event":"push","status":"completed","conclusion":"success"}}),
            "",
        ),
        (
            "template-acceptance-v1",
            json!({"sha":sha,"step":"exercise","required_jobs":["linux"],
            "jobs":[{"name":"linux","head_sha":sha,"conclusion":"success",
            "steps":[{"name":"exercise","conclusion":"success"}]}]}),
            "",
        ),
        (
            "template-release-v1",
            json!({"tag":"v1.0.0","draft":false,"prerelease":false,
            "assets":{},"release":{"tag_name":"v1.0.0","draft":false,"prerelease":false,"assets":[]}}),
            "",
        ),
        (
            "template-promotion-v1",
            json!({"kind":"version-policy","config":{"kind":"binary"}}),
            "false\n",
        ),
        (
            "template-publication-v1",
            json!({"kind":"notes","expected":"x","release":{"body":"x"}}),
            "true\n",
        ),
        (
            "template-consumer-pin-v1",
            json!({"kind":"copier","repository":repo,"version":"1.0.0",
            "rolling":false,"answers":{"_src_path":"gh:x/y","_commit":"v1.0.0-alpha.2"}}),
            "[\"v1.0.0-alpha.2\",null]\n",
        ),
        ("template-latest-stable-v1", json!([]), "null\n"),
        (
            "template-next-version-v1",
            json!({"floor":"0.1.2","latest":"0.1.11"}),
            "\"0.1.12\"\n",
        ),
    ];
    for (command, input, expected) in cases {
        let out = run(command, input);
        assert_eq!(out.status.code(), Some(0), "{command}: {out:?}");
        assert!(out.stderr.is_empty());
        assert_eq!(out.stdout, expected.as_bytes(), "{command}");
    }
    let refused = run(
        "template-acceptance-v1",
        json!({"sha":sha,"step":"exercise","required_jobs":["linux"],"jobs":[]}),
    );
    assert_eq!(refused.status.code(), Some(2));
    assert!(refused.stdout.is_empty());
    assert_eq!(refused.stderr, b"missing successful consumer on linux\n");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn export_binds_the_installed_mode_and_rechecks_source_before_writing_the_manifest() {
    use chrono_host_release::recipe::NativeFrontend;
    use sha2::{Digest, Sha256};
    use std::os::unix::fs::PermissionsExt;
    let digest = |bytes: &[u8]| {
        Sha256::digest(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    };
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let mut loaded = release_inputs();
    loaded.recipe.native_jobs.insert(
        "test".into(),
        [
            ("build".into(), "compile".into()),
            ("verify".into(), "verify_job".into()),
            ("collect".into(), "aggregate".into()),
        ]
        .into(),
    );
    let profile = ".chrono-harness/ci/bootstrap.json";
    loaded.recipe.tools.insert("git".into(), "git".into());
    loaded.recipe.native_frontends.insert(
        "test".into(),
        NativeFrontend {
            job: "producer".into(),
            directory: "frontend".into(),
            executable: "release".into(),
            bootstrap_report: "original.json".into(),
            bootstrap_profile: profile.into(),
            cost: "registered".into(),
        },
    );
    let methods = recipe_files(&root, loaded);
    mock(&root, "chrono-judge-registration");
    mock(&root, "chrono-host-bootstrap");
    mock(&root, "git");
    let workflow = ".github/workflows/chrono-release.yml";
    fs::create_dir_all(root.join(".chrono-harness/ci")).unwrap();
    fs::write(
        root.join(".chrono-harness/ci/release.json"),
        json!({"workflow_path":workflow}).to_string(),
    )
    .unwrap();
    let executable = std::env::var_os("CHRONO_HOST_RELEASE_TEST_EXE").unwrap();
    let installed = ".chrono-harness/bin/chrono-host-release";
    let path = root.join(installed);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    let size = fs::copy(&executable, &path).unwrap();
    let mode = if fs::metadata(&executable).unwrap().permissions().mode() & 0o7777 == 0o755 {
        0o711
    } else {
        0o755
    };
    fs::set_permissions(&path, fs::Permissions::from_mode(mode)).unwrap();
    let hash = digest(&fs::read(&path).unwrap());
    let source = json!({"commit":"a".repeat(40),"tree":"b".repeat(40),"dirty":false,"error":null});
    let raw = "{\"build\":true}\n";
    let bytes = b"out\x00log";
    fs::write(root.join("stream"), bytes).unwrap();
    let checkout = json!({"source":source,"platform":{"system":"Linux","machine":"x86_64"},
        "report":raw,"summary":{"destinations":[installed],
          "installed":[{"path":installed,"sha256":hash}],
          "streams":[{"path":"stream","size":bytes.len(),"sha256":digest(bytes)}]}});
    let blob = "d".repeat(40);
    let run = |dir: &str, first: &Value, last: &Value, calls: &str, preflight: Option<&str>| {
        let mut commands = json!({"sequence":[
            {"program":"chrono-judge-registration","args":["execution-methods"],"stdin":{},"exit":0,
                "stdout":methods.to_string(),"stderr":""},
            {"program":"chrono-host-bootstrap","args":["original-report-v1"],"stdin":{"operation":"checkout","profile":profile},
                "exit":0,"stdout":first.to_string(),"stderr":""},
            {"program":"chrono-host-bootstrap","args":["original-report-v1"],"stdin":{"operation":"source"},
                "exit":0,"stdout":last.to_string(),"stderr":""}]});
        let mut vars = vec![
            ("CHRONO_RELEASE_RUN", "42"),
            ("CHRONO_RELEASE_ATTEMPT", "3"),
            ("CHRONO_RELEASE_JOB", "producer"),
        ];
        if dir == "empty-run" {
            vars[0].1 = "";
        } else if dir == "wrong-job" {
            vars[2].1 = "not-producer";
        }
        if let Some(fault) = preflight {
            let commit = source["commit"].as_str().unwrap();
            let exit = if fault.starts_with("git-error") {
                37
            } else {
                0
            };
            commands["sequence"].as_array_mut().unwrap().insert(2,json!({"program":"git",
                "args":["--no-replace-objects","rev-parse","--verify","--end-of-options",format!("{commit}:{workflow}")],
                "stdout":format!("{blob}\n"),"stderr":"","exit":exit,"fault":fault}));
            if fault == "occupied" {
                commands["sequence"][2]["occupied_archive"] =
                    json!(format!("{dir}/executable.tar"));
            }
            if fault.ends_with("blocked-workflow") {
                commands["sequence"][2]["block_receipt"] = json!(format!("{dir}/workflow.json"));
            }
            vars.extend([
                ("GITHUB_ACTIONS", "true"),
                ("GITHUB_REPOSITORY", "owner/repository"),
                ("GITHUB_WORKFLOW_SHA", commit),
                (
                    "GITHUB_WORKFLOW_REF",
                    "owner/repository/.github/workflows/chrono-release.yml@refs/heads/dev",
                ),
            ]);
        }
        fs::write(root.join("mock.json"), commands.to_string()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let out = run_cli(&root, ".", &[dir, "--export-frontend"], b"", &vars);
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls,
            "{dir}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        if preflight.is_some() {
            assert_eq!(out.stdout, format!("{blob}\n").as_bytes(), "{out:?}");
        } else {
            assert!(out.stdout.is_empty());
        }
        out
    };
    for (folder, message) in [
        (
            "empty-run",
            "E_RELEASE_FRONTEND: missing CHRONO_RELEASE_RUN",
        ),
        (
            "wrong-job",
            "E_RELEASE_FRONTEND: unregistered frontend producing job",
        ),
    ] {
        let out = run(folder, &checkout, &source, "1", None);
        assert_eq!(out.status.code(), Some(2));
        assert_eq!(out.stderr, format!("{message}\n").as_bytes());
        assert!(!root.join(folder).exists());
    }
    let out = run("valid", &checkout, &source, "4", Some(""));
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    let dir = root.join("valid");
    assert_eq!(fs::read(dir.join("stream")).unwrap(), bytes);
    assert_eq!(fs::read(dir.join("original.json")).unwrap(), raw.as_bytes());
    let archive = fs::read(dir.join("executable.tar")).unwrap();
    let manifest: Value =
        serde_json::from_slice(&fs::read(dir.join("frontend.json")).unwrap()).unwrap();
    let preflight: Value =
        serde_json::from_slice(&fs::read(dir.join("workflow.json")).unwrap()).unwrap();
    assert_eq!(preflight["status"], "passed");
    assert_eq!(preflight["identity"], manifest["workflow"]);
    assert!(preflight.get("failure").is_none());
    assert_eq!(
        manifest,
        json!({"schema":"chrono-release-frontend/v1","source":source,
        "system":"Linux","machine":"x86_64","workflow":{"path":workflow,
            "workflow_commit":source["commit"],"source_commit":source["commit"],"blob":blob},
        "lineage":{"kind":"github","job":"producer","run_id":"42","attempt":"3"},
        "bootstrap":{"path":"original.json","sha256":digest(raw.as_bytes()),"size":raw.len()},
        "archive":{"path":"executable.tar","size":archive.len(),"sha256":digest(&archive)},
        "executable":{"path":"release","sha256":hash,"size":size,"mode":mode,"error":null}})
    );
    let out = run("bad-workflow", &checkout, &source, "3", Some("git-error"));
    let git_error = format!(
        "E_RELEASE_IDENTITY: workflow Git observation exited 37 for {}:{workflow}",
        source["commit"].as_str().unwrap()
    );
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert_eq!(out.stderr, format!("{git_error}\n").as_bytes());
    let dir = root.join("bad-workflow");
    let preflight: Value =
        serde_json::from_slice(&fs::read(dir.join("workflow.json")).unwrap()).unwrap();
    assert_eq!(preflight["status"], "failed");
    assert_eq!(preflight["failure"], git_error);
    assert!(preflight.get("identity").is_none());
    assert_eq!(preflight["processes"].as_array().unwrap().len(), 1);
    assert_eq!(preflight["processes"][0]["exit_code"], 37);
    assert_eq!(
        fs::read(dir.join("processes/0.stdout")).unwrap(),
        out.stdout
    );
    for path in ["executable.tar", "original.json", "stream", "frontend.json"] {
        assert!(!dir.join(path).exists());
    }
    for fault in ["blocked-workflow", "git-error-blocked-workflow"] {
        let out = run(fault, &checkout, &source, "3", Some(fault));
        let dir = root.join(fault);
        let target = dir.join("workflow.json");
        assert!(target.is_dir());
        let io = fs::write(target, []).unwrap_err();
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert_eq!(out.stderr, format!("E_RELEASE_DELIVERY: {io}\n").as_bytes());
        assert_eq!(
            fs::read(dir.join("processes/0.stdout")).unwrap(),
            out.stdout
        );
        assert!(fs::read(dir.join("processes/0.stderr")).unwrap().is_empty());
        for path in ["executable.tar", "original.json", "stream", "frontend.json"] {
            assert!(!dir.join(path).exists());
        }
    }
    let out = run("occupied", &checkout, &source, "3", Some("occupied"));
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    let blocked = root.join("occupied");
    let archive = blocked.join("executable.tar");
    let error = fs::File::create_new(&archive).unwrap_err();
    assert_eq!(
        out.stderr,
        format!("E_RELEASE_TRANSPORT: {error}\n").as_bytes()
    );
    assert_eq!(fs::read(&archive).unwrap(), b"prior");
    for path in ["original.json", "stream", "frontend.json"] {
        assert!(!blocked.join(path).exists());
    }
    let mut changed = source.clone();
    changed["tree"] = json!("c".repeat(40));
    let out = run("drift", &checkout, &changed, "3", None);
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert_eq!(
        out.stderr,
        b"E_RELEASE_FRONTEND: frontend source changed during export\n"
    );
    assert!(root.join("drift/executable.tar").is_file());
    assert_eq!(fs::read(root.join("drift/stream")).unwrap(), bytes);
    assert!(!root.join("drift/frontend.json").exists());
    let mut bad = checkout.clone();
    bad["summary"]["installed"][0]["sha256"] = json!("0".repeat(64));
    let out = run("bad", &bad, &source, "2", None);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(
        out.stderr,
        b"E_RELEASE_FRONTEND: original bootstrap installation differs from release frontend\n"
    );
    assert!(!root.join("bad").exists());
    let out = run("changed-mode", &checkout, &source, "3", Some("mode"));
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert_eq!(
        out.stderr,
        b"E_RELEASE_FRONTEND: installed frontend changed during export\n"
    );
    assert!(root.join("changed-mode/executable.tar").is_file());
    assert!(!root.join("changed-mode/original.json").exists());
    assert!(!root.join("changed-mode/frontend.json").exists());
    fs::write(path, b"other").unwrap();
    let out = run("other", &bad, &source, "2", None);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(
        out.stderr,
        b"E_RELEASE_FRONTEND: executing frontend differs from bootstrap installation\n"
    );
    assert!(!root.join("other").exists());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn executable_receipt_rejects_the_first_bad_field_before_narrowing() {
    use chrono_host_release::transport::ExecutableIdentity;
    let hash = "0".repeat(64);
    let valid = json!({"sha256":hash,"size":0,"mode":0o7777});
    assert_eq!(
        ExecutableIdentity::from_receipt(&valid).unwrap(),
        ExecutableIdentity {
            sha256: hash.clone(),
            size: 0,
            mode: 0o7777
        }
    );
    for (value, reason) in [
        (
            json!({"sha256":"F".repeat(64)}),
            "invalid executable digest",
        ),
        (json!({"sha256":hash,"size":-1}), "invalid executable size"),
        (json!({"sha256":hash,"size":0}), "invalid executable mode"),
        (
            json!({"sha256":hash,"size":0,"mode":0o10001}),
            "invalid executable mode",
        ),
        (
            json!({"sha256":hash,"size":0,"mode":0o644}),
            "missing executable mode",
        ),
    ] {
        assert_eq!(
            ExecutableIdentity::from_receipt(&value).unwrap_err(),
            format!("E_RELEASE_TRANSPORT: {reason}")
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn compiler_fingerprint_projects_only_matching_proxies_to_their_own_active_compiler() {
    use chrono_host_release::receipt::Verified;
    let identity = |h: &str, size: u64, mode: u32| json!({"sha256":h,"size":size,"mode":mode});
    let proxy = identity("shim", 10, 493);
    let cargo = identity("cargo", 11, 493);
    let rustc = identity("rustc", 12, 493);
    let active = json!({"cargo":cargo,"rustc":rustc});
    let mut row = Verified {
        directory: Default::default(),
        sha256: String::new(),
        receipt: json!({}),
    };
    assert_eq!(row.compiler_fingerprint(), None);
    row.receipt = json!({"environment":{"CARGO_INCREMENTAL":"0"},"toolchain":{
      "versions":{"cargo":"1","rustc":"2"},"tools":{"rustup":proxy,"cargo":proxy,"rustc":proxy},
      "active_compilers":active}});
    row.receipt["toolchain"]["tools"]["cargo"]["path"] = json!("/bin/cargo");
    let mut expected = json!({"versions":{"cargo":"1","rustc":"2"},"incremental":"0",
        "active_compilers":active,"tools":active});
    assert_eq!(row.compiler_fingerprint(), Some(expected.clone()));
    for direct in [
        identity("other", 10, 493),
        identity("shim", 11, 493),
        identity("shim", 10, 489),
    ] {
        for name in ["cargo", "rustc"] {
            row.receipt["toolchain"]["tools"][name] = direct.clone();
            expected["tools"][name] = direct.clone();
            assert_eq!(row.compiler_fingerprint(), Some(expected.clone()));
            row.receipt["toolchain"]["tools"][name] = proxy.clone();
            expected["tools"][name] = active[name].clone();
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn assert_process_receipt(row: &Value, expected: Value) {
    // The clock and launcher belong to the live mock. Check their domains
    // separately so the fixed expectation never takes values from the receipt.
    let started = row["started_ns"].as_u64().unwrap();
    let finished = row["finished_ns"].as_u64().unwrap();
    assert!(started > 0 && finished >= started);
    let observation = &row["observation"];
    assert!(observation["launcher_pid"].as_u64().unwrap() > 0);
    let timeout = observation["timeout_ns"].as_u64().unwrap();
    assert!((1..=10_000_000_000).contains(&timeout));
    let mut fixed = row.clone();
    let fields = fixed.as_object_mut().unwrap();
    fields.remove("started_ns");
    fields.remove("finished_ns");
    let observation = fields
        .get_mut("observation")
        .unwrap()
        .as_object_mut()
        .unwrap();
    observation.remove("launcher_pid");
    observation.remove("timeout_ns");
    assert_eq!(fixed, expected);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn units_check_each_producer_before_staging_and_each_consumer_after_execution() {
    use chrono_host_release::recipe::{Binding, Consumer, Unit};
    use sha2::{Digest, Sha256};
    use std::os::unix::fs::PermissionsExt;

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let mut loaded = release_inputs();
    for name in ["git", "rustup"] {
        loaded.recipe.tools.insert(name.into(), name.into());
    }
    // All external commands terminate at the Rust observed-command-v1 double.
    mock(&root, "chrono-judge-registration");
    for name in ["git", "rustup", "cargo", "rustc", "unused"] {
        fs::write(root.join(name), name).unwrap();
        fs::set_permissions(root.join(name), fs::Permissions::from_mode(0o755)).unwrap();
    }
    for manifest in ["Cargo.toml", "other.toml"] {
        fs::write(root.join(manifest), b"").unwrap();
    }
    loaded.recipe.manifests.push("other.toml".into());
    loaded
        .plan
        .assets
        .insert("other".into(), "out/other".into());
    loaded.recipe.consumer_staging.bindings.push(Binding {
        asset: "other".into(),
        destinations: vec!["bin/other".into()],
    });
    loaded.recipe.units.insert(
        1,
        Unit::Build {
            id: "second".into(),
            manifest: "other.toml".into(),
            asset: "other".into(),
            needs: vec![],
            handoff: "second-out".into(),
        },
    );
    let Unit::Verify {
        needs,
        rust_toolchain,
        ..
    } = &mut loaded.recipe.units[2]
    else {
        unreachable!()
    };
    *rust_toolchain = true;
    loaded.recipe.rust_components = vec!["rustfmt".into(), "clippy".into()];
    needs.push("second".into());
    loaded.recipe.verification_consumers.insert(
        "verify".into(),
        Consumer {
            need: "check both tools".into(),
            release_assets: vec!["tool".into(), "other".into()],
        },
    );
    loaded.recipe.collector.needs.push("second".into());
    loaded
        .recipe
        .unit_costs
        .insert("second".into(), "registered".into());
    let mut methods = recipe_files(&root, loaded);
    methods["check"][0]["argv"] = json!(["--assets", "tool and other"]);
    let source = "a".repeat(40);
    let tree = "b".repeat(40);
    let call = |program: &str, args: &[&str], stdout: &str| json!({"program":program,"args":args,"stdout":stdout,"stderr":"","exit":0});
    let git = || {
        [
            call("git", &["rev-parse", "HEAD"], &source),
            call("git", &["rev-parse", "HEAD^{tree}"], &tree),
            call(
                "git",
                &["status", "--porcelain", "--untracked-files=normal"],
                "",
            ),
        ]
    };
    let digest = |bytes: &[u8]| {
        Sha256::digest(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    };
    let run = |job: &str,
               dir: &str,
               dependencies: &Value,
               incremental: &str,
               expected: i32,
               drift: bool| {
        let mut calls = git().to_vec();
        if job != "collect" {
            calls.push(call(
                "rustup",
                &[
                    "toolchain",
                    "install",
                    "1.100.1",
                    "--profile",
                    "minimal",
                    "--component",
                    "rustfmt",
                    "--component",
                    "clippy",
                ],
                "",
            ));
            for name in ["cargo", "rustc"] {
                calls.push(call(
                    "rustup",
                    &["which", "--toolchain", "1.100.1", name],
                    &format!(" {}\n", root.join(name).display()),
                ));
            }
            for name in ["cargo", "rustc"] {
                calls.push(call(
                    name,
                    &["--version"],
                    &format!("{name} 1.100.1 (fixture)"),
                ));
            }
        }
        if matches!(job, "build" | "second") {
            let (manifest, target) = if job == "build" {
                ("Cargo.toml", "out/tool")
            } else {
                ("other.toml", "out/other")
            };
            let mut build = call(
                "cargo",
                &[
                    "build",
                    "--release",
                    "--locked",
                    "--manifest-path",
                    manifest,
                ],
                "",
            );
            build["build"] = json!(target);
            if dir == "occupied" {
                build["occupied_archive"] = json!(format!("{dir}/executable.tar"));
            }
            calls.push(build);
        } else if dir != "mixed" && dir != "verifier" && !dir.starts_with("import-") {
            let mut tracking = call(
                "git",
                &[
                    "--literal-pathspecs",
                    "ls-files",
                    "-z",
                    "--",
                    "bin/tool",
                    "bin/other",
                ],
                "",
            );
            match dir {
                "stage-tracked" | "stage-git" => {
                    tracking["stdout"] = json!("bin/other\0");
                    if dir == "stage-git" {
                        tracking["exit"] = json!(17);
                        tracking["stderr"] = json!("index unavailable");
                    }
                }
                "stage-mode" => tracking["fault"] = json!(dir),
                "verify-retention" => {
                    tracking["occupied_archive"] = json!("verify-retention/processes/9.stderr");
                }
                "verify-retention-directory" => {
                    tracking["retention_directory_leaf"] =
                        json!("verify-retention-directory/processes");
                }
                "changed-metadata-blocked" => {
                    tracking["block_receipt"] = json!(format!("{dir}/dependency-file.json"))
                }
                _ => {}
            }
            calls.push(tracking);
            let mut child = if job == "collect" {
                let output = root.join(dir);
                call(
                    "out/tool",
                    &[
                        "pack",
                        "--root",
                        root.to_str().unwrap(),
                        "--plan",
                        output.join("release-plan.json").to_str().unwrap(),
                        "--output",
                        output.join("package").to_str().unwrap(),
                    ],
                    "pack output",
                )
            } else {
                call("unused", &["--assets", "tool and other"], "check output")
            };
            if drift {
                child["fault"] = json!("drift");
            }
            if dir.starts_with("pack-") {
                child["fault"] = json!(dir);
            }
            if expected == 23 {
                child["exit"] = json!(23);
                child["stderr"] = json!("child error");
            }
            if matches!(dir, "transport" | "child-transport") {
                child["failure"] = json!("lost stream");
            }
            if dir == "verify-retention" {
                child["failure"] = json!("lost stream");
                child["fault"] = json!("stderr-incomplete");
            }
            if dir != "replaced" && !dir.starts_with("changed-") && !dir.starts_with("stage-") {
                calls.push(child);
            }
        }
        if expected == 0 || dir.starts_with("final-") {
            let [mut id, mut tree, mut clean] = git();
            match dir {
                "final-tree" => tree["stdout"] = json!("c".repeat(40)),
                "final-commit" => id["stdout"] = json!("c".repeat(40)),
                "final-dirty" => clean["stdout"] = json!(" M Cargo.toml\n"),
                "final-error" => {
                    clean["stdout"] = json!(" M Cargo.toml\n");
                    id["stdout"] = json!("changed");
                    tree["exit"] = json!(17);
                }
                _ => {
                    id["stdout"] = json!(format!(" {source}\n"));
                    tree["stdout"] = json!(format!("{}\n", tree["stdout"].as_str().unwrap()));
                }
            }
            calls.extend([clean, id, tree]);
        }
        if dir == "empty-run-binding" {
            calls.truncate(3);
        }
        if matches!(dir, "selector-failed" | "selector-blocked-receipt") {
            calls.truncate(5);
            calls[4]["exit"] = json!(37);
            calls[4]["stderr"] = json!("original selector failure");
            if dir == "selector-blocked-receipt" {
                calls[4]["occupied_archive"] = json!(format!("{dir}/receipt.json"));
            }
        }
        let path =
            std::env::join_paths([root.join("first"), root.clone(), root.join("last")]).unwrap();
        let path = path.to_str().unwrap();
        let mut script = json!({"job":job,"units":calls,"unit_path":path});
        script[json!(["execution-methods"]).to_string()] =
            json!({"stdin":{},"stdout":methods.to_string(),"stderr":"","exit":0});
        fs::write(root.join("mock.json"), script.to_string()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let deps = dependencies.to_string();
        let vars = [
            ("CHRONO_RELEASE_LOCAL", "1"),
            (
                "CHRONO_RELEASE_RUN",
                if dir == "empty-run-binding" { "" } else { "42" },
            ),
            ("CHRONO_RELEASE_ATTEMPT", "1"),
            ("CHRONO_RELEASE_JOB", job),
            ("CHRONO_RELEASE_DEPENDENCIES", &deps),
            ("CARGO_INCREMENTAL", incremental),
            ("PATH", path),
        ];
        let mut args = vec![dir];
        if job == "collect" {
            let metadata = match dir {
                "changed-metadata-spelling" => format!(" {deps}\n"),
                "changed-metadata-value" => {
                    let mut other = dependencies.clone();
                    other["verify"]["outputs"]["attempt"] = json!("2");
                    other.to_string()
                }
                "changed-metadata-json" => "{".to_owned(),
                _ => deps.clone(),
            };
            fs::write(root.join("metadata"), metadata).unwrap();
            args.push("--collect");
        } else {
            args.extend(["--unit", job]);
        }
        let out = run_cli(&root, ".", &args, b"", &vars);
        let err = String::from_utf8(out.stderr).unwrap();
        if dir == "selector-blocked-receipt" {
            let target = root.join(dir).join("receipt.json");
            let io = fs::File::create_new(&target).unwrap_err();
            let failure = format!("E_RELEASE_EXECUTION: {io}");
            assert_eq!(out.status.code(), Some(37));
            assert_eq!(fs::read(target).unwrap(), b"prior");
            assert_eq!(fs::read(root.join("calls")).unwrap(), b"5");
            assert_eq!(
                fs::read(root.join(dir).join("processes/4.stderr")).unwrap(),
                b"original selector failure"
            );
            let stdout: String = calls
                .iter()
                .map(|c| c["stdout"].as_str().unwrap())
                .collect();
            assert_eq!(out.stdout, stdout.as_bytes());
            let argv = [
                root.join("rustup").to_str().unwrap().to_owned(),
                "which".into(),
                "--toolchain".into(),
                "1.100.1".into(),
                "cargo".into(),
            ];
            let main = format!(
                "E_RELEASE_EXECUTION: original compiler-executable process exited 37: {argv:?}"
            );
            assert!(err.contains(&format!("{main}\nrelease unit receipt publication failed: {failure}\ncannot retain release unit evidence: {failure}\n")), "{err}");
            return (Value::Null, Value::Null);
        }
        let bytes = fs::read(root.join(dir).join("receipt.json"))
            .unwrap_or_else(|_| panic!("{dir}: {err}"));
        let receipt: Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(
            out.status.code(),
            Some(expected),
            "{dir}: {err} started_ns={} finished_ns={} platform_started_ns={} platform_span_ns={}",
            receipt["started_ns"],
            receipt["finished_ns"],
            receipt["platform_started_ns"],
            receipt["platform_span_ns"]
        );
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls.len().to_string(),
            "{dir}: {err} {receipt}"
        );
        let stdout: String = calls
            .iter()
            .map(|c| c["stdout"].as_str().unwrap())
            .collect();
        assert_eq!(out.stdout, stdout.as_bytes(), "{dir}");
        if expected == 0 {
            assert!(err.is_empty(), "{err}");
            assert_eq!(receipt["status"], "passed");
        } else {
            assert_eq!(receipt["status"], "failed");
            assert!(err.contains(receipt["failure"]["message"].as_str().unwrap()));
        }
        if expected == 23 {
            assert!(err.contains("child error"));
            assert_eq!(receipt["failure"]["exit_code"], 23);
        }
        let digest = digest(&bytes);
        (
            receipt,
            json!({"result":"success","outputs":{"artifact_id":digest,"run_id":"42","attempt":"1"}}),
        )
    };
    let (empty, _) = run("build", "empty-run-binding", &json!({}), "0", 2, false);
    assert_eq!(empty["failure"]["phase"], "source-clean");
    assert_eq!(
        empty["failure"]["message"],
        "E_RELEASE_EXECUTION: missing original CHRONO_RELEASE_RUN binding"
    );
    assert!(
        !root
            .join("empty-run-binding/dependency-context.json")
            .exists()
    );
    let (bad, _) = run("build", "selector-failed", &json!({}), "0", 37, false);
    assert_eq!(bad["failure"]["phase"], "compiler-executable");
    assert_eq!(bad["failure"]["exit_code"], 37);
    assert_eq!(
        fs::read(root.join("selector-failed/processes/4.stderr")).unwrap(),
        b"original selector failure"
    );
    assert!(!root.join("selector-failed/executable.tar").exists());
    run(
        "build",
        "selector-blocked-receipt",
        &json!({}),
        "0",
        37,
        false,
    );
    let (blocked, _) = run("build", "occupied", &json!({}), "0", 2, false);
    let path = root.join("occupied/executable.tar");
    let error = fs::File::create_new(&path).unwrap_err();
    assert_eq!(blocked["failure"]["phase"], "build");
    assert_eq!(
        blocked["failure"]["message"],
        format!("E_RELEASE_TRANSPORT: {error}")
    );
    assert_eq!(blocked["assets"], json!({}));
    assert!(blocked.get("transport").is_none());
    assert_eq!(fs::read(path).unwrap(), b"prior");
    let (first_receipt, first) = run("build", "build-out", &json!({}), "0", 0, false);
    let raw_receipt = fs::read(root.join("build-out/receipt.json")).unwrap();
    let mut expected_receipt = serde_json::to_vec_pretty(&first_receipt).unwrap();
    expected_receipt.push(b'\n');
    assert_eq!(raw_receipt, expected_receipt);
    let archive = fs::read(root.join("build-out/executable.tar")).unwrap();
    assert_eq!(
        first_receipt["assets"],
        json!({"tool":{"path":"out/tool",
        "size":8, "mode":0o755, "sha256":digest(b"out/tool"), "error":null}})
    );
    assert_eq!(
        first_receipt["transport"],
        json!({"path":"executable.tar",
        "size":archive.len(), "sha256":digest(&archive)})
    );
    let (_, different) = run("second", "second-out", &json!({}), "1", 0, false);
    let (mixed, _) = run(
        "verify",
        "mixed",
        &json!({"build":first,"second":different}),
        "0",
        2,
        false,
    );
    assert_eq!(
        mixed["failure"]["message"],
        "E_RELEASE_EXECUTION: selected producer toolchain versions differ"
    );
    assert_eq!(mixed["assets"]["tool"]["selection"]["job"], "build");
    assert!(mixed["assets"].get("other").is_none() && !root.join("bin").exists());
    fs::rename(root.join("second-out"), root.join("different")).unwrap();
    let (_, second) = run("second", "second-out", &json!({}), "0", 0, false);
    let mut selected = json!({"build":first,"second":second});
    let (verifier, _) = run("verify", "verifier", &selected, "1", 2, false);
    assert_eq!(
        verifier["failure"]["message"],
        "E_RELEASE_EXECUTION: verification toolchain differs from selected producers"
    );
    assert!(verifier.get("consumer_staging").is_none() && !root.join("bin").exists());
    // A Git failure wins even with a tracked path in the original stdout.
    for (dir, code) in [("stage-git", 17), ("stage-tracked", 2)] {
        let (r, _) = run("verify", dir, &selected, "0", code, false);
        assert_eq!(r["failure"]["phase"], "consumer-tracking");
        let git = r["processes"].as_array().unwrap().last().unwrap();
        let argv = [
            root.join("git").to_str().unwrap().to_owned(),
            "--literal-pathspecs".into(),
            "ls-files".into(),
            "-z".into(),
            "--".into(),
            "bin/tool".into(),
            "bin/other".into(),
        ];
        assert_eq!(git["argv"], json!(argv));
        if code == 17 {
            assert_eq!(git["exit_code"], 17);
            assert_eq!(
                r["failure"]["message"],
                format!(
                    "E_RELEASE_EXECUTION: original consumer-tracking process exited 17: {argv:?}"
                )
            );
        } else {
            assert_eq!(git["exit_code"], 0);
            assert_eq!(
                r["failure"]["message"],
                "E_RELEASE_EXECUTION: release consumer destination is tracked by Git"
            );
        }
        assert!(r.get("consumer_staging").is_none() && !root.join("bin").exists());
    }
    // A source mode change precedes copying. A blocked second target keeps
    // the completed first copy. Both errors must retain a complete snapshot.
    for dir in ["stage-mode", "stage-blocked"] {
        let blocked = root.join("bin/other");
        if dir == "stage-blocked" {
            fs::create_dir_all(&blocked).unwrap();
        }
        let (r, _) = run("verify", dir, &selected, "0", 2, false);
        let expected = if dir == "stage-mode" {
            "E_RELEASE_STAGING: selected source changed before staging".to_owned()
        } else {
            format!("publication target is not a file: {}", blocked.display())
        };
        assert_eq!(r["failure"]["message"], expected);
        let rows = r["consumer_staging"]["observations"].as_array().unwrap();
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0]["phase"], "staged");
        assert_eq!(rows[0]["operation"], Value::Null);
        assert_eq!(rows[0]["matches"], false);
        let files = rows[0]["files"].as_array().unwrap();
        let paths: Vec<_> = files.iter().map(|f| f["path"].as_str().unwrap()).collect();
        assert_eq!(paths, ["bin/other", "bin/tool", "out/other", "out/tool"]);
        assert!(files[0]["error"].is_string() && files[0]["sha256"].is_null());
        assert_eq!(files[2], r["assets"]["other"]["identity"]);
        if dir == "stage-mode" {
            assert_eq!(files[3]["mode"], 0o700);
            assert_eq!(files[3]["sha256"], digest(b"out/tool"));
            assert!(files[1]["error"].is_string() && !root.join("bin").exists());
        } else {
            assert_eq!(files[3], r["assets"]["tool"]["identity"]);
            assert_eq!(files[1]["sha256"], digest(b"out/tool"));
            assert_eq!(fs::read(root.join("bin/tool")).unwrap(), b"out/tool");
            assert!(blocked.is_dir());
            fs::remove_dir(blocked).unwrap();
        }
    }
    let snapshots = |r: &Value, phase: &str, intact: bool| {
        let rows = r["consumer_staging"]["observations"].as_array().unwrap();
        assert_eq!(rows.len(), 3);
        for (i, name) in [
            "staged".to_string(),
            format!("before-{phase}"),
            format!("after-{phase}"),
        ]
        .iter()
        .enumerate()
        {
            assert_eq!(rows[i]["phase"], json!(name));
            assert_eq!(rows[i]["matches"], i < 2 || intact);
            assert_eq!(
                rows[i]["operation"],
                if i != 0 && phase == "verification" {
                    json!("check")
                } else {
                    Value::Null
                }
            );
            assert_eq!(rows[i]["files"].as_array().unwrap().len(), 4);
        }
    };
    let (changed, _) = run("verify", "changed", &selected, "0", 2, true);
    assert_eq!(
        changed["failure"]["message"],
        "E_RELEASE_EXECUTION: changed release consumer after verification"
    );
    snapshots(&changed, "verification", false);
    let (ok, verify) = run("verify", "verify-out", &selected, "0", 0, false);
    snapshots(&ok, "verification", true);
    let parent_unix_ns = || {
        std::time::UNIX_EPOCH
            .elapsed()
            .expect("verify-retention parent wall clock is before the Unix epoch")
            .as_nanos()
    };
    let before_ns = parent_unix_ns();
    let (failed, _) = run("verify", "verify-retention", &selected, "0", 23, false);
    let after_ns = parent_unix_ns();
    snapshots(&failed, "verification", true);
    let rows = failed["processes"].as_array().unwrap();
    assert_eq!(rows.len(), 10);
    for field in ["started_ns", "finished_ns"] {
        let observed_ns = u128::from(rows[9][field].as_u64().unwrap());
        assert!(
            (before_ns..=after_ns).contains(&observed_ns),
            "verify-retention processes[9].{field} = {observed_ns} is outside the parent Unix nanosecond window [{before_ns}, {after_ns}]"
        );
    }
    let argv = [
        root.join("unused").to_str().unwrap().to_owned(),
        "--assets".into(),
        "tool and other".into(),
    ];
    let retention = format!("retention: {}", std::io::Error::from_raw_os_error(17));
    assert_process_receipt(
        &rows[9],
        json!({
            "phase":"verification","operation":"check","argv":argv,"cwd":root,"pid":78,
            "exit_code":23,
            "stdout":{"path":"processes/9.stdout","size":12,
                "sha256":"988520c6a91fdd2718fa0c79f4c38a69aadf5a1b050896a0332334b924acfb77"},
            "stderr":{"status":"incomplete","error":retention,"size":11,
                "sha256":"05e52de8e785005fce0634967cbdc22c35c19121689d6e54af257ae432539874",
                "bytes":[99,104,105,108,100,32,101,114,114,111,114]},
            "observation":{"executable":root.join("unused"),"environment_digest":"env",
                "output_limit_bytes":67108864,
                "sha256":"febe1d741b49e5a9c31526728d8c5134a803adfc4c04c4f052673722ed85597e",
                "exit_signal":null,"engine_exit_code":23,"failure":"lost stream"}
        }),
    );
    assert_eq!(
        failed["failure"],
        json!({
            "phase":"verification","exit_code":23,
            "message":format!("E_RELEASE_EXECUTION: original verification process exited 23: {argv:?}")
        })
    );
    assert_eq!(
        failed["secondary_failures"],
        json!([
            {"phase":"verification","component":"original process transport","message":"lost stream"},
            {"phase":"verification","component":"original process transport","message":retention}
        ])
    );
    let streams = root.join("verify-retention/processes");
    assert_eq!(fs::read(streams.join("9.stdout")).unwrap(), b"check output");
    assert_eq!(fs::read(streams.join("9.stderr")).unwrap(), b"prior");
    let (blocked, _) = run(
        "verify",
        "verify-retention-directory",
        &selected,
        "0",
        23,
        false,
    );
    let streams = root.join("verify-retention-directory/processes");
    let directory_error = fs::create_dir_all(&streams).unwrap_err();
    let reported = format!("retention: {directory_error}");
    assert_eq!(blocked["failure"], failed["failure"]);
    let child = &blocked["processes"][9];
    assert_eq!(child["exit_code"], 23);
    for (stream, bytes) in [
        ("stdout", b"check output".as_slice()),
        ("stderr", b"child error"),
    ] {
        assert_eq!(child[stream]["status"], "unavailable");
        assert_eq!(child[stream]["error"], reported);
        assert_eq!(child[stream]["bytes"], json!(bytes));
        assert!(child[stream].get("path").is_none());
    }
    assert_eq!(fs::read(streams).unwrap(), b"directory leaf");
    assert!(
        !root
            .join("verify-retention-directory/processes-before/9.stdout")
            .exists()
    );
    selected["verify"] = verify;
    // Finish the selected run after both package failures. Independent
    // fault cases reuse its originals but have their own output directories.
    let (failed, _) = run("collect", "failed", &selected, "0", 23, true);
    snapshots(&failed, "package", false);
    assert_eq!(failed["failure"]["phase"], "package");
    assert!(failed.get("package").is_none());
    assert!(root.join("failed/originals/verify/receipt.json").is_file());
    let (postpack, _) = run("collect", "postpack", &selected, "0", 2, true);
    snapshots(&postpack, "package", false);
    assert_eq!(
        postpack["failure"]["message"],
        "E_RELEASE_EXECUTION: changed consumer after package"
    );
    assert!(root.join("postpack/package/release.json").is_file());
    assert!(!root.join("postpack/release.json").exists());
    let (published, _) = run("collect", "complete", &selected, "0", 0, false);
    for (dir, code) in [("transport", 2), ("child-transport", 23)] {
        let (receipt, _) = run("collect", dir, &selected, "0", code, false);
        snapshots(&receipt, "package", true);
        assert_eq!(receipt["failure"]["phase"], "package");
        assert_eq!(
            receipt["secondary_failures"],
            json!([{
                "phase":"package","component":"original process transport","message":"lost stream"
            }])
        );
        let child = receipt["processes"].as_array().unwrap().last().unwrap();
        assert_eq!(child["phase"], "package");
        assert_eq!(child["observation"]["failure"], "lost stream");
        if code == 23 {
            assert_eq!(child["exit_code"], 23);
            let argv: Vec<String> = serde_json::from_value(child["argv"].clone()).unwrap();
            assert_eq!(
                receipt["failure"]["message"],
                format!("E_RELEASE_EXECUTION: original package process exited 23: {argv:?}")
            );
        } else {
            assert_eq!(child["exit_code"], 0);
            assert_eq!(receipt["failure"]["exit_code"], Value::Null);
            assert_eq!(
                receipt["failure"]["message"],
                "E_RELEASE_EXECUTION: original process or output transport failed"
            );
        }
        assert!(receipt.get("package").is_none());
    }
    for dir in ["final-tree", "final-commit", "final-dirty", "final-error"] {
        let child = dir == "final-error";
        let (receipt, _) = run(
            "collect",
            dir,
            &selected,
            "0",
            if child { 17 } else { 2 },
            false,
        );
        assert!(receipt["package"].is_object());
        let rows = receipt["processes"].as_array().unwrap();
        let phases: Vec<_> = rows[rows.len() - 3..]
            .iter()
            .map(|r| r["phase"].as_str().unwrap())
            .collect();
        assert_eq!(phases, ["source-clean-final", "source-final", "tree-final"]);
        assert_eq!(receipt["failure"]["phase"], "tree-final");
        if child {
            assert_eq!(receipt["failure"]["exit_code"], 17);
            let argv = [
                root.join("git").to_str().unwrap().to_owned(),
                "rev-parse".into(),
                "HEAD^{tree}".into(),
            ];
            assert_eq!(
                receipt["failure"]["message"],
                format!("E_RELEASE_EXECUTION: original tree-final process exited 17: {argv:?}")
            );
        } else {
            assert_eq!(
                receipt["failure"]["message"],
                "E_RELEASE_EXECUTION: fixed release source changed during unit"
            );
        }
    }
    for (dir, reason) in [
        (
            "pack-source",
            "final package source/version/platform mismatch",
        ),
        ("pack-null", "missing final package assets"),
        ("pack-member", "final package asset membership mismatch"),
        ("pack-extra", "final package file membership mismatch"),
        ("pack-name", "final package asset filename mismatch"),
        ("pack-size", "final package asset byte/mode mismatch"),
        ("pack-hash", "final package asset byte/mode mismatch"),
        ("pack-mode", "final package asset byte/mode mismatch"),
        ("pack-first", "final package asset byte/mode mismatch"),
    ] {
        let (rejected, _) = run("collect", dir, &selected, "0", 2, false);
        snapshots(&rejected, "package", true);
        assert_eq!(rejected["failure"]["phase"], "package-identity", "{dir}");
        assert_eq!(
            rejected["failure"]["message"],
            format!("E_RELEASE_EXECUTION: {reason}"),
            "{dir}"
        );
        assert!(rejected.get("package").is_none());
        assert!(root.join(dir).join("package/release.json").is_file());
        assert!(!root.join(dir).join("release.json").exists());
    }
    let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    for dir in [
        "pack-manifest-exists",
        "pack-asset-exists",
        "pack-asset-link",
    ] {
        let (rejected, _) = run("collect", dir, &selected, "0", 2, false);
        snapshots(&rejected, "package", true);
        assert_eq!(rejected["failure"]["phase"], "package-identity", "{dir}");
        assert!(rejected.get("package").is_none());
        let output = root.join(dir);
        let staging = output.join("package");
        let tool = format!("tool-{platform}");
        let other = format!("other-{platform}");
        let manifest = dir == "pack-manifest-exists";
        let blocked = output.join(if manifest { "release.json" } else { &tool });
        let expected = if dir == "pack-asset-link" {
            assert_eq!(fs::read_link(&blocked).unwrap(), Path::new("missing"));
            format!("symlink path is not allowed: {}", blocked.display())
        } else {
            assert_eq!(fs::read(&blocked).unwrap(), b"existing");
            "E_RELEASE_EXECUTION: package output collision".to_owned()
        };
        assert_eq!(rejected["failure"]["message"], expected, "{dir}");
        // Only the completed prefix is visible. The failed member stays staged.
        assert_eq!(fs::read(staging.join(&tool)).unwrap(), b"out/tool");
        let (prefix, rest) = if manifest {
            (&staging, &output)
        } else {
            (&output, &staging)
        };
        assert!(prefix.join("release.json").is_file());
        assert_eq!(fs::read(prefix.join(&other)).unwrap(), b"out/other");
        assert!(!rest.join(&other).exists());
        if manifest {
            assert!(!output.join(&tool).exists());
        } else {
            assert!(!staging.join("release.json").exists());
        }
    }
    assert!(!root.join("complete/package").exists());
    snapshots(&published, "package", true);
    let first_start = first_receipt["started_ns"].as_u64().unwrap();
    assert_eq!(published["platform_started_ns"], first_start);
    for result in [&published, &failed, &postpack] {
        assert_eq!(
            result["platform_span_ns"],
            result["finished_ns"].as_u64().unwrap() - first_start
        );
    }
    assert!(root.join("complete/release.json").is_file());
    for id in ["build", "second", "verify"] {
        let original = root.join(format!("{id}-out"));
        let copy = root.join("complete/originals").join(id);
        let raw = fs::read(original.join("receipt.json")).unwrap();
        let receipt: Value = serde_json::from_slice(&raw).unwrap();
        let index = &published["originals"][id];
        assert_eq!(fs::read(copy.join("receipt.json")).unwrap(), raw);
        assert_eq!(
            index["receipt.json"],
            json!({"path":"receipt.json","sha256":digest(&raw),"size":raw.len()})
        );
        let processes = receipt["processes"].as_array().unwrap();
        let streams = processes
            .iter()
            .flat_map(|row| [&row["stdout"], &row["stderr"]]);
        for declaration in std::iter::once(&receipt["dependency_input"]).chain(streams) {
            let name = declaration["path"].as_str().unwrap();
            assert_eq!(index[name], *declaration, "{id}/{name}");
            let bytes = fs::read(copy.join(name)).unwrap();
            assert_eq!(bytes, fs::read(original.join(name)).unwrap());
            assert_eq!(declaration["sha256"], digest(&bytes));
            assert_eq!(declaration["size"], bytes.len());
        }
        assert_eq!(index.as_object().unwrap().len(), 2 + 2 * processes.len());
    }
    assert_eq!(
        published["package"]["release_sha256"],
        digest(&fs::read(root.join("complete/release.json")).unwrap())
    );
    assert_eq!(published["package"]["assets"].as_object().unwrap().len(), 2);
    for asset in ["tool", "other"] {
        let path = published["package"]["assets"][asset]["path"]
            .as_str()
            .unwrap();
        let source = format!("out/{asset}");
        let name = format!(
            "{asset}-{}-{}",
            std::env::consts::OS,
            std::env::consts::ARCH
        );
        assert_eq!(
            published["package"]["assets"][asset],
            json!({"path":name,"sha256":digest(source.as_bytes()),"size":source.len(),"mode":0o755,"error":null})
        );
        assert_eq!(
            fs::read(root.join("complete").join(path)).unwrap(),
            format!("out/{asset}").as_bytes()
        );
    }
    // The file describes the current downloads, not a replacement for needs.
    // A bad verifier pin would fail next. Only equal JSON gets that far.
    let mut stale = selected.clone();
    stale["verify"]["outputs"]["artifact_id"] = json!("0".repeat(64));
    let needs = stale.to_string();
    let check_metadata = |receipt: &Value, dir: &str, bytes: &[u8]| {
        assert_eq!(
            fs::read(root.join(dir).join("dependency-file.json")).unwrap(),
            bytes
        );
        assert_eq!(
            receipt["dependency_file"],
            json!({
                "source_path":"metadata", "path":"dependency-file.json",
                "sha256":digest(bytes), "size":bytes.len()
            })
        );
    };
    check_metadata(&published, "complete", selected.to_string().as_bytes());
    for dir in [
        "changed-metadata-value",
        "changed-metadata-json",
        "changed-metadata-blocked",
        "changed-metadata-spelling",
    ] {
        let (receipt, _) = run("collect", dir, &stale, "0", 2, false);
        let output = root.join(dir);
        let target = output.join("dependency-file.json");
        assert_eq!(
            fs::read(output.join("dependency-context.json")).unwrap(),
            needs.as_bytes()
        );
        assert_eq!(receipt["assets"], published["assets"]);
        assert!(receipt.get("verifications").is_none());
        for path in ["originals", "release-plan.json", "package"] {
            assert!(!output.join(path).exists());
        }
        let reason = &receipt["failure"]["message"];
        if dir == "changed-metadata-spelling" {
            assert_eq!(receipt["failure"]["phase"], "selected-verification:verify");
            assert_eq!(
                reason,
                "E_RELEASE_RECEIPT: selected local original receipt digest mismatch"
            );
            check_metadata(&receipt, dir, format!(" {needs}\n").as_bytes());
            continue;
        }
        assert_eq!(
            receipt["failure"]["phase"], "consumer-tracking",
            "{dir}: {reason}"
        );
        assert!(receipt.get("dependency_file").is_none());
        if dir == "changed-metadata-blocked" {
            assert!(target.is_dir());
            let io = fs::File::create_new(target).unwrap_err();
            assert_eq!(reason, &format!("E_RELEASE_EXECUTION: {io}"));
        } else {
            assert!(!target.exists());
            assert_eq!(
                reason,
                if dir == "changed-metadata-json" {
                    "EOF while parsing an object at line 1 column 1"
                } else {
                    "E_RELEASE_EXECUTION: native current dependency metadata differs from selected downloads"
                }
            );
        }
    }

    // The ordinary reader must reject the second original before Git or a
    // replacement. Keep the first accepted asset, and rebind the local digest
    // except when testing that the outer receipt check takes precedence.
    let build = root.join("second-out/receipt.json");
    let original = fs::read(&build).unwrap();
    let second_receipt: Value = serde_json::from_slice(&original).unwrap();
    let imported = &published["assets"]["other"];
    assert_eq!(imported["receipt_sha256"], digest(&original));
    assert_eq!(imported["identity"], second_receipt["assets"]["other"]);
    assert_eq!(imported["transport"], second_receipt["transport"]);
    assert_eq!(imported["selection"], published["selected"]["second"]);
    let target = root.join("out/other");
    let prior = fs::read(&target).unwrap();
    let membership = "E_RELEASE_RECEIPT: build asset membership/path differs";
    let declaration = "E_RELEASE_RECEIPT: invalid executable transport declaration";
    for (dir, expected) in [
        (
            "import-pin",
            "E_RELEASE_RECEIPT: selected local original receipt digest mismatch",
        ),
        (
            "import-map",
            "E_RELEASE_RECEIPT: missing build asset identities",
        ),
        ("import-extra", membership),
        ("import-error", membership),
        ("import-path", membership),
        (
            "import-mode",
            "E_RELEASE_TRANSPORT: invalid executable mode",
        ),
        ("import-name", declaration),
        ("import-empty", "E_RELEASE_RECEIPT: missing sha256"),
        ("import-hash", declaration),
        (
            "import-size",
            "E_RELEASE_RECEIPT: missing executable archive size",
        ),
        (
            "import-permission",
            "E_RELEASE_TRANSPORT: invalid executable archive member/path/mode",
        ),
        (
            "import-length",
            "E_RELEASE_TRANSPORT: selected executable archive mismatch",
        ),
        (
            "import-bytes",
            "E_RELEASE_TRANSPORT: selected executable archive mismatch",
        ),
    ] {
        let mut changed = second_receipt.clone();
        match dir {
            "import-pin" | "import-map" => changed["assets"] = Value::Null,
            "import-extra" => changed["assets"]["extra"] = json!({}),
            "import-error" => {
                assert_eq!(
                    changed["assets"]["other"]
                        .as_object_mut()
                        .unwrap()
                        .remove("error"),
                    Some(Value::Null)
                );
            }
            "import-path" => {
                changed["assets"]["other"]["path"] = json!("out/tool");
                changed["assets"]["other"]["size"] = Value::Null;
            }
            "import-mode" => {
                changed["assets"]["other"]["mode"] = json!((1_u64 << 32) + 0o755);
                changed["transport"] = Value::Null;
            }
            "import-name" => changed["transport"] = json!({"path":"other.tar"}),
            "import-empty" => changed["transport"]["sha256"] = json!(""),
            "import-hash" => {
                changed["transport"]["sha256"] = json!("A".repeat(64));
                changed["transport"]["size"] = Value::Null;
            }
            "import-size" => changed["transport"]["size"] = json!("0"),
            "import-length" => {
                changed["transport"]["size"] =
                    json!(second_receipt["transport"]["size"].as_u64().unwrap() + 1)
            }
            "import-permission" => changed["assets"]["other"]["mode"] = json!(0o711),
            "import-bytes" => changed["transport"]["sha256"] = json!("0".repeat(64)),
            _ => unreachable!(),
        }
        let bytes = serde_json::to_vec(&changed).unwrap();
        let mut inputs = selected.clone();
        if dir != "import-pin" {
            inputs["second"]["outputs"]["artifact_id"] = json!(digest(&bytes));
        }
        let job = if matches!(dir, "import-error" | "import-permission") {
            inputs.as_object_mut().unwrap().remove("verify");
            "verify"
        } else {
            "collect"
        };
        fs::write(&build, &bytes).unwrap();
        fs::write(&target, b"previous").unwrap();
        let (rejected, _) = run(job, dir, &inputs, "0", 2, false);
        fs::write(&build, &original).unwrap();
        assert_eq!(fs::read(&build).unwrap(), original);
        assert_eq!(
            rejected["failure"]["phase"], "selected-build:second",
            "{dir}"
        );
        assert_eq!(rejected["failure"]["message"], expected, "{dir}");
        assert_eq!(rejected["assets"]["tool"], published["assets"]["tool"]);
        assert!(rejected["assets"].get("other").is_none());
        assert!(rejected.get("consumer_staging").is_none());
        assert_eq!(fs::read(&target).unwrap(), b"previous");
        fs::write(&target, &prior).unwrap();
    }

    // Rebind the outer receipt in all cases. Only changed-selection also
    // rebinds the dependency input, so it passes the reader before collection.
    let file = root.join("verify-out/receipt.json");
    let context = root.join("verify-out/dependency-context.json");
    let before = fs::read(&file).unwrap();
    let original_context = fs::read(&context).unwrap();
    // The recipe leaves incremental compilation open. A valid verifier
    // receipt can still disagree with both selected builds. That conflict
    // must win even when the recorded consumption also differs.
    for dir in ["changed-incremental", "changed-incremental-and-lineage"] {
        let mut changed = ok.clone();
        assert_eq!(changed["environment"]["CARGO_INCREMENTAL"], "0");
        changed["environment"]["CARGO_INCREMENTAL"] = json!("1");
        if dir == "changed-incremental-and-lineage" {
            changed["assets"]["other"]["receipt_sha256"] = json!("0".repeat(64));
        }
        let bytes = serde_json::to_vec(&changed).unwrap();
        fs::write(&file, &bytes).unwrap();
        let mut inputs = selected.clone();
        inputs["verify"]["outputs"]["artifact_id"] = json!(digest(&bytes));
        let (rejected, _) = run("collect", dir, &inputs, "0", 2, false);
        fs::write(&file, &before).unwrap();
        assert_eq!(fs::read(&file).unwrap(), before);
        assert_eq!(rejected["failure"]["phase"], "selected-verification:verify");
        assert_eq!(
            rejected["failure"]["message"],
            "E_RELEASE_EXECUTION: selected verification toolchain differs from producers",
            "{dir}"
        );
        assert_eq!(rejected["assets"], published["assets"]);
        assert!(rejected.get("verifications").is_none());
        for path in ["originals", "release-plan.json", "package"] {
            assert!(!root.join(dir).join(path).exists());
        }
    }
    for (dir, expected) in [
        (
            "changed-extra-tool",
            "selected executable membership differs",
        ),
        ("changed-tool-key", "selected executable membership differs"),
        (
            "changed-action-tool",
            "selected verification action tool differs",
        ),
        (
            "changed-tool-map",
            "missing original selected tool evidence",
        ),
        ("changed-invalid-tool", "invalid executable size"),
        (
            "changed-tool-observation",
            "execution/toolchain tool observations differ",
        ),
        (
            "changed-duplicate-install",
            "missing or repeated original toolchain-install invocation",
        ),
        (
            "changed-duplicate-selector",
            "missing or repeated original compiler-executable invocation",
        ),
        (
            "changed-reverse-version",
            "original registered invocation differs",
        ),
        (
            "changed-duplicate-verify",
            "missing or repeated original verification invocation",
        ),
        (
            "changed-missing-tree",
            "missing or repeated original tree-final invocation",
        ),
        (
            "changed-extra-argument",
            "original registered invocation differs",
        ),
        (
            "changed-compiler-type",
            "original registered invocation differs",
        ),
        (
            "changed-source-argv",
            "original registered invocation differs",
        ),
        (
            "changed-clean-newline",
            "selected source has no original clean observation",
        ),
        (
            "changed-operation",
            "original verification operation differs",
        ),
        ("changed-argument", "original registered invocation differs"),
        ("changed-stderr", "missing original size"),
        (
            "changed-exit",
            "selected receipt contains original process failure",
        ),
        (
            "changed-no-exit",
            "selected receipt contains original process failure",
        ),
        ("changed-both", "missing sha256"),
        ("changed-early-stream", "missing original size"),
        ("changed-no-process", "missing original processes"),
        ("changed-start", "missing original unit start"),
        ("changed-finish", "missing original unit finish"),
        (
            "changed-deadline",
            "original unit timing exceeds registered bound",
        ),
        ("changed-owner", "selected artifact lineage mismatch"),
        ("changed-run", "selected artifact lineage mismatch"),
        (
            "changed-source-final",
            "original source observation differs",
        ),
        (
            "changed-clean-final",
            "selected source has no original clean observation",
        ),
        ("changed-version", "selected compiler version differs"),
        (
            "changed-components",
            "original registered invocation differs",
        ),
        ("changed-priority", "original registered invocation differs"),
        ("changed-selector", "original registered invocation differs"),
        (
            "changed-stdout",
            "original compiler observation differs from selected receipt",
        ),
        (
            "changed-count",
            "missing or repeated original compiler-version invocation",
        ),
        (
            "changed-direct",
            "direct compiler execution differs from selected toolchain",
        ),
        ("changed-member", "active compiler membership differs"),
    ] {
        let mut changed = ok.clone();
        let processes = changed["processes"].as_array_mut().unwrap();
        match dir {
            "changed-extra-tool" => {
                let extra = changed["execution_tools"]["git"].clone();
                changed["toolchain"]["tools"]["extra"] = extra.clone();
                changed["execution_tools"]["extra"] = extra;
            }
            "changed-tool-key" => {
                let tools = changed["toolchain"]["tools"].as_object_mut().unwrap();
                let rustc = tools.remove("rustc").unwrap();
                tools.insert("other".into(), rustc);
            }
            "changed-action-tool" => {
                changed["action_tool"] = Value::Null;
                changed["toolchain"]["tools"] = Value::Null;
            }
            "changed-tool-map" => changed["toolchain"]["tools"] = json!([]),
            "changed-invalid-tool" => {
                // The selected identity fails before the inconsistent copy.
                changed["toolchain"]["tools"]["git"]["size"] = Value::Null;
            }
            "changed-tool-observation" => {
                let mode = changed["execution_tools"]["cargo"]["mode"]
                    .as_u64()
                    .unwrap();
                changed["execution_tools"]["cargo"]["mode"] = json!(mode ^ 0o004);
            }
            "changed-duplicate-install" | "changed-duplicate-selector" => {
                let phase = if dir == "changed-duplicate-install" {
                    "toolchain-install"
                } else {
                    "compiler-executable"
                };
                let extra = processes
                    .iter()
                    .find(|p| p["phase"] == phase)
                    .unwrap()
                    .clone();
                processes.push(extra);
            }
            "changed-reverse-version" => {
                let first = processes
                    .iter()
                    .position(|p| p["phase"] == "compiler-version")
                    .unwrap();
                let last = processes
                    .iter()
                    .rposition(|p| p["phase"] == "compiler-version")
                    .unwrap();
                assert_ne!(first, last);
                processes.swap(first, last);
            }
            "changed-duplicate-verify" => {
                let check = processes
                    .iter()
                    .find(|p| p["phase"] == "verification")
                    .unwrap()
                    .clone();
                processes.push(check);
            }
            "changed-missing-tree" => {
                processes.retain(|p| p["phase"] != "tree-final");
            }
            "changed-extra-argument" => {
                let check = processes
                    .iter_mut()
                    .find(|p| p["phase"] == "verification")
                    .unwrap();
                check["argv"].as_array_mut().unwrap().push(json!("--extra"));
            }
            "changed-compiler-type" => {
                let compiler = processes
                    .iter_mut()
                    .find(|p| p["phase"] == "compiler-version")
                    .unwrap();
                compiler["argv"][1] = Value::Null;
            }
            "changed-source-argv" => {
                // Both are invalid. Do not decode the stream before checking argv.
                let source = processes
                    .iter_mut()
                    .find(|p| p["phase"] == "tree-final")
                    .unwrap();
                source["argv"][2] = json!("HEAD");
                source["stdout"] =
                    installation_original(&root.join("verify-out"), "invalid", &[255]);
            }
            "changed-clean-newline" => {
                let status = processes
                    .iter_mut()
                    .find(|p| p["phase"] == "source-clean-final")
                    .unwrap();
                status["stdout"] =
                    installation_original(&root.join("verify-out"), "newline", b"\n");
            }
            "changed-operation" | "changed-argument" => {
                let check = processes
                    .iter_mut()
                    .find(|p| p["phase"] == "verification")
                    .unwrap();
                check["argv"].as_array_mut().unwrap().swap(1, 2);
                if dir == "changed-operation" {
                    check["operation"] = json!("wrong");
                }
            }
            "changed-stderr" => {
                processes.last_mut().unwrap()["stderr"]["size"] = Value::Null;
            }
            "changed-exit" => {
                let last = processes.last_mut().unwrap();
                last["exit_code"] = json!(9);
                last["stdout"] = Value::Null;
            }
            "changed-no-exit" => {
                assert_eq!(
                    processes
                        .last_mut()
                        .unwrap()
                        .as_object_mut()
                        .unwrap()
                        .remove("exit_code"),
                    Some(json!(0))
                );
            }
            "changed-both" => {
                let last = processes.last_mut().unwrap();
                last["stdout"]["sha256"] = Value::Null;
                last["stderr"]["size"] = Value::Null;
            }
            "changed-early-stream" => {
                assert!(processes.len() > 1);
                processes[0]["stderr"]["size"] = Value::Null;
                processes.last_mut().unwrap()["exit_code"] = json!(1);
            }
            "changed-no-process" => processes.clear(),
            "changed-start" => {
                changed["started_ns"] = json!(0);
                changed["finished_ns"] = Value::Null;
            }
            "changed-finish" => changed["finished_ns"] = Value::Null,
            "changed-deadline" => {
                changed["started_ns"] = json!(2);
                changed["finished_ns"] = json!(1);
            }
            "changed-owner" => {
                changed["lineage"]["kind"] = json!("github");
                changed["started_ns"] = Value::Null;
            }
            "changed-run" => changed["lineage"]["run_id"] = json!("43"),
            "changed-source-final" | "changed-clean-final" => {
                let observed = processes
                    .iter()
                    .find(|p| p["phase"] == "verification")
                    .unwrap()["stdout"]
                    .clone();
                let name = if dir == "changed-source-final" {
                    "source-final"
                } else {
                    "source-clean-final"
                };
                let source = processes.iter_mut().find(|p| p["phase"] == name).unwrap();
                assert_ne!(source["stdout"], observed);
                source["stdout"] = observed;
            }
            "changed-version" => {
                changed["toolchain"]["versions"]["rustc"] = json!("rustc 1.100.10 (fixture)");
            }
            "changed-components" | "changed-priority" => {
                let install = processes
                    .iter_mut()
                    .find(|p| p["phase"] == "toolchain-install")
                    .unwrap();
                let args = install["argv"].as_array_mut().unwrap();
                assert_eq!(args[7], "rustfmt");
                assert_eq!(args[9], "clippy");
                args.swap(7, 9);
                if dir == "changed-priority" {
                    processes.retain(|row| row["phase"] != "compiler-version");
                }
            }
            "changed-selector" | "changed-stdout" => {
                let mut rows = processes
                    .iter_mut()
                    .filter(|p| p["phase"] == "compiler-executable");
                let cargo = rows.next().unwrap();
                let rustc = rows.next().unwrap();
                let key = if dir == "changed-selector" {
                    "argv"
                } else {
                    "stdout"
                };
                assert_ne!(cargo[key], rustc[key]);
                rustc[key] = cargo[key].clone();
            }
            "changed-count" => {
                let version = processes
                    .iter()
                    .find(|p| p["phase"] == "compiler-version")
                    .unwrap()
                    .clone();
                processes.push(version);
            }
            "changed-direct" => {
                changed["environment"]["RUSTC"] =
                    changed["execution_tools"]["cargo"]["path"].clone();
            }
            "changed-member" => {
                changed["toolchain"]["active_compilers"]["extra"] = json!({});
            }
            _ => unreachable!(),
        }
        let bytes = serde_json::to_vec(&changed).unwrap();
        fs::write(&file, &bytes).unwrap();
        let mut inputs = selected.clone();
        inputs["verify"]["outputs"]["artifact_id"] = json!(digest(&bytes));
        let (rejected, _) = run("collect", dir, &inputs, "0", 2, false);
        fs::write(&file, &before).unwrap();
        assert_eq!(fs::read(&file).unwrap(), before);
        assert_eq!(rejected["failure"]["phase"], "selected-verification:verify");
        assert_eq!(
            rejected["failure"]["message"],
            format!("E_RELEASE_RECEIPT: {expected}"),
            "{dir}"
        );
        assert!(rejected.get("verifications").is_none());
        for path in ["originals", "release-plan.json", "package"] {
            assert!(!root.join(dir).join(path).exists());
        }
    }
    for dir in [
        "changed-lineage",
        "changed-selection",
        "changed-receipt",
        "changed-lineage-and-staging",
        "changed-duplicate-staged-file",
    ] {
        let mut changed = ok.clone();
        let other = changed["assets"]["tool"]["receipt_sha256"].clone();
        assert!(other.is_string());
        if dir == "changed-duplicate-staged-file" {
            let files = changed["consumer_staging"]["observations"][1]["files"]
                .as_array_mut()
                .unwrap();
            files.push(files[0].clone());
        } else if matches!(dir, "changed-lineage" | "changed-lineage-and-staging") {
            assert_ne!(changed["assets"]["other"]["receipt_sha256"], other);
            changed["assets"]["other"]["receipt_sha256"] = other;
            if dir == "changed-lineage-and-staging" {
                changed["consumer_staging"] = Value::Null;
            }
        } else {
            assert_ne!(changed["selected"]["second"]["artifact_id"], other);
            changed["selected"]["second"]["artifact_id"] = other.clone();
            if dir == "changed-selection" {
                let mut deps: Value = serde_json::from_slice(&original_context).unwrap();
                deps["second"]["outputs"]["artifact_id"] = other;
                let input = serde_json::to_vec(&deps).unwrap();
                fs::write(&context, &input).unwrap();
                changed["dependency_input"]["sha256"] = json!(digest(&input));
                changed["dependency_input"]["size"] = json!(input.len());
            }
        }
        let bytes = serde_json::to_vec(&changed).unwrap();
        fs::write(&file, &bytes).unwrap();
        let mut inputs = selected.clone();
        inputs["verify"]["outputs"]["artifact_id"] = json!(digest(&bytes));
        let (rejected, _) = run("collect", dir, &inputs, "0", 2, false);
        fs::write(&file, &before).unwrap();
        fs::write(&context, &original_context).unwrap();
        assert_eq!(fs::read(&file).unwrap(), before);
        assert_eq!(fs::read(&context).unwrap(), original_context);
        assert_eq!(rejected["failure"]["phase"], "selected-verification:verify");
        assert_eq!(
            rejected["failure"]["message"],
            if dir == "changed-duplicate-staged-file" {
                "E_RELEASE_RECEIPT: verification staging phase, file membership or identity differs"
            } else if dir == "changed-receipt" {
                "E_RELEASE_RECEIPT: selected dependencies differ from original current input"
            } else {
                "E_RELEASE_RECEIPT: selected binary or producer lineage changed after verification"
            }
        );
        assert!(rejected.get("verifications").is_none());
        for path in ["originals", "release-plan.json", "package"] {
            assert!(!root.join(dir).join(path).exists());
        }
    }

    // A second successful build supplies identical bytes but a new original.
    // The verifier still names the first receipt. Collection must stop before
    // retaining those originals or running the packaging command.
    fs::rename(root.join("second-out"), root.join("verified-build")).unwrap();
    let (rebuilt, replacement) = run("second", "second-out", &json!({}), "0", 0, false);
    assert_eq!(
        rebuilt["assets"]["other"],
        published["assets"]["other"]["identity"]
    );
    assert_ne!(selected["second"], replacement);
    selected["second"] = replacement;
    let (rejected, _) = run("collect", "replaced", &selected, "0", 2, false);
    assert_eq!(rejected["failure"]["phase"], "selected-verification:verify");
    assert_eq!(
        rejected["failure"]["message"],
        "E_RELEASE_RECEIPT: selected binary or producer lineage changed after verification"
    );
    assert!(rejected.get("verifications").is_none());
    assert!(!root.join("replaced/originals").exists());
    assert!(!root.join("replaced/release-plan.json").exists());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn unit_and_collect_stop_before_opening_a_scope_on_load_or_output_failure() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let mut loaded = release_inputs();
    loaded.recipe.tools.insert("git".into(), "git".into());
    let methods = recipe_files(&root, loaded);
    mock(&root, "chrono-judge-registration");
    mock(&root, "git");
    mock(&root, "unused");
    let query = json!({"sequence":[{"program":"chrono-judge-registration",
        "args":["execution-methods"], "stdin":{}, "stdout":methods.to_string(), "stderr":"", "exit":0}]});
    fs::write(root.join("mock.json"), query.to_string()).unwrap();

    for (id, mode) in [
        ("unit", &["--unit", "verify"][..]),
        ("collect", &["--collect"][..]),
    ] {
        let missing = format!("{id}-before-load");
        let occupied = format!("{id}-before-context");
        let prior = root.join(&occupied);
        fs::create_dir(&prior).unwrap();
        fs::write(prior.join("prior"), b"original\x00output\n").unwrap();
        let run = |output| {
            fs::write(root.join("calls"), "0").unwrap();
            let args = [output]
                .into_iter()
                .chain(mode.iter().copied())
                .collect::<Vec<_>>();
            let out = run_cli(&root, ".", &args, b"", &[]);
            assert_eq!(out.status.code(), Some(2), "{out:?}");
            assert!(out.stdout.is_empty(), "{out:?}");
            out
        };

        fs::rename(root.join("registry"), root.join("held-registry")).unwrap();
        let absent = run(&missing);
        let missing_registry = fs::read(root.join("registry")).unwrap_err();
        assert_eq!(
            absent.stderr,
            format!("E_RELEASE_RECIPE: ./registry: {missing_registry}\n").as_bytes(),
        );
        assert_eq!(fs::read(root.join("calls")).unwrap(), b"0");
        assert!(!root.join(&missing).exists());
        fs::rename(root.join("held-registry"), root.join("registry")).unwrap();

        let blocked = run(&occupied);
        assert_eq!(
            blocked.stderr,
            b"E_RELEASE_EXECUTION: release output already exists\n"
        );
        assert_eq!(fs::read(root.join("calls")).unwrap(), b"1");
        assert_eq!(
            fs::read(prior.join("prior")).unwrap(),
            b"original\x00output\n"
        );
        assert_eq!(fs::read_dir(prior).unwrap().count(), 1);
    }
}

#[cfg(not(verus_keep_ghost))]
fn recipe_files(host: &Path, mut loaded: chrono_host_release::recipe::Loaded) -> Value {
    loaded.recipe.tools.insert("check".into(), "unused".into());
    for id in ["build", "verify", "collect"] {
        loaded
            .recipe
            .unit_costs
            .insert(id.into(), "registered".into());
    }
    let build = host.join(chrono_host_release::recipe::CONFIG);
    fs::create_dir_all(build.parent().unwrap()).unwrap();
    fs::write(build, serde_json::to_vec(&loaded.recipe).unwrap()).unwrap();
    fs::write(host.join("plan"), serde_json::to_vec(&loaded.plan).unwrap()).unwrap();
    fs::write(
        host.join("host"),
        br#"{"artifacts":[{"path":"bin/","tracked":false}]}"#,
    )
    .unwrap();
    fs::write(host.join("registry"), b"{}").unwrap();
    let methods = json!({"check":[{"owner":"owner","operation":"check","tool":"check","argv":[]}]});
    methods
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn local_release_keeps_failed_checkouts_and_accepts_only_its_own_receipts() {
    use std::path::PathBuf;
    use std::time::{SystemTime, UNIX_EPOCH};

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let mut loaded = release_inputs();
    loaded.recipe.tools.insert("git".into(), "git".into());
    let methods = recipe_files(&root, loaded);
    mock(&root, "chrono-judge-registration");
    mock(&root, "git");
    let executable = PathBuf::from(std::env::var_os("CHRONO_HOST_RELEASE_TEST_EXE").unwrap())
        .canonicalize()
        .unwrap();
    let commit = "a".repeat(40);
    for (change, failed) in [
        ("source", "collect"),
        ("job", "build"),
        ("extra", "verify"),
        ("exit", "verify"),
        ("handoff-link", "verify"),
        ("none", ""),
    ] {
        let out = root.join(change);
        let mut calls = vec![
            json!({"program":"git","args":["rev-parse","HEAD"],"stdout":commit,"stderr":"","exit":0}),
            json!({"program":"git","args":["status","--porcelain","--untracked-files=normal"],"stdout":"","stderr":"","exit":0}),
        ];
        let mut needs = json!({});
        for id in ["build", "verify", "collect"] {
            let dir = out.join("roots").join(id);
            let dest = out.join("units").join(id);
            let args = if id == "collect" {
                json!([dir, dest, "--collect"])
            } else {
                json!([dir, dest, "--unit", id])
            };
            let fault = if id == failed && change != "handoff-link" {
                change
            } else if id == "collect" && !failed.is_empty() {
                "exit"
            } else {
                "none"
            };
            let exit = if fault == "exit" { 37 } else { 0 };
            let mut child = json!({"program":executable,"args":args,"child":id,"needs":needs,
                "change":fault,"stdout":"diagnostic","stderr":"original","exit":exit});
            if change == "handoff-link" && id == "build" {
                child["handoff_link"] = json!(true);
            }
            if change == "exit" && id == "verify" {
                child["block_receipt"] = json!(out.join("driver-processes/verify/2.stderr"));
            }
            calls.push(json!({"program":"git","args":["clone","--no-hardlinks","--no-checkout",root,dir],
                "stdout":"","stderr":"","exit":0,"clone":{"checkout":true,"units":[
                    {"program":root.join("git"),"args":["checkout","--detach",commit],"stdout":"","stderr":"","exit":0},
                    child
                ]}}));
            needs[id] = json!(if id == failed { "failure" } else { "success" });
        }
        let mut script = json!({"units":calls});
        script[json!(["execution-methods"]).to_string()] =
            json!({"stdin":{},"stdout":methods.to_string(),"stderr":"","exit":0});
        fs::write(root.join("mock.json"), script.to_string()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let instant = || {
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        };
        let before = instant();
        let result = run_cli(&root, ".", &[change], b"", &[]);
        let after = instant();
        let ok = failed.is_empty();
        assert_eq!(
            result.status.code(),
            Some(if ok { 0 } else { 2 }),
            "{change}: {result:?}"
        );
        assert!(
            result.stdout.is_empty() && result.stderr.is_empty(),
            "{change}: {result:?}"
        );
        assert_eq!(fs::read_to_string(root.join("calls")).unwrap(), "5");
        let report: Value =
            serde_json::from_slice(&fs::read(out.join("local.json")).unwrap()).unwrap();
        assert_eq!(report["status"], if ok { "passed" } else { "failed" });
        if ok {
            let started = report["started_ns"].as_u64().unwrap() as u128;
            let finished = report["finished_ns"].as_u64().unwrap() as u128;
            assert!(before <= started && started <= finished && finished <= after);
        }
        for id in ["build", "verify", "collect"] {
            let unit = &report["units"][id];
            let rejected = id == failed || (id == "collect" && !ok);
            let checkout = out.join("roots").join(id);
            assert_eq!(
                unit["result"],
                if rejected { "failure" } else { "success" },
                "{change} {id}: {unit}"
            );
            assert_eq!(checkout.exists(), rejected);
            if change == "handoff-link" && id != "build" {
                assert_eq!(unit["processes"].as_array().unwrap().len(), 2);
                assert_eq!(unit["outputs"], json!({}));
                assert_eq!(unit["retained_root"], json!(checkout));
                assert_eq!(
                    unit["error"],
                    "E_RELEASE_LOCAL: release handoff contains a link or non-regular member"
                );
                assert_eq!(
                    fs::read(checkout.join("build-out/00-files/original")).unwrap(),
                    b"original\0local\n"
                );
                assert!(!checkout.join("build-out/01-link").exists());
                assert!(!checkout.join("build-out/receipt.json").exists());
                continue;
            }
            assert_eq!(
                unit["processes"].as_array().unwrap().len(),
                3,
                "{change} {id}: {unit}"
            );
            let last = &unit["processes"][2];
            for (stream, bytes) in [("stdout", "diagnostic"), ("stderr", "original")] {
                if change == "exit" && id == "verify" && stream == "stderr" {
                    assert_eq!(last[stream]["status"], "unavailable");
                    assert_eq!(last[stream]["bytes"], json!(bytes.as_bytes()));
                    assert_eq!(last["retention_failures"].as_array().unwrap().len(), 1);
                    assert!(out.join("driver-processes/verify/2.stderr").is_dir());
                    assert_eq!(
                        unit["error"],
                        "E_RELEASE_LOCAL: original local release process failed: exit 37, None"
                    );
                    continue;
                }
                assert_eq!(
                    fs::read(out.join(last[stream]["path"].as_str().unwrap())).unwrap(),
                    bytes.as_bytes()
                );
            }
            if rejected {
                assert_eq!(unit["outputs"], json!({}));
                assert_eq!(unit["retained_root"], json!(checkout));
                if id == failed && change != "exit" {
                    assert_eq!(last["exit_code"], 0);
                    assert_eq!(
                        unit["error"],
                        "E_RELEASE_LOCAL: local child has no matching passing original receipt"
                    );
                } else {
                    assert_eq!(last["exit_code"], 37);
                }
            } else {
                assert_eq!(unit["outputs"]["run_id"], report["run_id"]);
                assert_eq!(unit["outputs"]["attempt"], "1");
                assert!(unit.get("retained_root").is_none());
            }
        }
        assert_eq!(out.join("receipt.json").exists(), ok);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn delivery_rejects_unregistered_inputs_before_observing_the_source() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let methods = recipe_files(&root, release_inputs());
    for tool in ["chrono-judge-registration", "gh", "git"] {
        mock(&root, tool);
    }
    let config = json!({"schema":"chrono-release-delivery/v1",
        "publication":{"repository":"x/y","workflow_id":87,"workflow_path":".github/workflows/check.yml",
            "branch":"dev","stable_branch":"main"},
        "packages":{},"frontend":"cli","tools":{"gh":"gh","git":"git"},"curl":"curl",
        "installation":{"publisher":"p","directory":"bin","shell":"sh"}});
    let git = |args: &[&str], stdout: &str, exit: i32| json!({"program":"git","args":args,"stdout":stdout,"stderr":"","exit":exit});
    let vars = [
        ("CHRONO_RELEASE_RUN", "42"),
        ("CHRONO_RELEASE_ATTEMPT", "2"),
        ("CHRONO_RELEASE_JOB", "deliver"),
        ("CHRONO_RELEASE_CHANNEL", "build"),
        ("CHRONO_RELEASE_DEPENDENCIES", "{}"),
    ];
    let mismatch = "E_RELEASE_DELIVERY: delivery platform or tool registration mismatch";
    for (dir, expected, count) in [
        ("extra-platform", mismatch, 0),
        ("missing-tool", mismatch, 0),
        ("other-tool", mismatch, 0),
        ("wrong-schema", mismatch, 0),
        ("blocked", "E_RELEASE_DELIVERY: original git exited 37", 1),
        ("preview", "E_RELEASE_DELIVERY: original git exited 37", 1),
        (
            "blocked-preview",
            "E_RELEASE_DELIVERY: original git exited 37",
            1,
        ),
        (
            "failed-source",
            "E_RELEASE_DELIVERY: original git exited 37",
            1,
        ),
        (
            "dirty",
            "E_RELEASE_DELIVERY: delivery requires fixed clean source",
            3,
        ),
        ("clean", "missing delivery frontend", 3),
        (
            "delivery-retention",
            "E_RELEASE_DELIVERY: delivery process or original stream retention failed",
            2,
        ),
    ] {
        let mut cfg = config.clone();
        match dir {
            "extra-platform" => {
                cfg["packages"]["mac"] = json!({"platform":"aarch64","directory":"mac"})
            }
            "missing-tool" => cfg["tools"] = json!({"git":"git"}),
            "other-tool" => cfg["tools"] = json!({"other":"gh","git":"git"}),
            "wrong-schema" => cfg["schema"] = json!("chrono-release-delivery/v2"),
            _ => {}
        }
        fs::write(root.join("config"), cfg.to_string()).unwrap();
        let calls = [
            git(
                &["rev-parse", "HEAD"],
                &"a".repeat(40),
                if count == 3 { 0 } else { 37 },
            ),
            git(&["rev-parse", "HEAD^{tree}"], &"b".repeat(40), 0),
            git(
                &["status", "--porcelain", "--untracked-files=normal"],
                if dir == "dirty" { " M src" } else { "" },
                0,
            ),
        ];
        let mut script = json!({"job":"deliver","units":calls});
        if dir == "delivery-retention" {
            // The runner double reads this fixture but never launches Git.
            fs::write(root.join("git"), b"git").unwrap();
            script["units"][0]["exit"] = json!(0);
            script["units"][0]["occupied_archive"] = json!("delivery-retention/processes/1.stdout");
            script["units"][1]["exit"] = json!(37);
            script["units"][1]["stdout"] = json!("abc");
            script["units"][1]["stderr"] = json!("hello");
        }
        if dir.starts_with("blocked") {
            script["units"][0]["block_receipt"] = json!(format!("{dir}/receipt.json"));
        }
        script[json!(["execution-methods"]).to_string()] =
            json!({"stdin":{},"stdout":methods.to_string(),"stderr":"","exit":0});
        fs::write(root.join("mock.json"), script.to_string()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let out = if dir.ends_with("preview") {
            run_cli(
                &root,
                ".",
                &[dir, "--select-preview", "config", "collection"],
                b"",
                &vars,
            )
        } else {
            run_cli(&root, ".", &[dir, "--deliver", "config"], b"", &vars)
        };
        assert_eq!(out.status.code(), Some(2), "{dir}: {out:?}");
        if dir.starts_with("blocked") {
            check_blocked_receipt(&root, &format!("{dir}/receipt.json"), out, expected);
            continue;
        }
        let record: Value =
            serde_json::from_slice(&fs::read(root.join(dir).join("receipt.json")).unwrap())
                .unwrap();
        assert_eq!(record["failure"], expected, "{dir}: {out:?}");
        assert_eq!(record["status"], "failed");
        if !dir.ends_with("preview") {
            assert_eq!(
                record["lineage"],
                json!({"kind":"github","run_id":"42","attempt":"2","job":"deliver"})
            );
        }
        assert_eq!(record["processes"].as_array().unwrap().len(), count);
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            count.to_string()
        );
        if dir == "delivery-retention" {
            assert!(record.get("result").is_none());
            assert_process_receipt(
                &record["processes"][1],
                json!({
                    "phase":"delivery","operation":null,"tool":"git",
                    "argv":[root.join("git"),"rev-parse","HEAD^{tree}"],"cwd":root,"pid":78,
                    "exit_code":37,
                    "stdout":{"status":"unavailable","size":3,"bytes":[97,98,99],
                        "error":format!("retention: {}",std::io::Error::from_raw_os_error(17)),
                        "sha256":"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"},
                    "stderr":{"path":"processes/1.stderr","size":5,
                        "sha256":"2cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73043362938b9824"},
                    "observation":{"executable":root.join("git"),"environment_digest":"env",
                        "output_limit_bytes":67108864,
                        "sha256":"9a881b9b9f23849475296a8cd768ea1965bc3152df7118e60c145975af6aa58a",
                        "exit_signal":null,"engine_exit_code":37,"failure":null}
                }),
            );
            let streams = root.join(dir).join("processes");
            assert_eq!(fs::read(streams.join("1.stdout")).unwrap(), b"prior");
            assert_eq!(fs::read(streams.join("1.stderr")).unwrap(), b"hello");
            assert_eq!(out.stdout, format!("{}abc", "a".repeat(40)).as_bytes());
            assert_eq!(out.stderr, format!("hello{expected}\n").as_bytes());
        } else {
            assert_eq!(
                String::from_utf8(out.stderr).unwrap(),
                format!("{expected}\n")
            );
        }
    }
    for (dir, supplied, field) in [
        ("missing-run", &[][..], "CHRONO_RELEASE_RUN"),
        ("missing-attempt", &vars[..1], "CHRONO_RELEASE_ATTEMPT"),
        ("missing-job", &vars[..2], "CHRONO_RELEASE_JOB"),
    ] {
        fs::write(root.join("calls"), "0").unwrap();
        let out = run_cli(&root, ".", &[dir, "--deliver", "config"], b"", supplied);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty());
        assert_eq!(
            out.stderr,
            format!("E_RELEASE_DELIVERY: missing {field}\n").as_bytes()
        );
        assert_eq!(fs::read_to_string(root.join("calls")).unwrap(), "0");
        assert!(root.join(dir).is_dir());
        assert!(!root.join(dir).join("receipt.json").exists());
    }
    use std::os::unix::ffi::OsStringExt;
    let out = std::process::Command::new(std::env::var_os("CHRONO_HOST_RELEASE_TEST_EXE").unwrap())
        .env_clear()
        .env("PATH", &root)
        .envs(vars)
        .env(
            "CHRONO_RELEASE_ATTEMPT",
            std::ffi::OsString::from_vec(vec![0xff]),
        )
        .current_dir(&root)
        .args([".", "invalid-attempt", "--deliver", "config"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert_eq!(
        out.stderr,
        b"E_RELEASE_DELIVERY: missing CHRONO_RELEASE_ATTEMPT\n"
    );
    assert!(out.stdout.is_empty());
    assert_eq!(fs::read_to_string(root.join("calls")).unwrap(), "0");
    assert!(!root.join("invalid-attempt/receipt.json").exists());
}

#[cfg(not(verus_keep_ghost))]
fn check_blocked_receipt(root: &Path, path: &str, out: std::process::Output, first: &str) {
    let target = root.join(path);
    assert!(target.is_dir());
    assert_eq!(fs::read_to_string(root.join("calls")).unwrap(), "1");
    let io = fs::write(target, []).unwrap_err();
    assert_eq!(
        String::from_utf8(out.stderr).unwrap(),
        format!("{first}\nreceipt.json: E_RELEASE_DELIVERY: {io}\n")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn delivery_select_binds_canonical_ids_and_the_first_error() {
    use chrono_host_release::delivery::select;
    let invalid = "E_RELEASE_DELIVERY: invalid run, attempt or artifact identity";
    let rejected = "E_RELEASE_DELIVERY: current dependency cannot select package";
    let max = "18446744073709551615";
    let overflow = "18446744073709551616";
    let absent = json!({});
    for (run, limit) in [("+42", "2"), ("42", "02"), (overflow, "1"), ("1", "0")] {
        assert_eq!(
            select("package", &absent, run, limit).err().as_deref(),
            Some(invalid)
        );
    }
    let selected = |status: &str, outputs: Value| {
        select(
            "package",
            &json!({"package":{"result":status,"outputs":outputs}}),
            max,
            "2",
        )
    };
    for (fields, missing) in [
        (json!({}), "artifact_id"),
        (json!({"artifact_id":"bad"}), "run_id"),
        (json!({"artifact_id":"bad","run_id":"other"}), "attempt"),
    ] {
        assert_eq!(
            selected("failure", fields).err(),
            Some(format!("E_RELEASE_DELIVERY: missing {missing}"))
        );
    }
    for (run, attempt, artifact, expected) in [
        (max, "1", "+8", invalid),
        (max, "1", overflow, invalid),
        (max, "+1", "8", invalid),
        (max, overflow, "8", invalid),
        (max, "3", "+8", rejected),
        ("01", "+1", "+8", rejected),
    ] {
        let fields = json!({"artifact_id":artifact,"run_id":run,"attempt":attempt});
        assert_eq!(
            selected("success", fields.clone()).err().as_deref(),
            Some(expected),
            "{run}/{attempt}/{artifact}"
        );
        assert_eq!(selected("failure", fields).err().as_deref(), Some(rejected));
    }
    for attempt in ["1", "2"] {
        let fields = json!({"artifact_id":max,"run_id":max,"attempt":attempt});
        let row = selected("success", fields).unwrap();
        assert_eq!(row.job, "package");
        assert_eq!(row.run_id, max);
        assert_eq!(row.attempt, attempt);
        assert_eq!(row.artifact_id, max);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn install_checks_the_selected_publication_before_the_frontend() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let methods = recipe_files(&root, release_inputs());
    for tool in ["chrono-judge-registration", "git"] {
        mock(&root, tool);
    }
    let config = json!({"schema":"chrono-release-delivery/v1",
        "publication":{"repository":"x/y","workflow_id":87,"workflow_path":".github/workflows/check.yml",
            "branch":"dev","stable_branch":"main"},
        "packages":{},"frontend":"cli","tools":{"git":"git"},"curl":"curl",
        "installation":{"publisher":"publish","directory":"publication","shell":"sh"}});
    fs::write(root.join("config"), config.to_string()).unwrap();
    fs::create_dir(root.join("publication")).unwrap();
    let lineage = "E_RELEASE_DELIVERY: selected publication lineage differs";
    let rejected = "E_RELEASE_DELIVERY: current dependency cannot select publish";
    let invalid = "E_RELEASE_DELIVERY: invalid run, attempt or artifact identity";
    for (fault, count, expected) in [
        ("blocked", 1, "E_RELEASE_DELIVERY: original git exited 37"),
        ("head", 1, "E_RELEASE_DELIVERY: original git exited 37"),
        ("tree", 2, "E_RELEASE_DELIVERY: original git exited 38"),
        ("status", 3, "E_RELEASE_DELIVERY: original git exited 39"),
        (
            "newline",
            3,
            "E_RELEASE_DELIVERY: delivery requires fixed clean source",
        ),
        ("failed", 3, rejected),
        ("other", 3, rejected),
        ("future", 3, rejected),
        ("attempt", 3, invalid),
        ("artifact", 3, invalid),
        ("plus-artifact", 3, invalid),
        ("overflow-before-row", 3, invalid),
        ("wrong-kind", 3, lineage),
        ("wrong-job", 3, lineage),
        ("wrong-run", 3, lineage),
        ("other-attempt", 3, lineage),
        ("noncanonical", 3, lineage),
        ("earlier", 3, "unknown installation frontend"),
    ] {
        let git = |args: &[&str], stdout: &str, stage: &str, exit: i32| json!({"program":"git","args":args,"stdout":stdout,"stderr":"","exit":if stage==fault {exit} else {0}});
        let calls = [
            git(
                &["rev-parse", "HEAD"],
                &format!(" {}\n", "a".repeat(40)),
                "head",
                37,
            ),
            git(
                &["rev-parse", "HEAD^{tree}"],
                &format!("{}\r\n", "b".repeat(40)),
                "tree",
                38,
            ),
            git(
                &["status", "--porcelain", "--untracked-files=normal"],
                if fault == "newline" { "\n" } else { "" },
                "status",
                39,
            ),
        ];
        let mut script = json!({"job":"install","units":calls});
        if fault == "blocked" {
            script["units"][0]["exit"] = json!(37);
            script["units"][0]["block_receipt"] = json!("blocked/report/receipt.json");
        }
        script[json!(["execution-methods"]).to_string()] =
            json!({"stdin":{},"stdout":methods.to_string(),"stderr":"","exit":0});
        fs::write(root.join("mock.json"), script.to_string()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let mut needs = json!({"publish":{"result":"success","outputs":{"run_id":"42","attempt":"1","artifact_id":"8"}}});
        let mut receipt =
            json!({"lineage":{"kind":"github","job":"publish","run_id":"42","attempt":"1"}});
        match fault {
            "failed" | "other" => {
                if fault == "failed" {
                    needs["publish"]["result"] = json!("failure");
                } else {
                    needs["publish"]["outputs"]["run_id"] = json!("43");
                }
                needs["publish"]["outputs"]["attempt"] = json!("bad");
            }
            "future" => needs["publish"]["outputs"]["attempt"] = json!("3"),
            "attempt" => needs["publish"]["outputs"]["attempt"] = json!("01"),
            "artifact" => needs["publish"]["outputs"]["artifact_id"] = json!("0"),
            "plus-artifact" => needs["publish"]["outputs"]["artifact_id"] = json!("+8"),
            "overflow-before-row" => needs = json!({}),
            "wrong-kind" => receipt["lineage"]["kind"] = json!("local"),
            "wrong-job" => receipt["lineage"]["job"] = json!("install"),
            "wrong-run" => receipt["lineage"]["run_id"] = json!("43"),
            "other-attempt" => receipt["lineage"]["attempt"] = json!("2"),
            "noncanonical" => receipt["lineage"]["attempt"] = json!("01"),
            _ => {}
        }
        fs::write(root.join("publication/receipt.json"), receipt.to_string()).unwrap();
        let out = run_cli(
            &root,
            ".",
            &[fault, "--install", "config", "absent"],
            b"",
            &[
                ("CHRONO_RELEASE_RUN", "42"),
                (
                    "CHRONO_RELEASE_ATTEMPT",
                    if fault == "overflow-before-row" {
                        "18446744073709551616"
                    } else {
                        "2"
                    },
                ),
                ("CHRONO_RELEASE_JOB", "install"),
                ("CHRONO_RELEASE_CHANNEL", "build"),
                ("CHRONO_RELEASE_DEPENDENCIES", &needs.to_string()),
            ],
        );
        assert_eq!(out.status.code(), Some(2), "{fault}: {out:?}");
        if fault == "blocked" {
            check_blocked_receipt(&root, "blocked/report/receipt.json", out, expected);
            continue;
        }
        assert_eq!(
            String::from_utf8(out.stderr).unwrap(),
            format!("{expected}\n"),
            "{fault}"
        );
        let record: Value = serde_json::from_slice(
            &fs::read(root.join(fault).join("report/receipt.json")).unwrap(),
        )
        .unwrap();
        assert_eq!(record["status"], "failed");
        assert_eq!(record["failure"], expected);
        assert!(record.get("result").is_none());
        assert_eq!(record["processes"].as_array().unwrap().len(), count);
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            count.to_string()
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recipe_cli_routes_exact_shapes_and_keeps_the_original_input_error() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let command = "template-next-version-v1";
    let host = root.join(command);
    fs::create_dir(&host).unwrap();
    // With a second word the template command is a host path, not a stdin request.
    let request = br#"{"floor":"0.1.2","latest":"0.1.11"}"#;
    let methods = recipe_files(&host, release_inputs());
    mock(root, "chrono-judge-registration");
    replies(
        &host,
        &[(
            &["execution-methods"],
            json!({"stdin":{},"exit":0,
        "stdout":methods.to_string(),"stderr":""}),
        )],
    );
    let config = json!({"schema":"unknown","publication":{"repository":"x/y","workflow_id":0,
        "workflow_path":".github/workflows/check.yml","branch":"dev","stable_branch":"main"},
        "packages":{},"frontend":"cli","tools":{},"curl":"curl",
        "installation":{"publisher":"p","directory":"bin","shell":"sh"}});
    fs::write(host.join("config"), config.to_string()).unwrap();
    fs::create_dir(root.join("exists")).unwrap();
    for (args, expected) in [
        (
            &["exists"][..],
            "E_RELEASE_LOCAL: release output already exists",
        ),
        (
            &["out", "--unit", "other job"],
            "E_RELEASE_RECIPE: unknown explicit release unit: other job",
        ),
        (
            &["out", "--collect"],
            "E_RELEASE_RECIPE: missing tool binding: git",
        ),
        (
            &["out", "--export-frontend"],
            "E_RELEASE_FRONTEND: missing CHRONO_RELEASE_RUN",
        ),
        (
            &["out", "--select-preview", "config", "collection"],
            "E_RELEASE_PUBLICATION: invalid repository or landing workflow declaration",
        ),
        (
            &["out", "--install", "config", "native"],
            "E_RELEASE_DELIVERY: unknown installation delivery configuration",
        ),
        (
            &["delivery", "--deliver", "config"],
            "E_RELEASE_DELIVERY: missing CHRONO_RELEASE_RUN",
        ),
    ] {
        let out = cli(root, command, args, request);
        assert_eq!(out.status.code(), Some(2), "{args:?}: {out:?}");
        assert!(out.stdout.is_empty() && !root.join("out").exists());
        assert_eq!(
            String::from_utf8(out.stderr).unwrap(),
            format!("{expected}\n"),
            "{args:?}"
        );
    }
    let mut config = config;
    let path = ".github/workflows/sub/../check.yml";
    config["publication"]["workflow_path"] = json!(path);
    for (id, message) in [
        (
            0,
            "E_RELEASE_PUBLICATION: invalid repository or landing workflow declaration",
        ),
        (
            1,
            "invalid relative path: \".github/workflows/sub/../check.yml\"",
        ),
    ] {
        config["publication"]["workflow_id"] = json!(id);
        fs::write(host.join("config"), config.to_string()).unwrap();
        let out = cli(
            root,
            command,
            &["out", "--select-preview", "config", "absent-collection"],
            request,
        );
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert_eq!(out.stderr, format!("{message}\n").as_bytes());
        assert!(out.stdout.is_empty() && !root.join("out").exists());
    }
    assert!(root.join("delivery").is_dir());
    let plan = cli(
        root,
        command,
        &["out", "--plan-preview", "config", "request"],
        request,
    );
    assert_eq!(plan.status.code(), Some(2));
    assert!(plan.stdout.is_empty() && !root.join("out").exists());
    assert!(
        plan.stderr
            .starts_with(b"E_RELEASE_RECIPE: template-next-version-v1/request: "),
        "{plan:?}"
    );
    for args in [
        &["out", "--unit"][..],
        &["out", "--collect", "extra"],
        &["out", "--deliver", "config", "extra"],
        &["out", "--plan-preview", "config"],
        &["out", "--install", "config"],
        &["out", "--select-preview", "config"],
        &["out", "--export-frontend", "extra"],
    ] {
        let out = cli(root, command, args, request);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(out.stdout.is_empty() && out.stderr.starts_with(b"usage: chrono-host-release "));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_cli_selects_tag_destination_after_git_admission() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let destination = root.join("job outputs");
    mock(root, "git");
    let sha = "a".repeat(40);
    let head = json!({"program":"git","args":["rev-parse","HEAD"],"stdout":format!("{sha}\n")});
    let main =
        json!({"program":"git","args":["rev-parse","refs/remotes/origin/main"],"stdout":sha});
    let dev = json!({"program":"git","args":["merge-base","--is-ancestor",sha,"refs/remotes/origin/dev"],"stdout":""});
    let failure = json!({"program":"git","args":["rev-parse","HEAD"],"exit":37,"stdout":sha,"stderr":"probe failed\n"});
    for (args, calls, file, code, stdout, stderr, appended) in [
        (
            &["v1.2.3", "--github-output"][..],
            vec![&head, &main],
            true,
            0,
            "",
            "",
            "prerelease=false\n",
        ),
        (
            &["v1.2.3-rc.1", "--github-output"],
            vec![&head, &dev],
            true,
            0,
            "",
            "",
            "prerelease=true\n",
        ),
        (
            &["v1.2.3-rc.1", "--prerelease"],
            vec![&head, &dev],
            true,
            0,
            "true\n",
            "",
            "",
        ),
        (&["v1.2.3"], vec![&head, &main], true, 0, "", "", ""),
        (
            &["v1.2.3", "--github-output"],
            vec![&head, &main],
            false,
            2,
            "",
            "missing GITHUB_OUTPUT\n",
            "",
        ),
        (
            &["v1.2.3", "--github-output"],
            vec![&failure],
            false,
            2,
            "",
            "probe failed\ngit rev-parse HEAD exited 37\n",
            "",
        ),
        (
            &["not-a-tag", "--github-output"],
            vec![],
            true,
            2,
            "",
            "Unsupported release tag: not-a-tag\n",
            "",
        ),
    ] {
        fs::write(&destination, "previous=value\n").unwrap();
        fs::write(root.join("mock.json"), serde_json::to_vec(&calls).unwrap()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let vars = [("GITHUB_OUTPUT", destination.to_str().unwrap())];
        let out = run_cli(
            root,
            "check-pushed-tag",
            args,
            b"",
            if file { &vars } else { &[] },
        );
        assert_eq!(out.status.code(), Some(code), "{args:?}: {out:?}");
        assert_eq!(out.stdout, stdout.as_bytes(), "{args:?}");
        assert_eq!(out.stderr, stderr.as_bytes(), "{args:?}");
        assert_eq!(
            fs::read_to_string(&destination).unwrap(),
            format!("previous=value\n{appended}")
        );
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls.len().to_string()
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_cli_preserves_reserved_prefixes_and_rejects_incomplete_requests() {
    use std::{ffi::OsString, os::unix::ffi::OsStringExt, process::Command};
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let checkout = "checkout-dependency-landing";
    let component = "publish-component-action";
    for (command, args, code, error) in [
        (checkout, &[][..], 1, "missing CANDIDATE"),
        (
            checkout,
            &["--python-entry", "file with spaces"],
            1,
            "missing CANDIDATE",
        ),
        (
            checkout,
            &["--prepare", "source", "output"],
            1,
            "missing CANDIDATE",
        ),
        (checkout, &["--pin", "a", "b"], 1, "missing CANDIDATE"),
        (checkout, &["--bind"], 1, "missing CANDIDATE"),
        (checkout, &["--head"], 1, "missing CANDIDATE"),
        (
            "select-dependency-landing",
            &["--copier-diagnostic", "log"],
            1,
            "missing GITHUB_EVENT_NAME",
        ),
        (
            component,
            &["--copier-cli"],
            2,
            "missing Copier launcher path",
        ),
        (
            component,
            &["--copier-cli", "launcher"],
            2,
            "missing Copier terminal columns",
        ),
        (
            component,
            &["--copier-cli", "launcher", "NaN"],
            2,
            "missing Copier terminal columns",
        ),
        (
            "cleanup-created-assets",
            &["--copier-diagnostic", "log"],
            2,
            "unknown Copier release command",
        ),
        (
            "match-release-assets",
            &["extra"],
            2,
            "usage: chrono-host-release match-release-assets < inventory.json",
        ),
    ] {
        let out = cli(root, command, args, b"");
        assert_eq!(out.status.code(), Some(code), "{command} {args:?}: {out:?}");
        assert!(out.stdout.is_empty());
        assert_eq!(
            out.stderr,
            format!("{error}\n").as_bytes(),
            "{command} {args:?}"
        );
    }
    let help = cli(
        root,
        "recover-dependency-landing",
        &["--copier-diagnostic", "--help"],
        b"",
    );
    assert!(help.status.success() && help.stderr.is_empty());
    assert!(help.stdout.starts_with(b"usage: recover_landing.py "));
    assert!(!root.join("log").exists());
    for (flag, expected) in [
        (
            "--script",
            "expected build-template-binary --script LAUNCHER MANIFEST BINARY PLATFORM DESTINATION",
        ),
        ("--scripts", "non UTF-8 release argument"),
    ] {
        let out = Command::new(std::env::var_os("CHRONO_HOST_RELEASE_TEST_EXE").unwrap())
            .env_clear()
            .env("PATH", root)
            .current_dir(root)
            .args(["build-template-binary", flag])
            .arg(OsString::from_vec(vec![0xff]))
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
        assert_eq!(out.stderr, format!("{expected}\n").as_bytes());
    }
}

#[cfg(not(verus_keep_ghost))]
fn install_cli(root: &Path, args: &[&str], input: &[u8]) -> std::process::Output {
    cli(root, "resolve-install-v1", args, input)
}

#[cfg(not(verus_keep_ghost))]
fn cli(root: &Path, command: &str, args: &[&str], input: &[u8]) -> std::process::Output {
    run_cli(root, command, args, input, &[("GH_TOKEN", "example")])
}

#[cfg(not(verus_keep_ghost))]
fn run_cli(
    root: &Path,
    command: &str,
    args: &[&str],
    input: &[u8],
    vars: &[(&str, &str)],
) -> std::process::Output {
    use std::{
        io::{Seek, Write},
        process::{Command, Stdio},
    };
    // Argument-only routes can exit without reading stdin. Make all input
    // available before launch, even if the child finishes before spawn returns.
    let stdin = if input.is_empty() {
        Stdio::null()
    } else {
        let mut file = tempfile::tempfile_in(root).unwrap();
        file.write_all(input).unwrap();
        file.rewind().unwrap();
        Stdio::from(file)
    };
    Command::new(std::env::var_os("CHRONO_HOST_RELEASE_TEST_EXE").unwrap())
        .env_clear()
        .env("TMPDIR", std::env::temp_dir())
        .env("PATH", root)
        .envs(vars.iter().copied())
        .current_dir(root)
        .arg(command)
        .args(args)
        .stdin(stdin)
        .output()
        .unwrap()
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn install_cli_preserves_transport_status_and_publishes_only_complete_pages() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    mock(root, "curl");
    let args = ["--download-pages", "x/y", "pages here"];
    let pages = root.join(args[2]);
    fs::write(root.join("mock.json"), br#"{"exit":23}"#).unwrap();
    let failed = install_cli(root, &args, b"");
    assert_eq!(failed.status.code(), Some(23), "{failed:?}");
    assert!(failed.stdout.is_empty() && !pages.exists());
    assert_eq!(
        failed.stderr,
        b"transfer failed\nFailed to read releases for x/y (page 1).\n"
    );
    fs::write(root.join("mock.json"), br#"{"exit":0}"#).unwrap();
    let done = install_cli(root, &args, b"");
    assert_eq!(done.status.code(), Some(0), "{done:?}");
    assert!(done.stdout.is_empty() && done.stderr.is_empty());
    assert_eq!(
        fs::read(pages.join("00000000000000000001.json")).unwrap(),
        b"[]"
    );
    let headers = "pages here/00000000000000000001.headers";
    let state = install_cli(root, &["--page-state", headers], b"");
    assert_eq!(state.status.code(), Some(0));
    assert_eq!(state.stdout, b"done\n");
    assert!(state.stderr.is_empty());
    let conflict = install_cli(root, &args, b"");
    assert_eq!(conflict.status.code(), Some(2));
    assert!(conflict.stdout.is_empty());
    assert_eq!(
        conflict.stderr,
        b"page directory already exists: pages here\n"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn install_cli_page_state_uses_the_named_final_response_and_rejects_truncation() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let file = "input headers";
    let args = ["--page-state", file];
    let header = "HTTP/1.1 100 Continue\r\n\r\nHTTP/2 200\r\nLink: <page2>; rel=\"next\"\r\n";
    fs::write(root.join(file), header).unwrap();
    let short = install_cli(root, &args, b"");
    assert_eq!(short.status.code(), Some(2));
    assert!(short.stdout.is_empty());
    assert_eq!(short.stderr, b"incomplete GitHub response headers\n");

    fs::write(root.join(file), format!("{header}\r\n")).unwrap();
    let next = install_cli(root, &args, b"");
    assert_eq!(next.status.code(), Some(0), "{next:?}");
    assert_eq!(next.stdout, b"next\n");
    assert!(next.stderr.is_empty());
    let extra = install_cli(root, &["--page-state", file, "unexpected"], b"");
    assert_eq!(extra.status.code(), Some(2));
    assert!(extra.stdout.is_empty() && extra.stderr.starts_with(b"usage: chrono-host-release "));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn install_cli_stdin_returns_one_json_line_with_platform_identity() {
    let tmp = tempfile::tempdir().unwrap();
    let digest = format!("sha256:{}", "f".repeat(64));
    let prefix = "https://github.com/x/y/releases/download/v1.0.0";
    let assets = ["one", "two"].map(|name| {
        json!({"name":name,"state":"uploaded",
        "browser_download_url":format!("{prefix}/{name}"),"digest":digest})
    });
    let request = json!({"repository":"x/y","selector":"stable",
        "assets":{"linux-x64":"one","macos-arm64":"two"},
        "releases":[{"tag_name":"v1.0.0","draft":false,"prerelease":false,
            "published_at":"2026-02-10","assets":assets}]});
    let out = install_cli(tmp.path(), &[], request.to_string().as_bytes());
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert!(out.stderr.is_empty());
    let line = out.stdout.strip_suffix(b"\n").expect("one complete line");
    assert!(!line.contains(&b'\n'));
    assert_eq!(
        serde_json::from_slice::<Value>(line).unwrap(),
        json!({
        "tag":"v1.0.0","version":"1.0.0","platforms":{
            "linux-x64":{"url":format!("{prefix}/one"),"checksum":digest},
            "macos-arm64":{"url":format!("{prefix}/two"),"checksum":digest}}})
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn install_cli_uses_one_selected_row_and_reports_the_first_platform_error() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let viable = |tag| {
        let assets = [("linux-bin", "a"), ("mac-bin", "b")].map(|(name, hex)| json!({
            "name":name, "state":"uploaded", "digest":format!("sha256:{}", hex.repeat(64)),
            "browser_download_url":format!("https://github.com/x/y/releases/download/{tag}/{name}")
        }));
        json!({"tag_name":tag, "published_at":"2026-02-10", "draft":false,
            "prerelease":false, "assets":assets})
    };
    let request = |selector, chosen: Value| {
        json!({"repository":"x/y", "selector":selector,
            "assets":{"linux-x64":"linux-bin","macos-arm64":"mac-bin"},
            "releases":[viable("v3.0.0+"), viable("v1.0.0"), chosen]})
    };
    let tag = "v2.0.0+valid.01";
    let chosen = viable(tag);
    let good = install_cli(
        root,
        &[],
        request("stable", chosen.clone()).to_string().as_bytes(),
    );
    assert_eq!(good.status.code(), Some(0), "{good:?}");
    assert!(good.stderr.is_empty());
    assert_eq!(
        serde_json::from_slice::<Value>(&good.stdout).unwrap(),
        json!({
            "tag":tag, "version":"2.0.0+valid.01",
            "platforms":{
                "linux-x64":{"url":format!("https://github.com/x/y/releases/download/{tag}/linux-bin"),
                    "checksum":format!("sha256:{}", "a".repeat(64))},
                "macos-arm64":{"url":format!("https://github.com/x/y/releases/download/{tag}/mac-bin"),
                    "checksum":format!("sha256:{}", "b".repeat(64))}
            }
        })
    );
    let exact = install_cli(
        root,
        &[],
        request("v3.0.0+", chosen.clone()).to_string().as_bytes(),
    );
    assert_eq!(exact.status.code(), Some(0), "{exact:?}");
    assert_eq!(
        serde_json::from_slice::<Value>(&exact.stdout).unwrap()["tag"],
        "v3.0.0+"
    );
    for (linux, expected) in [
        (false, "missing download URL for linux-bin"),
        (true, "missing SHA-256 for mac-bin"),
    ] {
        let mut bad = chosen.clone();
        bad["assets"][1]["digest"] = Value::Null;
        if !linux {
            bad["assets"][0]["browser_download_url"] = Value::Null;
        }
        let bad = install_cli(root, &[], request("stable", bad).to_string().as_bytes());
        assert_eq!(bad.status.code(), Some(2));
        assert!(bad.stdout.is_empty());
        assert_eq!(bad.stderr, format!("{tag}: {expected}\n").as_bytes());
    }
    let mut absent = chosen;
    absent["assets"] = Value::Null;
    let no_assets = install_cli(root, &[], request("stable", absent).to_string().as_bytes());
    assert_eq!(no_assets.status.code(), Some(2));
    assert!(no_assets.stdout.is_empty());
    assert_eq!(no_assets.stderr, b"missing release assets array\n");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn install_page_file_decode_reports_the_original_first_error() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let args = [
        "--mise-tool",
        "tool",
        "x/y",
        "stable",
        "linux",
        "mac",
        "first.json",
        "absent.json",
    ];
    for (bytes, expected) in [
        (
            br#"{"name":1,"name":2}"#.as_slice(),
            "duplicate JSON member name at line 1 column ",
        ),
        (b"[?".as_slice(), "expected value at line 1 column 2\n"),
        (b"{}".as_slice(), "invalid type: map, expected a sequence\n"),
    ] {
        fs::write(root.join("first.json"), bytes).unwrap();
        let failed = install_cli(root, &args, b"");
        assert_eq!(failed.status.code(), Some(2), "{failed:?}");
        assert!(failed.stdout.is_empty());
        let stderr = String::from_utf8(failed.stderr).unwrap();
        if expected.ends_with('\n') {
            assert_eq!(stderr, expected);
        } else {
            let column = stderr
                .strip_prefix(expected)
                .unwrap()
                .strip_suffix('\n')
                .unwrap();
            assert!(column.parse::<u32>().unwrap() > 0);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn install_download_uses_only_eligible_login_stdout_and_preserves_curl_streams() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    mock(root, "gh");
    mock(root, "curl");
    let cases = [
        (0, "synthetic-login\r\n", 23, None, true),
        (0, "synthetic-login\n", 134, None, true),
        (1, "ignored\n", 0, None, true),
        (3, "ignored\n", 0, Some("gh auth token failed\n"), true),
        (
            0,
            "synthetic-login\n\n",
            0,
            Some("invalid GitHub authentication header\n"),
            true,
        ),
        (
            0,
            "synthetic-login\n",
            0,
            Some("invalid GitHub authentication header\n"),
            false,
        ),
    ];
    for (index, (login_status, stdout, curl, error, call_login)) in cases.into_iter().enumerate() {
        let dir = format!("pages-{index}");
        let login_called = root.join("login-called");
        let curl_called = root.join("curl-called");
        for marker in [&login_called, &curl_called] {
            if marker.exists() {
                fs::remove_file(marker).unwrap();
            }
        }
        let mock_data = json!({
            "install_login":{"status":login_status,"stdout":stdout,"stderr":"synthetic diagnostic\n"},
            "anonymous":login_status == 1, "exit":curl, "curl_abort":curl == 134,
            "authorization":"Authorization: Bearer synthetic-login\n", "curl_stdout":"curl stdout\n"
        });
        fs::write(root.join("mock.json"), mock_data.to_string()).unwrap();
        let mut environment = vec![
            ("GH_HOST", "unrelated.example.invalid"),
            ("TMPDIR", root.to_str().unwrap()),
        ];
        if !call_login {
            environment.extend([
                ("GITHUB_TOKEN", "invalid\nvalue"),
                ("GH_TOKEN", "later-explicit"),
            ]);
        }
        let out = run_cli(
            root,
            "resolve-install-v1",
            &["--download-pages", "x/y", &dir],
            b"",
            &environment,
        );
        assert_eq!(login_called.exists(), call_login);
        assert_eq!(curl_called.exists(), error.is_none());
        assert_eq!(
            out.status.code(),
            Some(if error.is_some() { 2 } else { curl }),
            "{out:?}"
        );
        if let Some(error) = error {
            assert_eq!(out.stderr, error.as_bytes());
            assert!(out.stdout.is_empty());
        } else if curl != 0 {
            assert_eq!(
                out.stderr,
                b"transfer failed\nFailed to read releases for x/y (page 1).\n"
            );
            assert_eq!(out.stdout, b"curl stdout\n");
        } else {
            assert!(out.stderr.is_empty() && out.stdout.is_empty());
            assert_eq!(
                fs::read(root.join(&dir).join("00000000000000000001.json")).unwrap(),
                b"[]"
            );
        }
        assert_eq!(root.join(dir).exists(), error.is_none() && curl == 0);
    }
}

#[test]
fn downloaded_install_pages_feed_the_existing_release_resolver() {
    use chrono_host_release::template_run::resolve_mise_tool;
    let tmp = tempfile::tempdir().unwrap();
    let checksum = format!("sha256:{}", "f".repeat(64));
    let tag = "v5.4.3-beta.2";
    let prefix = format!("https://github.com/x/y/releases/download/{tag}");
    let assets = ["one","two"].map(|asset| json!({"name":asset,"browser_download_url":format!("{prefix}/{asset}"),"state":"uploaded","digest":checksum}));
    let raw = json!([{"tag_name":tag,"draft":false,"prerelease":true,"published_at":"2026-02-10","assets":assets}]);
    let original = tmp.path().join("original.json");
    fs::write(&original, serde_json::to_vec(&raw).unwrap()).unwrap();
    let actual = resolve_mise_tool(
        "tool",
        "x/y",
        "preview",
        "one",
        "two",
        &[original.to_str().unwrap().to_owned()],
    )
    .unwrap();
    // A short page can have a next link, and a full page can be the last.
    // Selection must consume the same original rows in either case.
    for count in [0usize, 100] {
        let directory = tmp.path().join(format!("series-{count}"));
        let mut n = 0;
        let mut final_page = raw.as_array().unwrap().clone();
        final_page.extend((1..100).map(|_| json!({"draft":true})));
        let status = chrono_host_release::template_run::download_install_pages(
            "x/y",
            &directory,
            || Ok(None),
            |command, _| {
                let args: Vec<_> = command.get_args().collect();
                let headers = args.iter().position(|a| a == &"-D").unwrap() + 1;
                let body = args.iter().position(|a| a == &"-o").unwrap() + 1;
                n += 1;
                let (links, rows) = if n == 1 {
                    (
                        "Link: <url>; rel=\"next\"\n",
                        vec![json!({"draft":true}); count],
                    )
                } else {
                    ("", final_page.clone())
                };
                std::fs::write(args[headers], format!("HTTP/2 200\n{links}\n")).unwrap();
                std::fs::write(args[body], serde_json::to_vec(&rows).unwrap()).unwrap();
                Ok(0)
            },
        )
        .unwrap();
        assert_eq!((status, n), (0, 2));
        let downloaded = [1, 2].map(|i| {
            directory
                .join(format!("{i:020}.json"))
                .to_str()
                .unwrap()
                .to_owned()
        });
        assert_eq!(
            resolve_mise_tool("tool", "x/y", "preview", "one", "two", &downloaded).unwrap(),
            actual
        );
        assert!(resolve_mise_tool("tool", "x/y", "stable", "one", "two", &downloaded).is_err());
    }
}

#[test]
fn install_page_errors_distinguish_access_from_rate_limits() {
    use chrono_host_release::template_run::install_page_error;
    let denied = Some("GitHub API access denied.");
    let limited = Some("GitHub API rate limit reached.");
    assert_eq!(install_page_error("HTTP/2 401\n\n"), denied);
    assert_eq!(install_page_error("HTTP/2 403\n\n"), denied);
    assert_eq!(install_page_error("HTTP/2 429\n\n"), limited);
    assert_eq!(
        install_page_error("HTTP/2 403\nX-RateLimit-Remaining: 0\n\n"),
        limited
    );
    assert_eq!(
        install_page_error("HTTP/2 200\nX-RateLimit-Remaining: 0\n\nHTTP/2 403\n\n"),
        denied
    );
    assert_eq!(install_page_error("HTTP/2 500\n\n"), None);
    assert_eq!(install_page_error(""), None);
    assert_eq!(
        install_page_error(
            "HTTP/2 403\r\nX-RateLimit-Remaining: 0\r\nx-ratelimit-remaining: 9\r\n\r\n"
        ),
        limited
    );
    assert_eq!(
        install_page_error("HTTP/2 403\nx-ratelimit-remaining: 9\nX-RateLimit-Remaining: 0\n\n"),
        denied
    );
    assert_eq!(install_page_error("HTTP/2 403\n \n\n"), None);
}

#[test]
fn install_page_credentials_prefer_explicit_tokens_then_github_login() {
    use chrono_host_release::template_run::install_page_token;
    use std::os::unix::process::ExitStatusExt;
    use std::process::{ExitStatus, Output};

    for (github, gh, expected) in [
        (Some("ci"), Some("cli"), "ci"),
        (Some(""), Some("cli"), "cli"),
        (None, Some("cli"), "cli"),
    ] {
        let token = install_page_token(
            |key| match key {
                "GITHUB_TOKEN" => github.map(Into::into),
                "GH_TOKEN" => gh.map(Into::into),
                _ => panic!("unexpected variable"),
            },
            |_| panic!("explicit credentials take precedence"),
        )
        .unwrap();
        assert_eq!(token.as_deref(), Some(expected));
    }

    let reply = |code, value: &[u8]| Output {
        status: ExitStatus::from_raw(code << 8),
        stdout: value.to_vec(),
        stderr: b"private details".to_vec(),
    };
    let token = install_page_token(
        |_| None,
        |cmd| {
            assert_eq!(cmd.get_program(), "gh");
            assert_eq!(
                cmd.get_args().collect::<Vec<_>>(),
                ["auth", "token", "--hostname", "github.com"]
            );
            Ok(reply(0, b"login\r\n"))
        },
    )
    .unwrap();
    assert_eq!(token.as_deref(), Some("login"));
    for missing in [
        Err(std::io::ErrorKind::NotFound.into()),
        Ok(reply(1, b"ignored")),
    ] {
        assert_eq!(install_page_token(|_| None, |_| missing).unwrap(), None);
    }
    for malformed in [b"private\nextra".as_slice(), b"private\xff", b"\n"] {
        let error = install_page_token(|_| None, |_| Ok(reply(0, malformed))).unwrap_err();
        assert!(!error.contains("private"));
    }
    assert!(install_page_token(|_| Some("private\rheader".into()), |_| panic!()).is_err());
    assert!(
        install_page_token(
            |_| None,
            |_| Err(std::io::ErrorKind::PermissionDenied.into())
        )
        .is_err()
    );
    assert_eq!(
        install_page_token(|_| None, |_| Ok(reply(2, b"private"))).unwrap_err(),
        "gh auth token failed"
    );
}

#[test]
fn install_page_series_publishes_numbered_pages_only_after_the_final_response() {
    use chrono_host_release::template_run::download_install_pages;
    use std::{ffi::OsStr, fs, path::Path};

    let temp = tempfile::tempdir().unwrap();
    let series = temp.path().join("pages");
    let mut seen = 0;
    let status = download_install_pages(
        "sample/tool",
        &series,
        || Ok(Some("example".into())),
        |command, input| {
            seen += 1;
            assert!(!series.exists());
            assert_eq!(command.get_program(), "curl");
            for key in ["GITHUB_TOKEN", "GH_TOKEN"] {
                assert!(
                    command
                        .get_envs()
                        .any(|(name, val)| name == key && val.is_none())
                );
            }
            let args: Vec<_> = command.get_args().collect();
            assert_eq!(
                &args[..8],
                [
                    "--disable",
                    "--proto",
                    "=https",
                    "--fail",
                    "--silent",
                    "--show-error",
                    "-H",
                    "@-"
                ]
            );
            assert_eq!(args[8], "-D");
            assert_eq!(args[10], "-o");
            assert_eq!(args.len(), 13);
            assert_eq!(
                args[12],
                OsStr::new(&format!(
                    "https://api.github.com/repos/sample/tool/releases?per_page=100&page={seen}"
                ))
            );
            assert_eq!(input, b"Authorization: Bearer example\n");
            let stem = format!("{seen:020}");
            assert_eq!(
                Path::new(args[9]).file_name().unwrap(),
                format!("{stem}.headers").as_str()
            );
            assert_eq!(
                Path::new(args[11]).file_name().unwrap(),
                format!("{stem}.json").as_str()
            );
            let headers = if seen == 1 {
                "HTTP/2 200\r\nLink: <url>; rel=\"next\"\r\n\r\n"
            } else {
                "HTTP/2 200\r\n\r\n"
            };
            fs::write(args[9], headers).unwrap();
            fs::write(args[11], format!("[{seen}]")).unwrap();
            Ok(0)
        },
    )
    .unwrap();
    assert_eq!((status, seen), (0, 2));
    for i in 1..=seen {
        assert_eq!(
            fs::read_to_string(series.join(format!("{i:020}.json"))).unwrap(),
            format!("[{i}]")
        );
        assert!(series.join(format!("{i:020}.headers")).is_file());
    }
    assert!(
        download_install_pages(
            "sample/tool",
            &series,
            || panic!("already exists"),
            |_, _| panic!("already exists")
        )
        .is_err()
    );
}

#[test]
fn incomplete_install_page_series_keeps_the_original_failure() {
    use chrono_host_release::template_run::download_install_pages;
    use std::fs;

    let temp = tempfile::tempdir().unwrap();
    let series = temp.path().join("pages");
    for fault in ["http", "headers"] {
        let mut page = 0;
        let result = download_install_pages(
            "sample/tool",
            &series,
            || Ok(None),
            |command, input| {
                page += 1;
                let args: Vec<_> = command.get_args().collect();
                assert!(input.is_empty());
                assert!(!args.iter().any(|a| a == &"-H"));
                let header = args.iter().position(|a| a == &"-D").unwrap() + 1;
                let body = args.iter().position(|a| a == &"-o").unwrap() + 1;
                if page == 1 {
                    fs::write(args[header], "HTTP/2 200\nLink: <url>; rel=\"next\"\n\n").unwrap();
                    fs::write(args[body], "[]").unwrap();
                    Ok(0)
                } else if fault == "http" {
                    Ok(22)
                } else {
                    fs::write(args[header], "HTTP/2 200\n").unwrap();
                    Ok(0)
                }
            },
        );
        assert_eq!(page, 2);
        if fault == "http" {
            assert_eq!(result, Ok(22));
        } else {
            assert_eq!(result, Err("incomplete GitHub response headers".into()));
        }
        assert_eq!(temp.path().read_dir().unwrap().count(), 0);
    }
    for repo in ["sample", "../tool", "sample/tool?x"] {
        assert!(
            download_install_pages(
                repo,
                &series,
                || panic!("invalid repository"),
                |_, _| panic!("invalid repository")
            )
            .is_err()
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn only_the_first_local_call_acquires_the_output_directory() {
    use chrono_host_release::local::create_output;
    let root = tempfile::tempdir().unwrap();
    let output = root.path().join("new/parent/attempt");
    let barrier = std::sync::Barrier::new(2);
    let (first, second) = std::thread::scope(|threads| {
        let contender = || {
            barrier.wait();
            create_output(&output)
        };
        let other = threads.spawn(contender);
        (contender(), other.join().unwrap())
    });
    let loser = match (first, second) {
        (Ok(()), Err(error)) | (Err(error), Ok(())) => error,
        _ => panic!("exactly one local caller must acquire the output"),
    };
    assert_eq!(loser, "E_RELEASE_LOCAL: release output already exists");
    let original = output.join("original");
    fs::write(&original, b"release original").unwrap();
    assert_eq!(create_output(&output).unwrap_err(), loser);
    assert_eq!(fs::read(&original).unwrap(), b"release original");
    let blocked = original.join("child/attempt");
    let cause = fs::create_dir_all(blocked.parent().unwrap()).unwrap_err();
    assert_eq!(
        create_output(&blocked).unwrap_err(),
        format!("E_RELEASE_LOCAL: {cause}")
    );
}

#[cfg(not(verus_keep_ghost))]
#[path = "proof_support/host-release/support/execution.rs"]
mod execution_fixture;

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_readback_binds_the_pin_catalog_and_downloaded_bytes() {
    use chrono_host_release::publication::verify_release_readback;

    let workspace = tempfile::tempdir().unwrap();
    let path = workspace.path().join("readback");
    let name = "report-index.candidate.json";
    let digest = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    let input = [
        name.to_owned(),
        digest.to_owned(),
        path.to_str().unwrap().to_owned(),
    ];
    let asset = json!({"id": 19, "name": name, "state": "uploaded", "size": 3,
                       "digest": format!("sha256:{digest}")});
    let check = |row: &Value| verify_release_readback(&input, row.to_string().as_bytes());
    fs::write(&path, b"abc").unwrap();
    assert_eq!(check(&asset).unwrap(), digest);

    for (key, wrong) in [
        ("name", json!("other")),
        ("state", json!("starter")),
        ("size", json!(4)),
        ("size", json!(-1)),
        ("digest", json!(format!("sha256:{}", "0".repeat(64)))),
        ("digest", json!(digest)),
    ] {
        let mut row = asset.clone();
        row[key] = wrong;
        assert!(check(&row).is_err(), "{key}");
    }
    assert!(check(&json!({})).is_err());
    assert!(verify_release_readback(&input, &b"{"[..]).is_err());
    let mut wrong_pin = input.clone();
    wrong_pin[1] = "0".repeat(64);
    assert!(verify_release_readback(&wrong_pin, asset.to_string().as_bytes()).is_err());

    for bytes in [b"abd".as_slice(), b"ab".as_slice()] {
        fs::write(&path, bytes).unwrap();
        assert!(check(&asset).is_err());
    }
    fs::remove_file(path).unwrap();
    assert!(check(&asset).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_inventory_compares_one_release_including_asset_lengths() {
    use chrono_host_release::publication::match_release_assets;
    use serde_json::json;

    let hash = "a".repeat(64);
    let pin = |name: &str| json!({"name":name, "size":2, "sha256":hash});
    let asset = |name: &str, state: &str, size: u64, digest: &str| json!({"name":name,"state":state,"size":size,"digest":format!("sha256:{digest}")});
    let good = asset("keep", "uploaded", 2, &hash);
    let expected = [
        "wrong-length",
        "keep",
        "wrong-digest",
        "interrupted",
        "missing",
    ]
    .map(pin);
    let request = json!({
        "expected": expected,
        "assets":[asset("wrong-length","uploaded",3,&hash), good.clone(),
            asset("wrong-digest","uploaded",2,&"b".repeat(64)), asset("interrupted","starter",2,&hash),
            asset("extra","uploaded",2,&hash)]
    });
    let run = |value: serde_json::Value| match_release_assets(value.to_string().as_bytes());
    assert_eq!(run(request).unwrap(), ["keep"]);
    assert!(
        run(json!({"expected":[pin("keep")],"assets":[]}))
            .unwrap()
            .is_empty()
    );
    assert!(run(json!({"expected":[],"assets":[good.clone(),good]})).is_err());
    assert!(run(json!({"expected":[pin("keep"),pin("keep")],"assets":[]})).is_err());
    assert!(run(json!({"expected":[{"name":"a","size":2,"sha256":"bad"}],"assets":[]})).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn updates_only_the_exact_public_release_page() {
    use std::process::Command;

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    mock(root, "gh");
    let get = [
        "api",
        "--method",
        "GET",
        "repos/example/host/releases/tags/pack-123",
    ];
    let patch = [
        "api",
        "--method",
        "PATCH",
        "repos/example/host/releases/73",
        "--input",
        "<input>",
    ];
    let title = "Verified pack · 01234567";
    let intro = "The verified pack.";
    let run = || {
        Command::new(std::env::var_os("CHRONO_HOST_RELEASE_TEST_EXE").unwrap())
            .args([
                "update-release-page",
                "example/host",
                "pack-123",
                title,
                intro,
            ])
            .current_dir(root)
            .env_clear()
            .env("TMPDIR", std::env::temp_dir())
            .env("PATH", root)
            .output()
            .unwrap()
    };
    let page = |name: &str, body: Value| {
        json!({
            "id":73,"tag_name":"pack-123","draft":false,"name":name,"body":body
        })
    };
    let unchanged = format!("original\r\n{intro}\u{2028}more\n");
    let fragment = format!("original {intro}\r\nlast\n");
    let prepend = format!("{intro}\n\n{fragment}");
    for (name, body, replacement, exit, stderr) in [
        (title, json!(unchanged), None, 0, ""),
        (
            "old",
            json!(unchanged),
            Some(unchanged.as_str()),
            0,
            "patched\n",
        ),
        (
            title,
            json!(fragment),
            Some(prepend.as_str()),
            0,
            "patched\n",
        ),
        ("old", Value::Null, Some(intro), 0, "patched\n"),
        ("old", json!(""), Some(intro), 23, "patch denied\n"),
    ] {
        let mut commands = vec![(
            get.as_slice(),
            json!({"stdout":page(name, body).to_string()}),
        )];
        if let Some(body) = replacement {
            commands.push((
                patch.as_slice(),
                json!({
                    "input":{"name":title,"body":body,"make_latest":"false"},
                    "stdout":"ignored PATCH response","stderr":stderr,"exit":exit,
                }),
            ));
        }
        replies(root, &commands);
        let out = run();
        assert_eq!(out.status.code(), Some(exit), "{out:?}");
        assert!(out.stdout.is_empty());
        assert_eq!(out.stderr, stderr.as_bytes());
    }
    for (field, value) in [
        ("tag_name", json!("pack-1234")),
        ("draft", json!(true)),
        ("draft", Value::Null),
        ("id", json!(0)),
    ] {
        let mut wrong = page("old", json!("original"));
        wrong[field] = value;
        replies(root, &[(&get, json!({"stdout":wrong.to_string()}))]);
        let out = run();
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("Expected a public release"));
    }
    replies(
        root,
        &[(
            &get,
            json!({"stdout":"","stderr":"lookup failed\n","exit":9}),
        )],
    );
    let out = run();
    assert_eq!(out.status.code(), Some(9));
    assert!(out.stdout.is_empty());
    assert_eq!(out.stderr, b"lookup failed\n");
}

#[cfg(not(verus_keep_ghost))]
mod landing_publication {
    use chrono_host_release::{
        identity::{Channel, Identity, VerifiedCi},
        publication::{Asset, Commands, Config, Reply, publish},
    };
    use serde_json::{Value, json};
    use std::collections::{BTreeMap, VecDeque};

    const SOURCE: &str = "0123456789abcdef0123456789abcdef01234567";
    const TAG: &str = "v1.2.3";
    const INVENTORY: &str = "repos/org/project/releases/47/assets?per_page=100";
    const PUBLIC: &str = "repos/org/project/releases/tags/v1.2.3";
    const REFERENCE: &str = "repos/org/project/git/ref/tags/v1.2.3";

    #[derive(Default)]
    struct Github {
        expected: VecDeque<(Vec<String>, Option<Value>, Result<Reply, String>)>,
        body: Option<Value>,
    }

    impl Commands for Github {
        fn body(&mut self, value: &Value) -> Result<String, String> {
            assert!(self.body.replace(value.clone()).is_none());
            Ok("request.json".into())
        }

        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            assert_eq!(program, "gh");
            let Some((argv, body, reply)) = self.expected.pop_front() else {
                panic!("unexpected command {args:?}");
            };
            assert_eq!(args, argv);
            assert_eq!(self.body.take(), body);
            reply
        }
    }

    fn asset(name: &str) -> Value {
        json!({"name":name,"state":"uploaded","size":7,"digest":format!("sha256:{}", "a".repeat(64))})
    }

    fn header(draft: bool, stable: bool) -> Value {
        json!({"id":47,"tag_name":TAG,"target_commitish":SOURCE,"prerelease":!stable,"draft":draft})
    }

    fn tag(oid: &str) -> Value {
        json!({"object":{"type":"commit","sha":oid}})
    }

    impl Github {
        fn api(
            &mut self,
            method: &str,
            endpoint: &str,
            body: Option<Value>,
            exit: i32,
            value: Value,
        ) {
            let mut args = vec!["api", "--method", method, endpoint];
            if body.is_some() {
                args.extend(["--input", "request.json"]);
            }
            self.expected.push_back((
                args.into_iter().map(String::from).collect(),
                body,
                Ok(Reply {
                    exit,
                    stdout: serde_json::to_vec(&value).unwrap(),
                }),
            ));
        }
        fn get(&mut self, endpoint: &str, value: Value) {
            self.api("GET", endpoint, None, 0, value);
        }
        fn upload(&mut self, path: &str, status: Result<i32, &str>) {
            let args = ["release", "upload", TAG, path, "--repo", "org/project"];
            self.expected.push_back((
                args.map(String::from).to_vec(),
                None,
                status
                    .map(|exit| Reply {
                        exit,
                        stdout: vec![],
                    })
                    .map_err(String::from),
            ));
        }
        fn ci(&mut self) {
            self.get("repos/org/project/actions/runs/81/attempts/2",
                json!({"id":81,"run_attempt":2,"workflow_id":11,"path":".github/workflows/check.yml",
                    "event":"push","head_branch":"dev","head_sha":SOURCE,"status":"completed",
                    "conclusion":"success","repository":{"full_name":"org/project"}}));
        }
        fn lookup(&mut self, release: Value) {
            self.lookup_reply(0, json!({"data":{"repository":{"release":release}}}));
        }
        fn lookup_reply(&mut self, exit: i32, reply: Value) {
            self.api("POST","graphql",Some(json!({
                "query":"query($owner:String!,$repo:String!,$tag:String!){repository(owner:$owner,name:$repo){release(tagName:$tag){databaseId}}}",
                "variables":{"owner":"org","repo":"project","tag":TAG}
            })),exit,reply);
        }
        fn resume(&mut self, draft: bool, rows: Value) {
            self.ci();
            self.lookup(json!({"databaseId":47}));
            self.get("repos/org/project/releases/47", header(draft, false));
            if draft {
                self.get(REFERENCE, tag(SOURCE));
            }
            self.get(INVENTORY, rows);
        }
        fn patch(&mut self, stable: bool, exit: i32) {
            self.api("PATCH","repos/org/project/releases/47",Some(json!({
                "draft":false, "make_latest":if stable {"true"} else {"false"},
                "body":format!("Source: {SOURCE}\nLanding CI: 81 attempt 2\nRelease run: https://github.com/org/project/actions/runs/99/attempts/3")
            })),exit,header(false,stable));
        }
        fn public(&mut self, stable: bool) {
            self.get(PUBLIC, header(false, stable));
            self.get(INVENTORY, json!([asset("c"), asset("a"), asset("b")]));
            self.get(REFERENCE, tag(SOURCE));
        }
        fn run(self, stable: bool) -> Result<Value, String> {
            self.run_with_ci(
                stable,
                Some(VerifiedCi {
                    run_id: 81,
                    attempt: 2,
                }),
            )
        }
        fn run_with_ci(
            mut self,
            stable: bool,
            verified_ci: Option<VerifiedCi>,
        ) -> Result<Value, String> {
            let config = Config {
                repository: "org/project".into(),
                workflow_id: 11,
                workflow_path: ".github/workflows/check.yml".into(),
                branch: "dev".into(),
                stable_branch: "main".into(),
            };
            let identity = Identity {
                channel: if stable {
                    Channel::Stable
                } else {
                    Channel::Preview
                },
                version: TAG.into(),
                source_commit: SOURCE.into(),
                source_tree: "b".repeat(40),
                verified_ci,
            };
            let assets = ["c", "a", "b"]
                .into_iter()
                .map(|name| {
                    (
                        name.to_owned(),
                        Asset {
                            path: format!("dist path/{name}"),
                            sha256: "a".repeat(64),
                            size: 7,
                        },
                    )
                })
                .collect::<BTreeMap<_, _>>();
            let result = publish(&config, &identity, &assets, 99, 3, &mut self);
            assert!(
                self.expected.is_empty() && self.body.is_none(),
                "unconsumed commands: {}, {result:?}",
                self.expected.len()
            );
            result
        }
    }

    #[test]
    fn publication_without_the_original_ci_identity_stops_before_github() {
        assert_eq!(
            Github::default().run_with_ci(false, None).unwrap_err(),
            "E_RELEASE_PUBLICATION: publication needs original CI identity",
        );
    }

    #[test]
    fn a_conflicting_release_header_stops_before_the_inventory_read() {
        for (field, value) in [
            ("target_commitish", json!("f".repeat(40))),
            ("tag_name", json!("v1.2.4")),
            ("prerelease", json!(false)),
            ("prerelease", Value::Null),
            ("draft", json!("false")),
        ] {
            let mut gh = Github::default();
            gh.ci();
            gh.lookup(json!({"databaseId":47}));
            let mut existing = header(false, false);
            existing[field] = value;
            gh.get("repos/org/project/releases/47", existing);
            assert_eq!(
                gh.run(false).unwrap_err(),
                "E_RELEASE_PUBLICATION: existing release has another source, tag or channel",
                "{field}"
            );
        }
    }

    #[test]
    fn public_readback_checks_the_header_before_the_id() {
        for (field, value, reason) in [
            ("id", json!(0), "missing release ID"),
            ("id", json!("47"), "missing release ID"),
            ("id", Value::Null, "missing release ID"),
            (
                "draft",
                Value::Null,
                "existing release has another source, tag or channel",
            ),
            (
                "prerelease",
                json!(false),
                "existing release has another source, tag or channel",
            ),
        ] {
            let mut gh = Github::default();
            gh.resume(false, json!([asset("a"), asset("b"), asset("c")]));
            let mut observed = header(false, false);
            observed.as_object_mut().unwrap().remove("id");
            observed[field] = value;
            gh.get(PUBLIC, observed);
            assert_eq!(
                gh.run(false).unwrap_err(),
                format!("E_RELEASE_PUBLICATION: {reason}")
            );
        }
    }

    #[test]
    fn pending_tag_rejects_partial_answers_before_reading_or_creating_a_release() {
        let errors = "GitHub reported errors looking up the release";
        let invalid = "invalid release database ID";
        for (exit, reply, reason) in [
            (0, json!({"errors":null}), errors),
            (
                0,
                json!({"errors":[],"data":{"repository":{"release":null}}}),
                errors,
            ),
            (
                0,
                json!({"errors":[{}],"data":{"repository":{"release":{"databaseId":47}}}}),
                errors,
            ),
            (
                17,
                json!({"errors":[{}]}),
                "original GitHub API exited 17: graphql",
            ),
            (
                0,
                json!({"data":{"repository":{}}}),
                "incomplete release lookup",
            ),
            (0, json!({"data":{"repository":{"release":{}}}}), invalid),
            (
                0,
                json!({"data":{"repository":{"release":{"databaseId":0}}}}),
                invalid,
            ),
            (
                0,
                json!({"data":{"repository":{"release":{"databaseId":"47"}}}}),
                invalid,
            ),
        ] {
            let mut gh = Github::default();
            gh.ci();
            gh.lookup_reply(exit, reply);
            assert_eq!(
                gh.run(false).unwrap_err(),
                format!("E_RELEASE_PUBLICATION: {reason}")
            );
        }
    }

    #[test]
    fn pending_tag_binds_the_rest_record_to_the_graphql_id_before_tag_or_asset_reads() {
        for (exit, record, reason) in [
            (0, json!({"id":47}), "release ID differs from lookup"),
            (0, json!({}), "release ID differs from lookup"),
            (0, json!({"id":"81"}), "release ID differs from lookup"),
            (
                19,
                json!({"id":47}),
                "original GitHub API exited 19: repos/org/project/releases/81",
            ),
            (
                0,
                json!({"id":81}),
                "existing release has another source, tag or channel",
            ),
        ] {
            let mut gh = Github::default();
            gh.ci();
            gh.lookup(json!({"databaseId":81}));
            gh.api("GET", "repos/org/project/releases/81", None, exit, record);
            assert_eq!(
                gh.run(false).unwrap_err(),
                format!("E_RELEASE_PUBLICATION: {reason}")
            );
        }
    }

    #[test]
    fn stable_branch_precedes_new_draft_and_all_uploads() {
        for oid in [SOURCE, "ffffffffffffffffffffffffffffffffffffffff"] {
            let mut gh = Github::default();
            gh.ci();
            gh.get(
                "repos/org/project/git/ref/heads/main",
                json!({"ref":"refs/heads/main","object":{"type":"commit","sha":oid}}),
            );
            if oid != SOURCE {
                assert!(
                    gh.run(true)
                        .unwrap_err()
                        .ends_with("stable branch does not point at this fixed source")
                );
                continue;
            }
            gh.lookup(Value::Null);
            gh.api(
                "GET",
                REFERENCE,
                None,
                1,
                json!({"status":"404","message":"Not Found"}),
            );
            gh.api("POST","repos/org/project/releases",Some(json!({"tag_name":TAG,"target_commitish":SOURCE,"name":TAG,
                "body":format!("Source: {SOURCE}\nLanding CI: 81 attempt 2"),"draft":true,"prerelease":false,"make_latest":"false"})),0,header(true,true));
            gh.get(INVENTORY, json!([]));
            gh.upload("dist path/a", Ok(0));
            gh.upload("dist path/b", Ok(0));
            gh.upload("dist path/c", Ok(0));
            gh.get(INVENTORY, json!([asset("b"), asset("c"), asset("a")]));
            gh.get(REFERENCE, tag(SOURCE));
            gh.patch(true, 0);
            gh.public(true);
            let result = gh.run(true).unwrap();
            assert_eq!(result["release"], header(false, true));
            assert_eq!(result["release_branch"]["object"]["sha"], SOURCE);
        }
    }

    #[test]
    fn upload_stops_at_first_status_or_transport_error() {
        for failure in [Ok(23), Err("original transport failure")] {
            let mut gh = Github::default();
            gh.resume(true, json!([]));
            gh.upload("dist path/a", Ok(0));
            gh.upload("dist path/b", failure);
            assert_eq!(
                gh.run(false).unwrap_err(),
                failure
                    .err()
                    .unwrap_or("E_RELEASE_PUBLICATION: original asset upload exited 23: b")
            );
        }
    }

    #[test]
    fn draft_requires_complete_fresh_inventory_and_unchanged_tag() {
        let mut gh = Github::default();
        gh.resume(true, json!([asset("b")]));
        gh.upload("dist path/a", Ok(0));
        gh.upload("dist path/c", Ok(0));
        gh.get(INVENTORY, json!([asset("a"), asset("b")]));
        assert_eq!(
            gh.run(false).unwrap_err(),
            "E_RELEASE_PUBLICATION: draft upload incomplete"
        );

        let mut gh = Github::default();
        gh.resume(true, json!([asset("a"), asset("b"), asset("c")]));
        gh.get(INVENTORY, json!([asset("a"), asset("b"), asset("c")]));
        gh.get(REFERENCE, tag("ffffffffffffffffffffffffffffffffffffffff"));
        assert!(
            gh.run(false)
                .unwrap_err()
                .ends_with("release tag points at another source")
        );
    }

    #[test]
    fn draft_tag_chain_keeps_the_fourth_read_error_and_stops_before_patch() {
        let objects = [
            "1".repeat(40),
            "2".repeat(64),
            "3".repeat(40),
            "4".repeat(40),
        ];
        let annotated = |i: usize| json!({"object":{"type":"tag","sha":objects[i]}});
        let endpoint = |i: usize| format!("repos/org/project/git/tags/{}", objects[i]);
        let rows = json!([asset("a"), asset("b"), asset("c")]);
        let draft = || {
            let mut gh = Github::default();
            gh.resume(true, rows.clone());
            gh.get(INVENTORY, rows.clone());
            gh
        };
        let mut gh = draft();
        gh.get(REFERENCE, annotated(0));
        gh.get(&endpoint(0), annotated(1));
        gh.get(&endpoint(1), annotated(2));
        gh.get(&endpoint(2), tag(SOURCE));
        gh.patch(false, 0);
        gh.public(false);
        assert_eq!(gh.run(false).unwrap()["release"], header(false, false));

        for exit in [17, 0] {
            let mut gh = draft();
            gh.get(REFERENCE, annotated(0));
            for i in 0..3 {
                gh.get(&endpoint(i), annotated(i + 1));
            }
            gh.api("GET", &endpoint(3), None, exit, tag(SOURCE));
            let reason = if exit == 17 {
                format!("original GitHub API exited 17: {}", endpoint(3))
            } else {
                "release tag nesting exceeds supported bound".to_string()
            };
            assert_eq!(
                gh.run(false).unwrap_err(),
                format!("E_RELEASE_PUBLICATION: {reason}")
            );
        }

        for (object, reason) in [
            (
                json!({"sha": "0".repeat(40), "type": "tree"}),
                "invalid tag object identity",
            ),
            (
                json!({"sha": null, "type": "tag"}),
                "invalid tag object identity",
            ),
            (
                json!({"sha": SOURCE, "type": "tree"}),
                "release tag points at another source",
            ),
            (
                json!({"sha": objects[0], "type": "commit"}),
                "release tag points at another source",
            ),
        ] {
            let mut gh = draft();
            gh.get(REFERENCE, annotated(0));
            gh.get(&endpoint(0), json!({"object":object}));
            assert_eq!(
                gh.run(false).unwrap_err(),
                format!("E_RELEASE_PUBLICATION: {reason}")
            );
        }
    }

    #[test]
    fn partial_preview_rechecks_before_patch_and_reads_back_after_success() {
        for exit in [0, 17] {
            let mut gh = Github::default();
            gh.resume(true, json!([asset("b")]));
            gh.upload("dist path/a", Ok(0));
            gh.upload("dist path/c", Ok(0));
            gh.get(INVENTORY, json!([asset("c"), asset("a"), asset("b")]));
            gh.get(REFERENCE, tag(SOURCE));
            gh.patch(false, exit);
            if exit == 0 {
                gh.public(false);
                assert_eq!(gh.run(false).unwrap()["release"], header(false, false));
            } else {
                assert!(gh.run(false).unwrap_err().contains("GitHub API exited 17"));
            }
        }
    }

    #[test]
    fn missing_or_conflicting_inventory_never_reaches_patch() {
        let full = json!([asset("a"), asset("b"), asset("c")]);
        let mut gh = Github::default();
        gh.resume(true, full.clone());
        gh.api("GET", INVENTORY, None, 17, Value::Null);
        assert!(gh.run(false).unwrap_err().contains("GitHub API exited 17"));

        let mut gh = Github::default();
        gh.resume(true, full.clone());
        let mut changed = full;
        changed[2]["size"] = json!(8);
        gh.get(INVENTORY, changed);
        assert!(
            gh.run(false)
                .unwrap_err()
                .ends_with("remote asset identity conflicts: c")
        );
    }

    #[test]
    fn patch_success_cannot_replace_public_id_assets_or_tag_readback() {
        let full = json!([asset("a"), asset("b"), asset("c")]);
        for fault in ["id", "inventory", "tag"] {
            let mut gh = Github::default();
            gh.resume(true, full.clone());
            gh.get(INVENTORY, full.clone());
            gh.api(
                "GET",
                REFERENCE,
                None,
                1,
                json!({"status":"404","message":"Not Found"}),
            );
            gh.patch(false, 0);
            let mut observed = header(false, false);
            if fault == "id" {
                observed["id"] = json!(48);
            }
            gh.get(PUBLIC, observed);
            if fault == "inventory" {
                gh.get(INVENTORY, json!([asset("a"), asset("b")]));
            }
            if fault == "tag" {
                gh.get(INVENTORY, full.clone());
                gh.api(
                    "GET",
                    REFERENCE,
                    None,
                    1,
                    json!({"status":"404","message":"Not Found"}),
                );
                assert!(gh.run(false).unwrap_err().contains("GitHub API exited 1:"));
            } else {
                assert!(
                    gh.run(false)
                        .unwrap_err()
                        .ends_with("public release verification failed")
                );
            }
        }
    }

    #[test]
    fn public_inventory_is_read_only_and_must_still_match_after_reuse() {
        let mut gh = Github::default();
        gh.resume(false, json!([asset("a")]));
        assert!(
            gh.run(false)
                .unwrap_err()
                .ends_with("cannot repair a public version")
        );
        let mut gh = Github::default();
        gh.resume(false, json!([asset("a"), asset("b"), asset("c")]));
        gh.public(false);
        assert_eq!(gh.run(false).unwrap()["release"], header(false, false));
    }
}

#[cfg(not(verus_keep_ghost))]
mod content_assets {
    use super::*;
    use chrono_host_release::publication::{
        Commands, Reply,
        content::{AssetCommands, cleanup, publish_assets},
    };
    use sha2::{Digest, Sha256};
    use std::collections::BTreeMap;

    const OID: &str = "0123456789abcdef0123456789abcdef01234567";
    const TAG_OID: &str = "2222222222222222222222222222222222222222";
    #[derive(Default)]
    struct Github {
        draft: Option<bool>,
        uploads: BTreeMap<String, Vec<u8>>,
        request: Value,
        declaration: Option<String>,
        create_count: u32,
        upload_count: u32,
        patches: u32,
        validations: u32,
        reject: bool,
        fail_patch: bool,
        concurrent: bool,
        duplicate: bool,
        corrupt_download: bool,
        tag: Option<String>,
        replacement: bool,
        mismatched_record: bool,
        lose_create_response: bool,
        recovery: Option<&'static str>,
        after_validation: Vec<&'static str>,
        lookup_count: usize,
        moved_on_push: bool,
        keep_release: bool,
        keep_tag: bool,
        wrong_tag_message: bool,
        replace_after_delete: bool,
        deletions: u32,
        ref_deletions: u32,
        branch_ref: Option<Value>,
        ref_denied: bool,
        annotation_reply: Option<Value>,
        reference_reply: Option<Value>,
        lose_reference_reply: bool,
        tag_posts: Vec<String>,
        journal_fault: Option<(&'static str, &'static str)>,
        journal_calls: Vec<(&'static str, Value)>,
        journal_descriptor: Option<std::os::fd::RawFd>,
        journal_failed: bool,
    }
    #[test]
    fn temporary_qualification_uses_the_owned_public_asset_and_preserves_cleanup_after_failure() {
        use chrono_host_release::publication::content::qualification_step;
        use std::collections::VecDeque;
        use std::os::unix::fs::PermissionsExt;

        struct Mock {
            calls: VecDeque<(String, Vec<String>, Reply)>,
            payload: std::path::PathBuf,
        }
        impl Commands for Mock {
            fn body(&mut self, _: &Value) -> Result<String, String> {
                unreachable!()
            }
            fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
                let (expected, argv, reply) = self.calls.pop_front().expect("unexpected command");
                assert_eq!(program, expected);
                assert_eq!(args, argv);
                if args.first().is_some_and(|value| value == "release") && reply.exit == 0 {
                    fs::write(&self.payload, b"fixture").unwrap();
                }
                Ok(reply)
            }
        }
        let temp = tempfile::tempdir().unwrap();
        let work = temp.path();
        let payload = work.join("payload");
        let fixture = payload.join("tool");
        let envfile = work.join("github.env");
        fs::write(&envfile, "").unwrap();
        let pin = "f16d05ec6b29248d2c61adb1e9263f78e4f7bace1b955014a2d17872cfe4064d".to_owned();
        let env = |key: &str| -> Result<String, String> {
            Ok(match key {
                "GITHUB_REPOSITORY" => "org/repo",
                "ASSET" => "tool",
                "PREFIX" => "test",
                "VERSION" => "v1.0.0",
                "SHA256" => &pin,
                "GITHUB_RUN_ID" => "82",
                "GITHUB_RUN_ATTEMPT" => "3",
                "GITHUB_ENV" => envfile.to_str().unwrap(),
                "TAG" => "test-82-3",
                "TARGET_COMMIT" | "GITHUB_SHA" => OID,
                other => panic!("unexpected environment {other}"),
            }
            .into())
        };
        let call = |program: &str, args: &[&str], exit: i32, stdout: Vec<u8>| {
            (
                program.to_owned(),
                args.iter().map(|s| s.to_string()).collect(),
                Reply { exit, stdout },
            )
        };
        let fetch = |dir: &Path, exit, bytes: &[u8]| {
            call(
                "gh",
                &[
                    "release",
                    "download",
                    "v1.0.0",
                    "--repo",
                    "org/repo",
                    "--pattern",
                    "tool",
                    "--dir",
                    dir.to_str().unwrap(),
                ],
                exit,
                bytes.to_vec(),
            )
        };
        for (exit, write_error) in [(0, false), (23, false), (23, true)] {
            let other = tempfile::tempdir().unwrap();
            let dir = other.path().join("payload");
            let mut failed = Mock {
                calls: [fetch(&dir, exit, b"original")].into(),
                payload: dir.join("tool"),
            };
            let wrong_pin = |key: &str| match key {
                "TARGET_COMMIT" => panic!("prepare must not require a publication target"),
                "SHA256" => Ok("a".repeat(64)),
                _ => env(key),
            };
            if write_error {
                struct Full;
                impl std::io::Write for Full {
                    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                        assert_eq!(bytes, b"original");
                        Err(std::io::Error::other("output full"))
                    }
                    fn flush(&mut self) -> std::io::Result<()> {
                        Ok(())
                    }
                }
                let err =
                    qualification_step("prepare", other.path(), &wrong_pin, &mut failed, &mut Full)
                        .unwrap_err();
                assert_eq!(err, "E_RELEASE_PUBLICATION: output full");
            } else {
                let mut output = vec![];
                let result = qualification_step(
                    "prepare",
                    other.path(),
                    &wrong_pin,
                    &mut failed,
                    &mut output,
                );
                assert_eq!(output, b"original");
                if exit == 0 {
                    assert!(
                        result
                            .unwrap_err()
                            .ends_with("downloaded qualification binary differs from SHA256")
                    );
                    assert_eq!(
                        fs::metadata(&failed.payload).unwrap().permissions().mode() & 0o111,
                        0
                    );
                } else {
                    assert_eq!(result.unwrap(), exit);
                    assert!(!failed.payload.exists());
                }
            }
            assert!(failed.calls.is_empty());
            assert!(fs::read(&envfile).unwrap().is_empty());
        }
        let mut mock = Mock {
            calls: [fetch(&payload, 0, &[])].into(),
            payload: fixture.clone(),
        };
        let mut output = vec![];
        assert_eq!(
            qualification_step("prepare", work, &env, &mut mock, &mut output).unwrap(),
            0
        );
        assert_eq!(fs::read(&envfile).unwrap(), b"TAG=test-82-3\n");
        assert_ne!(
            fs::metadata(&fixture).unwrap().permissions().mode() & 0o100,
            0
        );
        assert_eq!(output, b"payload/tool: OK\n");
        let missing_target = |key: &str| match key {
            "TARGET_COMMIT" => Err("target unavailable".to_string()),
            _ => env(key),
        };
        for step in ["cleanup", "readback", "other"] {
            assert_eq!(
                qualification_step(step, work, &missing_target, &mut mock, &mut output)
                    .unwrap_err(),
                "target unavailable"
            );
        }
        assert!(
            qualification_step("other", work, &env, &mut mock, &mut output)
                .unwrap_err()
                .ends_with("unknown qualification step")
        );
        let ownership = work.join("ownership.jsonl");
        let events: String = [("draft-create-requested", None, None), ("draft-created", Some(7u64),None), ("tag-created", Some(7u64),Some(TAG_OID))].iter().map(|(event,release,reference)| format!("{}\n",json!({"repository":"org/repo","tag":"test-82-3","target_commit":OID,"event":event,"release_id":release,"ref_oid":reference}))).collect();
        for incomplete in [
            events.lines().take(2).collect::<Vec<_>>().join("\n"),
            events.replace("test-82-3", "test-82-2"),
        ] {
            fs::write(&ownership, incomplete).unwrap();
            assert!(
                qualification_step("readback", work, &env, &mut mock, &mut output)
                    .unwrap_err()
                    .ends_with("missing confirmed temporary release and tag")
            );
        }
        fs::write(&ownership, &events).unwrap();
        mock.calls.push_back(call(
            "gh",
            &["api", "repos/org/repo/releases/7"],
            27,
            b"partial JSON".to_vec(),
        ));
        output.clear();
        assert_eq!(
            qualification_step("readback", work, &env, &mut mock, &mut output).unwrap(),
            27
        );
        assert_eq!(
            fs::read(work.join("release.json")).unwrap(),
            b"partial JSON"
        );
        assert!(output.is_empty() && mock.calls.is_empty());
        let row = json!({"id":6,"name":"tool","state":"uploaded","size":7,"digest":format!("sha256:{pin}")});
        let public = json!({"id":7,"tag_name":"test-82-3","draft":false,"assets":[row]});
        let metadata = |value: &Value| {
            call(
                "gh",
                &["api", "repos/org/repo/releases/7"],
                0,
                value.to_string().into_bytes(),
            )
        };
        let download = |exit, bytes: &[u8]| {
            call(
                "gh",
                &[
                    "api",
                    "-H",
                    "Accept: application/octet-stream",
                    "repos/org/repo/releases/assets/6",
                ],
                exit,
                bytes.to_vec(),
            )
        };
        for (exit, bytes, success) in [
            (0, &b"fixture"[..], true),
            (0, &b"corrupt"[..], false),
            (7, &b"partial"[..], false),
        ] {
            mock.calls
                .extend([metadata(&public), download(exit, bytes)]);
            output.clear();
            let result = qualification_step("readback", work, &env, &mut mock, &mut output);
            if success {
                assert_eq!(result.unwrap(), 0);
                assert_eq!(
                    String::from_utf8(output.clone()).unwrap(),
                    format!("downloaded: OK\nasset_id=6 sha256={pin} consumer={OID}\n")
                );
            } else if exit != 0 {
                assert_eq!(result.unwrap(), exit);
            } else {
                assert!(result.is_err());
            }
            assert_eq!(fs::read(work.join("downloaded")).unwrap(), bytes);
            assert!(mock.calls.is_empty());
        }
        for wrong in [
            json!({"id":9,"tag_name":"test-82-3","draft":false,"assets":[row]}),
            json!({"id":7,"tag_name":"test-82-3","draft":true,"assets":[row]}),
            json!({"id":7,"tag_name":"test-82-3","draft":false,"assets":[row,row]}),
        ] {
            mock.calls.push_back(metadata(&wrong));
            assert!(qualification_step("readback", work, &env, &mut mock, &mut output).is_err());
            assert!(mock.calls.is_empty());
        }
        mock.calls.push_back(call(
            fixture.to_str().unwrap(),
            &[
                "cleanup-created-assets",
                ownership.to_str().unwrap(),
                "org/repo",
                "test",
                OID,
            ],
            8,
            b"cleanup result\n".to_vec(),
        ));
        output.clear();
        assert_eq!(
            qualification_step("cleanup", work, &env, &mut mock, &mut output).unwrap(),
            8
        );
        assert_eq!(output, format!("{events}cleanup result\n").as_bytes());
        assert!(mock.calls.is_empty());
    }

    impl Github {
        fn record(&self) -> Value {
            json!({"id":7,"tag_name":"content-123","target_commitish":OID,"draft":self.draft,"body":self.declaration})
        }
        fn rows(&self) -> Vec<Value> {
            let mut rows:Vec<_>=self.uploads.iter().enumerate().map(|(i,(name,bytes))|json!({
                "id":i+1,"name":name,"state":"uploaded","digest":format!("sha256:{}", Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect::<String>()),"size":bytes.len()
            })).collect();
            if self.duplicate {
                rows.extend(rows.first().cloned());
            }
            rows
        }
    }
    impl Commands for Github {
        fn body(&mut self, value: &Value) -> Result<String, String> {
            assert!(
                !self.journal_failed,
                "built a request after an ownership error"
            );
            self.request = value.clone();
            Ok("body.json".into())
        }
        fn execute(&mut self, p: &str, args: &[String]) -> Result<Reply, String> {
            assert!(!self.journal_failed, "continued after an ownership error");
            if p == "validate" {
                self.validations += 1;
                assert_eq!(&args[1..], ["declared-manifest"]);
                let dir = Path::new(&args[0]);
                let valid = fs::read(dir.join("pack.zip")).unwrap() == b"pack"
                    && fs::read(dir.join("carrier.dll")).unwrap() == b"dll";
                if self.concurrent {
                    self.draft = Some(false);
                }
                return Ok(Reply {
                    exit: if valid && !self.reject { 0 } else { 9 },
                    stdout: vec![],
                });
            }
            if p == "git" {
                if args[0] == "-C" {
                    assert!(args.contains(&format!(
                        "--force-with-lease=refs/tags/content-123:{TAG_OID}"
                    )));
                    assert_eq!(args.last().unwrap(), ":refs/tags/content-123");
                    if self.moved_on_push {
                        self.tag = Some(OID.into());
                    }
                    if self.tag.as_deref() == Some(TAG_OID) {
                        if self.keep_tag {
                            return Ok(Reply {
                                exit: 0,
                                stdout: vec![],
                            });
                        }
                        self.tag = None;
                        self.ref_deletions += 1;
                    } else {
                        return Ok(Reply {
                            exit: 1,
                            stdout: vec![],
                        });
                    }
                } else {
                    assert_eq!(args[0], "init");
                }
                return Ok(Reply {
                    exit: 0,
                    stdout: vec![],
                });
            }
            assert_eq!(p, "gh");
            let method = args[2].as_str();
            let endpoint = &args[3];
            let mut exit = 0;
            let mut json = match (method, endpoint.as_str()) {
                ("POST", "graphql") => {
                    if self.replace_after_delete && self.deletions > 0 {
                        self.replacement = true;
                        self.draft = Some(true);
                    }
                    json!({"data":{"repository":{"release":self.draft.map(|_|json!({"databaseId":if self.replacement {8} else {7}}))}}})
                }
                ("GET", "repos/org/repo/commits/dev") => json!({"sha":OID}),
                ("GET", "repos/org/repo/git/ref/heads/dev") => self.branch_ref.take().unwrap(),
                ("GET", "repos/org/repo/releases/8") => {
                    let mut r = self.record();
                    r["id"] = json!(8);
                    r
                }
                ("GET", "repos/org/repo/git/ref/tags/content-123") if self.tag.is_some() => {
                    assert!(
                        !self.replace_after_delete,
                        "replacement must stop ref lookup"
                    );
                    json!({"ref":"refs/tags/content-123","object":{"type":if self.tag.as_deref()==Some(TAG_OID) {"tag"} else {"commit"},"sha":self.tag}})
                }
                ("POST", "repos/org/repo/git/tags") => {
                    self.tag_posts.push("annotation".into());
                    assert_eq!(
                        self.request,
                        json!({"tag":"content-123","message":"Verified assets for GitHub release 7",
                            "object":OID,"type":"commit"})
                    );
                    self.annotation_reply.take().unwrap_or_else(|| {
                        json!({"tag":"content-123","sha":TAG_OID,"object":{"type":"commit","sha":OID}})
                    })
                }
                ("GET", ep) if ep == format!("repos/org/repo/git/tags/{TAG_OID}") => {
                    let message = if self.wrong_tag_message {
                        "Verified assets for GitHub release 8"
                    } else {
                        "Verified assets for GitHub release 7"
                    };
                    json!({"tag":"content-123","sha":TAG_OID,"message":message,"object":{"type":"commit","sha":OID}})
                }
                ("POST", "repos/org/repo/git/refs") => {
                    assert!(self.tag.is_none());
                    self.tag_posts.push("ref".into());
                    assert_eq!(
                        self.request,
                        json!({"ref":"refs/tags/content-123","sha":TAG_OID})
                    );
                    if self.ref_denied {
                        exit = 1;
                        json!({"status":"403","message":"Resource not accessible by integration"})
                    } else {
                        self.tag = Some(TAG_OID.into());
                        if self.lose_reference_reply {
                            exit = 1;
                            Value::Null
                        } else {
                            self.reference_reply.take().unwrap_or_else(|| {
                                json!({"ref":"refs/tags/content-123","object":{"type":"tag","sha":TAG_OID}})
                            })
                        }
                    }
                }
                ("DELETE", "repos/org/repo/releases/7") => {
                    assert!(self.draft.is_some());
                    if !self.keep_release {
                        self.draft = None;
                        self.uploads.clear();
                    }
                    self.deletions += 1;
                    Value::Null
                }
                ("GET", "repos/org/repo/releases/7") if self.draft.is_none() => {
                    exit = 1;
                    json!({"status":"404","message":"Not Found"})
                }
                ("GET", "repos/org/repo/git/ref/tags/content-123") if self.draft == Some(false) => {
                    json!({"object":{"type":"commit","sha":OID}})
                }
                ("GET", "repos/org/repo/git/ref/tags/content-123") => {
                    exit = 1;
                    json!({"status":"404","message":"Not Found"})
                }
                ("GET", "repos/org/repo/releases/7") if self.mismatched_record => json!({"id":8}),
                ("GET", "repos/org/repo/releases/7") => self.record(),
                ("GET", "repos/org/repo/releases/7/assets?per_page=100") => json!(self.rows()),
                ("POST", "repos/org/repo/releases") => {
                    assert!(self.draft.is_none());
                    assert_eq!(self.request["draft"], true);
                    assert_eq!(self.request["target_commitish"], OID);
                    self.declaration = self.request["body"].as_str().map(str::to_owned);
                    self.create_count += 1;
                    self.draft = Some(true);
                    if self.lose_create_response {
                        exit = 1;
                    }
                    self.record()
                }
                ("POST", ep)
                    if ep.starts_with(
                        "https://uploads.github.com/repos/org/repo/releases/7/assets?name=",
                    ) =>
                {
                    assert_eq!(self.draft, Some(true));
                    let n = ep.split_once("name=").unwrap().1;
                    let bytes = fs::read(args.last().unwrap()).unwrap();
                    assert!(!self.uploads.contains_key(n));
                    self.uploads.insert(n.to_owned(), bytes);
                    self.upload_count += 1;
                    json!({"name":n})
                }
                ("PATCH", "repos/org/repo/releases/7") => {
                    assert!(self.validations > 0 && !self.reject);
                    assert_eq!(self.draft, Some(true));
                    if self.fail_patch {
                        exit = 1;
                        json!({"message":"failed before publication"})
                    } else {
                        self.draft = Some(false);
                        self.patches += 1;
                        self.record()
                    }
                }
                ("GET", "repos/org/repo/releases/tags/content-123") => {
                    assert_eq!(self.draft, Some(false));
                    self.record()
                }
                pair => panic!("unexpected command {pair:?}"),
            };
            if let Some(case) = self.recovery {
                assert_eq!(&args[..2], ["api", "--method"]);
                if endpoint == "graphql" {
                    self.lookup_count += 1;
                    assert_eq!(
                        self.request["variables"],
                        json!({"owner":"org","repo":"repo","tag":"content-123"})
                    );
                }
                if self.validations != 0 {
                    let step = match (method, endpoint.as_str()) {
                        ("PATCH", "repos/org/repo/releases/7") => {
                            assert_eq!(self.request, json!({"draft":false,"make_latest":"false"}));
                            assert_eq!(&args[4..], ["--input", "body.json"]);
                            if case != "confirmed" {
                                exit = 23;
                                json = json!({"message":"connection lost"});
                            }
                            "PATCH"
                        }
                        ("GET", "repos/org/repo/releases/7") => {
                            if self.patches == 0 {
                                if case == "stale" {
                                    json["id"] = json!(8);
                                }
                                "validated"
                            } else {
                                match case {
                                    "missing" => exit = 24,
                                    "replaced" => json["id"] = json!(8),
                                    "hidden" => json["draft"] = json!(true),
                                    _ => {}
                                }
                                "by-id"
                            }
                        }
                        ("GET", "repos/org/repo/releases/tags/content-123") => {
                            if case == "moved" {
                                json["id"] = json!(8);
                            }
                            "by-tag"
                        }
                        ("GET", "repos/org/repo/releases/7/assets?per_page=100") => {
                            if case == "changed" && self.patches > 0 {
                                json[0]["id"] = json!(99);
                            }
                            "assets"
                        }
                        ("GET", "repos/org/repo/git/ref/tags/content-123") => "ref",
                        pair => panic!("unexpected operation {pair:?}"),
                    };
                    if method == "GET" {
                        assert_eq!(args.len(), 4);
                    }
                    self.after_validation.push(step);
                }
            }
            Ok(Reply {
                exit,
                stdout: serde_json::to_vec(&json).unwrap(),
            })
        }
    }
    impl AssetCommands for Github {
        fn download(&mut self, endpoint: &str, destination: &Path) -> Result<(), String> {
            assert!(!self.journal_failed, "downloaded after an ownership error");
            let n = destination.file_name().unwrap().to_str().unwrap();
            let id = self.rows().iter().find(|row| row["name"] == n).unwrap()["id"]
                .as_u64()
                .unwrap();
            assert_eq!(endpoint, format!("repos/org/repo/releases/assets/{id}"));
            let bytes = if self.corrupt_download {
                b"corrupt"
            } else {
                self.uploads[n].as_slice()
            };
            fs::write(destination, bytes).map_err(|e| e.to_string())
        }

        fn append_event(&mut self, file: &mut fs::File, bytes: &[u8]) -> std::io::Result<()> {
            use std::io::Write;
            use std::os::fd::AsRawFd;
            assert!(!self.journal_failed);
            if let Some((failed_event, stage)) = self.journal_fault {
                let line = bytes.strip_suffix(b"\n").expect("complete JSONL line");
                assert!(!line.contains(&b'\n'));
                let event: Value = serde_json::from_slice(line).unwrap();
                self.journal_failed = stage == "write" && event["event"] == failed_event;
                self.journal_calls.push(("write", event));
                self.journal_descriptor = Some(file.as_raw_fd());
                if self.journal_failed {
                    return Err(std::io::Error::other("journal write first"));
                }
            }
            file.write_all(bytes)
        }

        fn sync_events(&mut self, file: &fs::File) -> std::io::Result<()> {
            use std::os::fd::AsRawFd;
            assert!(!self.journal_failed, "synced after a failed append");
            if let Some((failed_event, stage)) = self.journal_fault {
                assert_eq!(self.journal_descriptor.take(), Some(file.as_raw_fd()));
                let (op, event) = self.journal_calls.last().unwrap();
                assert_eq!(*op, "write");
                self.journal_failed = stage == "sync" && event["event"] == failed_event;
                self.journal_calls.push(("sync", event.clone()));
                if self.journal_failed {
                    return Err(std::io::Error::other("journal sync first"));
                }
            }
            file.sync_data()
        }
    }
    fn request() -> (tempfile::TempDir, Vec<String>) {
        let tmp = tempfile::tempdir().unwrap();
        let mut args = vec!["org/repo".into(), "content-123".into(), "dev".into()];
        for (name, data) in [("pack.zip", b"pack".as_slice()), ("carrier.dll", b"dll")] {
            let path = tmp.path().join(name);
            fs::write(&path, data).unwrap();
            args.push(path.to_str().unwrap().into());
        }
        args.extend(["--", "validate", "{dir}", "declared-manifest"].map(String::from));
        (tmp, args)
    }

    #[test]
    fn ownership_write_and_sync_failures_stop_the_actual_publication() {
        let rows = [
            json!({"event":"draft-create-requested","repository":"org/repo","tag":"content-123",
                "target_commit":OID}),
            json!({"event":"draft-created","repository":"org/repo","tag":"content-123",
                "target_commit":OID,"release_id":7}),
            json!({"event":"tag-created","repository":"org/repo","tag":"content-123",
                "target_commit":OID,"release_id":7,"ref_oid":TAG_OID}),
        ];
        let events_names = ["draft-create-requested", "draft-created", "tag-created"];
        for (i, event) in events_names.into_iter().enumerate() {
            for stage in ["write", "sync"] {
                let (dir, args) = request();
                let (publish, clean) = event_request(dir.path(), &args, "events");
                let mut gh = Github {
                    journal_fault: Some((event, stage)),
                    ..Default::default()
                };
                let failure = publish_assets(&publish, &mut gh).unwrap_err();
                assert_eq!(
                    failure,
                    format!("E_RELEASE_PUBLICATION: journal {stage} first")
                );
                let mut calls = Vec::new();
                for row in &rows[..i] {
                    calls.extend([("write", row.clone()), ("sync", row.clone())]);
                }
                calls.push(("write", rows[i].clone()));
                if stage == "sync" {
                    calls.push(("sync", rows[i].clone()));
                }
                assert_eq!(gh.journal_calls, calls);
                assert_eq!(events(&clean), rows[..i + usize::from(stage == "sync")]);
                assert_eq!(gh.create_count, u32::from(i > 0));
                assert_eq!(
                    (gh.upload_count, gh.validations),
                    if i == 2 { (2, 1) } else { (0, 0) }
                );
                assert_eq!(
                    gh.tag_posts.as_slice(),
                    if i == 2 {
                        &["annotation", "ref"][..]
                    } else {
                        &[]
                    }
                );
                assert_eq!(gh.patches + gh.deletions + gh.ref_deletions, 0);
            }
        }
    }
    #[test]
    fn creates_and_reuses_validated_downloads_even_after_the_source_moves() {
        let (tmp, mut args) = request();
        let mut gh = Github::default();
        assert_eq!(
            publish_assets(&args, &mut gh).unwrap(),
            "published content-123"
        );
        args[2] = "another-release-source".into();
        fs::write(tmp.path().join("pack.zip"), b"regenerated bytes").unwrap();
        assert_eq!(
            publish_assets(&args, &mut gh).unwrap(),
            "reused content-123"
        );
        assert_eq!(
            (gh.create_count, gh.upload_count, gh.patches, gh.validations),
            (1, 2, 1, 2)
        );
    }
    #[test]
    fn resumes_matching_partial_draft_after_a_publication_failure() {
        let (_tmp, args) = request();
        let mut gh = Github {
            draft: Some(true),
            fail_patch: true,
            ..Default::default()
        };
        gh.uploads.insert("carrier.dll".into(), b"dll".to_vec());
        assert!(publish_assets(&args, &mut gh).is_err());
        assert_eq!(gh.draft, Some(true));
        assert_eq!(gh.uploads.len(), 2);
        gh.fail_patch = false;
        assert_eq!(
            publish_assets(&args, &mut gh).unwrap(),
            "published content-123"
        );
        assert_eq!((gh.create_count, gh.upload_count, gh.patches), (0, 1, 1));
    }
    #[test]
    fn rejects_invalid_extra_ambiguous_or_changed_downloads_before_publication() {
        let (_tmp, args) = request();
        for case in [
            "different partial",
            "different declared names",
            "unexpected",
            "duplicate",
            "download",
            "validator",
        ] {
            let mut gh = Github {
                draft: Some(true),
                ..Default::default()
            };
            gh.uploads.insert("carrier.dll".into(), b"dll".to_vec());
            match case {
                "different declared names" => {
                    gh.declaration = Some("Asset names: [\"extra\"]".into())
                }
                "different partial" => {
                    gh.uploads
                        .insert("carrier.dll".into(), b"conflict".to_vec());
                }
                "unexpected" => {
                    gh.uploads.insert("extra".into(), b"other".to_vec());
                }
                "duplicate" => gh.duplicate = true,
                "download" => gh.corrupt_download = true,
                "validator" => gh.reject = true,
                _ => unreachable!(),
            }
            assert!(publish_assets(&args, &mut gh).is_err(), "{case}");
            assert_eq!(gh.patches, 0);
            assert_eq!(gh.draft, Some(true));
        }
    }
    #[test]
    fn reuses_a_concurrent_completed_publisher_and_leaves_incomplete_public_records_intact() {
        let (_tmp, args) = request();
        let mut gh = Github {
            concurrent: true,
            ..Default::default()
        };
        assert_eq!(
            publish_assets(&args, &mut gh).unwrap(),
            "reused content-123"
        );
        assert_eq!(gh.patches, 0);
        gh.uploads.remove("carrier.dll");
        let n = gh.upload_count;
        assert!(publish_assets(&args, &mut gh).is_err());
        assert_eq!(n, gh.upload_count);
        assert_eq!(gh.draft, Some(false));
    }
    #[test]
    fn lost_publication_rechecks_identity_without_repeating_the_write() {
        for case in [
            "lost",
            "missing",
            "replaced",
            "hidden",
            "moved",
            "changed",
            "stale",
            "concurrent",
            "confirmed",
        ] {
            let (tmp, args) = request();
            let (publish, clean) = event_request(tmp.path(), &args, "events");
            let mut gh = Github {
                lose_create_response: true,
                concurrent: case == "concurrent",
                recovery: Some(case),
                ..Default::default()
            };
            let result = publish_assets(&publish, &mut gh);
            let log = events(&clean);
            assert_eq!(log.len(), 1);
            assert_eq!(log[0]["event"], "draft-create-requested");
            assert_eq!(gh.tag_posts, Vec::<String>::new());
            assert_eq!(
                (gh.create_count, gh.upload_count, gh.validations),
                (1, 2, 1)
            );
            assert_eq!(gh.deletions + gh.ref_deletions, 0);
            let early = case == "stale";
            let writes = u32::from(!early && case != "concurrent");
            assert_eq!(gh.patches, writes, "{case}");
            assert_eq!(gh.lookup_count, 2);
            let expected = match case {
                "stale" => "validated",
                "concurrent" => "validated assets by-tag assets",
                "confirmed" => "validated assets ref PATCH by-tag assets ref",
                "missing" | "replaced" | "hidden" => "validated assets ref PATCH by-id",
                "moved" => "validated assets ref PATCH by-id by-tag",
                "lost" | "changed" => "validated assets ref PATCH by-id by-tag assets",
                _ => unreachable!(),
            };
            assert_eq!(gh.after_validation.join(" "), expected, "{case}");
            match case {
                "lost" | "concurrent" => assert_eq!(result.unwrap(), "reused content-123"),
                "confirmed" => assert_eq!(result.unwrap(), "published content-123"),
                "missing" | "replaced" | "hidden" => {
                    assert!(
                        result
                            .unwrap_err()
                            .ends_with("GitHub API exited 23: repos/org/repo/releases/7")
                    );
                }
                "stale" => assert!(
                    result
                        .unwrap_err()
                        .ends_with("release identity changed during validation")
                ),
                _ => assert!(
                    result
                        .unwrap_err()
                        .ends_with("public release verification failed")
                ),
            }
        }
    }
    fn event_request(tmp: &Path, args: &[String], filename: &str) -> (Vec<String>, Vec<String>) {
        let path = tmp.join(filename).to_str().unwrap().to_owned();
        let mut full = vec!["--events".to_owned(), path.clone()];
        full.extend_from_slice(args);
        (
            full,
            vec![path, "org/repo".into(), "content".into(), OID.into()],
        )
    }
    fn events(clean: &[String]) -> Vec<Value> {
        fs::read_to_string(&clean[0])
            .unwrap()
            .lines()
            .map(|s| serde_json::from_str(s).unwrap())
            .collect()
    }
    #[test]
    fn temporary_branch_publication_records_the_exact_target_for_cleanup_on_failure() {
        for (branch, kind, sha, deny) in [
            ("refs/heads/dev", "commit", OID, false),
            ("refs/heads/dev", "commit", OID, true),
            ("refs/heads/other", "commit", OID, false),
            ("refs/tags/dev", "commit", OID, false),
            ("refs/heads/dev", "tag", OID, false),
            ("refs/heads/dev", "commit", "invalid", false),
        ] {
            let (tmp, args) = request();
            let output = tmp.path().join("step output");
            fs::write(&output, "prior=value\n").unwrap();
            let (mut publish, clean) = event_request(tmp.path(), &args, "events");
            publish.splice(
                2..2,
                [
                    "--branch-target-output".into(),
                    output.to_str().unwrap().into(),
                ],
            );
            let mut gh = Github {
                branch_ref: Some(json!({"ref":branch,"object":{"type":kind,"sha":sha}})),
                ref_denied: deny,
                ..Default::default()
            };
            let result = publish_assets(&publish, &mut gh);
            let resolved = branch == "refs/heads/dev" && kind == "commit" && sha == OID;
            assert_eq!(result.is_ok(), resolved && !deny);
            if deny {
                assert!(result.unwrap_err().contains("git/refs"));
            }
            assert_eq!(gh.create_count, u32::from(resolved));
            let mut expected = String::from("prior=value\n");
            if resolved {
                expected.push_str(&format!("target_commit={OID}\n"));
            }
            assert_eq!(fs::read_to_string(output).unwrap(), expected);
            assert_eq!(
                events(&clean).len(),
                if !resolved {
                    0
                } else if deny {
                    2
                } else {
                    3
                }
            );
            cleanup(&clean, &mut gh).unwrap();
            assert_eq!(gh.deletions, u32::from(resolved));
            assert_eq!(gh.ref_deletions, u32::from(resolved && !deny));
        }
    }
    #[test]
    fn a_changed_pending_id_cannot_authorize_recovery_or_cleanup() {
        let (temp, args) = request();
        let (publish, clean) = event_request(temp.path(), &args, "lost");
        let mut lost = Github {
            lose_create_response: true,
            mismatched_record: true,
            ..Default::default()
        };
        let expected = "E_RELEASE_PUBLICATION: release ID differs from lookup";
        assert_eq!(publish_assets(&publish, &mut lost).unwrap_err(), expected);
        assert_eq!(
            (lost.create_count, lost.upload_count, lost.patches),
            (1, 0, 0)
        );
        let journal = events(&clean);
        assert_eq!(journal.len(), 1);
        assert_eq!(journal[0]["event"], "draft-create-requested");

        let (publish, clean) = event_request(temp.path(), &args, "confirmed");
        let mut owned = Github::default();
        publish_assets(&publish, &mut owned).unwrap();
        assert_eq!(events(&clean)[1]["release_id"], 7);
        owned.mismatched_record = true;
        assert_eq!(cleanup(&clean, &mut owned).unwrap_err(), expected);
        assert_eq!((owned.deletions, owned.ref_deletions), (0, 0));
    }

    #[test]
    fn confirms_owner_before_upload_and_never_claims_a_reused_or_uncertain_record() {
        for scenario in ["new", "observed", "existing", "public", "no-events-file"] {
            let (temp, args) = request();
            let (with_events, clean) = event_request(temp.path(), &args, "events");
            let mut gh = Github {
                reject: true,
                ..Default::default()
            };
            match scenario {
                "existing" => gh.draft = Some(true),
                "observed" => gh.lose_create_response = true,
                "public" => {
                    gh.draft = Some(false);
                    gh.uploads.extend([
                        ("pack.zip".into(), b"pack".to_vec()),
                        ("carrier.dll".into(), b"dll".to_vec()),
                    ]);
                }
                "no-events-file" => {
                    cleanup(&clean, &mut gh).unwrap();
                    assert_eq!(gh.deletions, 0);
                    continue;
                }
                _ => {}
            }
            assert!(publish_assets(&with_events, &mut gh).is_err());
            let records = events(&clean);
            if scenario == "new" {
                assert_eq!(records[1]["event"], "draft-created");
                assert_eq!(records[1]["release_id"], 7);
            }
            if scenario == "observed" {
                assert_eq!(records.len(), 1);
                assert_eq!(records[0]["event"], "draft-create-requested");
            }
            if scenario == "existing" || scenario == "public" {
                assert!(records.is_empty());
            }
            cleanup(&clean, &mut gh).unwrap();
            assert_eq!(gh.deletions, u32::from(scenario == "new"));
            cleanup(&clean, &mut gh).unwrap();
            assert_eq!(gh.deletions, u32::from(scenario == "new"));
        }
    }
    #[test]
    fn only_a_confirmed_new_tag_can_grant_cleanup_ownership() {
        for case in ["confirmed", "existing", "lost", "denied"] {
            let (tmp, args) = request();
            let (publish, clean) = event_request(tmp.path(), &args, "events");
            let mut gh = Github {
                tag: (case == "existing").then(|| TAG_OID.to_owned()),
                lose_reference_reply: case == "lost",
                ref_denied: case == "denied",
                ..Default::default()
            };
            let result = publish_assets(&publish, &mut gh);
            if case == "denied" {
                assert!(result.unwrap_err().ends_with("repos/org/repo/git/refs"));
            } else {
                assert_eq!(result.unwrap(), "published content-123");
            }
            if case == "existing" {
                assert!(gh.tag_posts.is_empty());
            } else {
                assert_eq!(gh.tag_posts, ["annotation", "ref"]);
            }
            let log = events(&clean);
            if case == "confirmed" {
                assert_eq!(log.len(), 3);
                assert_eq!(
                    log[2],
                    json!({"event":"tag-created","repository":"org/repo","tag":"content-123",
                        "target_commit":OID,"release_id":7,"ref_oid":TAG_OID})
                );
            } else {
                assert_eq!(log.len(), 2);
            }
            cleanup(&clean, &mut gh).unwrap();
            assert_eq!(gh.ref_deletions, u32::from(case == "confirmed"));
            assert_eq!(
                gh.tag.as_deref(),
                matches!(case, "existing" | "lost").then_some(TAG_OID)
            );
        }
    }

    #[test]
    fn malformed_tag_replies_stop_before_publication_and_never_grant_ownership() {
        for (annotation, path, value) in [
            (true, "/sha", json!("0".repeat(40))),
            (true, "/tag", json!("content-other")),
            (true, "/object/type", json!("tree")),
            (true, "/object/sha", json!(TAG_OID)),
            (false, "/ref", json!("refs/tags/content-other")),
            (false, "/object/type", json!("commit")),
            (false, "/object/sha", json!(OID)),
            (false, "/object", Value::Null),
        ] {
            let (tmp, args) = request();
            let (publish, clean) = event_request(tmp.path(), &args, "events");
            let mut gh = Github::default();
            let mut reply = if annotation {
                json!({"tag":"content-123","sha":TAG_OID,"object":{"type":"commit","sha":OID}})
            } else {
                json!({"ref":"refs/tags/content-123","object":{"type":"tag","sha":TAG_OID}})
            };
            *reply.pointer_mut(path).unwrap() = value;
            if annotation {
                gh.annotation_reply = Some(reply);
            } else {
                gh.reference_reply = Some(reply);
            }
            let err = publish_assets(&publish, &mut gh).unwrap_err();
            if annotation {
                assert_eq!(gh.tag_posts, ["annotation"]);
                assert!(err.contains("annotated tag"), "{err}");
            } else {
                assert_eq!(gh.tag_posts, ["annotation", "ref"]);
                assert!(err.contains("tag creation response differs"), "{err}");
            }
            assert_eq!(gh.patches, 0);
            assert_eq!(events(&clean).len(), 2);
            cleanup(&clean, &mut gh).unwrap();
            assert_eq!(gh.ref_deletions, 0);
        }
    }

    #[test]
    fn cleanup_never_contacts_github_for_incomplete_or_inconsistent_journals() {
        struct NoCommands;
        impl Commands for NoCommands {
            fn body(&mut self, value: &Value) -> Result<String, String> {
                panic!("unexpected request body {value}")
            }
            fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
                panic!("unexpected {program} {args:?}")
            }
        }

        let (temp, args) = request();
        let (publish, clean) = event_request(temp.path(), &args, "events");
        assert!(
            cleanup(&clean[..3], &mut NoCommands)
                .unwrap_err()
                .contains("usage:")
        );
        for (i, value) in [
            (1, "org"),
            (1, "/repo"),
            (1, "../repo"),
            (1, "org/."),
            (1, "org/repo/sub"),
            (2, ""),
            (2, ".."),
            (2, "bad prefix"),
            (3, "0123"),
            (3, "0000000000000000000000000000000000000000"),
        ] {
            let mut invalid = clean.clone();
            invalid[i] = value.into();
            assert_eq!(
                cleanup(&invalid, &mut NoCommands).unwrap_err(),
                "E_RELEASE_PUBLICATION: invalid cleanup scope"
            );
        }
        cleanup(&clean, &mut NoCommands).unwrap();
        publish_assets(&publish, &mut Github::default()).unwrap();
        let rows = events(&clean);
        assert_eq!(rows.len(), 3);
        let check = |lines: &[String]| {
            fs::write(&clean[0], lines.join("\r\n")).unwrap();
            cleanup(&clean, &mut NoCommands)
        };
        let log: Vec<_> = rows.iter().map(Value::to_string).collect();
        check(&[]).unwrap();
        check(&log[..1]).unwrap();
        let sequence = "invalid creation event sequence";
        let scope = "creation event is outside the requested cleanup scope";
        for indices in [&[1][..], &[0, 2], &[0, 0], &[0, 1, 1], &[0, 1, 2, 2]] {
            let lines: Vec<_> = indices.iter().map(|&i: &usize| log[i].clone()).collect();
            assert!(check(&lines).unwrap_err().ends_with(sequence));
        }
        for (index, key, value, reason) in [
            (0, "tag", json!("content-"), scope),
            (0, "tag", json!("contentX123"), scope),
            (0, "repository", json!("other/repo"), scope),
            (1, "target_commit", json!(TAG_OID), scope),
            (1, "tag", json!("content-456"), scope),
            (1, "release_id", json!(0), sequence),
            (2, "release_id", json!(8), sequence),
            (2, "tag", json!("content-456"), scope),
            (2, "ref_oid", json!("0".repeat(40)), sequence),
        ] {
            let mut altered = rows[index].clone();
            altered[key] = value;
            let mut lines = log.clone();
            lines[index] = altered.to_string();
            lines.push("{".into());
            let message = check(&lines).unwrap_err();
            assert!(message.ends_with(reason), "{index} {key}: {message}");
        }
        let mut trailing = log;
        trailing.push("{".into());
        assert!(check(&trailing).unwrap_err().contains("EOF"));
    }

    #[test]
    fn cleanup_binds_each_delete_to_its_readback_and_stops_at_the_first_error() {
        const RELEASE: &str = "repos/org/repo/releases/7";
        const REFERENCE: &str = "repos/org/repo/git/ref/tags/content-123";
        const STEPS: [&str; 11] = [
            "pending",
            "by tag",
            "by id",
            "delete",
            "release readback",
            "replacement",
            "reference",
            "annotation",
            "init",
            "push",
            "tag readback",
        ];
        struct Trace {
            gh: Github,
            stop: Option<usize>,
            next: usize,
            scratch: String,
        }
        impl Commands for Trace {
            fn body(&mut self, value: &Value) -> Result<String, String> {
                assert_eq!(
                    value["variables"],
                    json!({"owner":"org","repo":"repo","tag":"content-123"})
                );
                self.gh.body(value)
            }
            fn execute(&mut self, tool: &str, args: &[String]) -> Result<Reply, String> {
                let i = self.next;
                let step = STEPS[i];
                self.next += 1;
                match step {
                    "init" => {
                        assert_eq!(tool, "git");
                        assert_eq!(args[..3], ["init", "--quiet", "--bare"]);
                        assert_eq!(args.len(), 4);
                        self.scratch = args[3].clone();
                        assert!(Path::new(&self.scratch).is_dir());
                    }
                    "push" => {
                        assert_eq!(tool, "git");
                        assert_eq!(
                            args,
                            [
                                "-C",
                                &self.scratch,
                                "-c",
                                "credential.helper=",
                                "-c",
                                "credential.helper=!gh auth git-credential",
                                "push",
                                &format!("--force-with-lease=refs/tags/content-123:{TAG_OID}"),
                                "https://github.com/org/repo.git",
                                ":refs/tags/content-123"
                            ]
                        );
                    }
                    "pending" | "replacement" => {
                        assert_eq!(tool, "gh");
                        assert_eq!(
                            args,
                            ["api", "--method", "POST", "graphql", "--input", "body.json"]
                        );
                    }
                    _ => {
                        assert_eq!(tool, "gh");
                        let annotation = format!("repos/org/repo/git/tags/{TAG_OID}");
                        let path = match step {
                            "reference" | "tag readback" => REFERENCE,
                            "annotation" => &annotation,
                            _ => RELEASE,
                        };
                        let method = if step == "delete" { "DELETE" } else { "GET" };
                        assert_eq!(args, ["api", "--method", method, path]);
                    }
                }
                if self.stop == Some(i) {
                    return Err(format!("command failed: {step}"));
                }
                let mut reply = self.gh.execute(tool, args)?;
                // The remote can apply a request even when the client reports failure.
                if matches!(step, "delete" | "push") {
                    reply.exit = 17;
                }
                Ok(reply)
            }
        }

        for stop in (0..STEPS.len()).map(Some).chain([None]) {
            let (temp, args) = request();
            let (publish, clean) = event_request(temp.path(), &args, "events");
            let mut gh = Github::default();
            publish_assets(&publish, &mut gh).unwrap();
            let mut trace = Trace {
                gh,
                stop,
                next: 0,
                scratch: String::new(),
            };
            let result = cleanup(&clean, &mut trace);
            if let Some(i) = stop {
                assert_eq!(result.unwrap_err(), format!("command failed: {}", STEPS[i]));
                assert_eq!(trace.next, i + 1);
            } else {
                result.unwrap();
                assert_eq!(trace.next, STEPS.len());
            }
            assert_eq!(trace.gh.deletions, u32::from(trace.next > 4));
            assert_eq!(trace.gh.ref_deletions, u32::from(trace.next > 10));
        }
    }

    #[test]
    fn cleanup_respects_ownership_and_requires_actual_disappearance() {
        for case in [
            "release remains",
            "tag remains",
            "other release message",
            "replacement after delete",
        ] {
            let (temp, args) = request();
            let (publish, clean) = event_request(temp.path(), &args, "events");
            let mut gh = Github::default();
            publish_assets(&publish, &mut gh).unwrap();
            gh.keep_release = case == "release remains";
            gh.keep_tag = case == "tag remains";
            gh.wrong_tag_message = case == "other release message";
            gh.replace_after_delete = case == "replacement after delete";
            let result = cleanup(&clean, &mut gh);
            match case {
                "release remains" => assert!(
                    result
                        .unwrap_err()
                        .contains("release 7 still exists after deletion (exit 0)")
                ),
                "tag remains" => assert!(
                    result
                        .unwrap_err()
                        .contains("owned tag still exists after compare-and-swap (exit 0)")
                ),
                _ => result.unwrap(),
            }
            assert_eq!(gh.deletions, 1);
            assert_eq!(gh.ref_deletions, 0);
            assert_eq!(gh.tag.as_deref(), Some(TAG_OID));
            if gh.replace_after_delete {
                assert!(gh.replacement && gh.draft == Some(true));
            }
        }
    }

    #[test]
    fn cleans_owned_release_and_tag_and_preserves_preexisting_moved_or_replaced_objects() {
        for case in [
            "owned",
            "preexisting",
            "moved",
            "moved-on-push",
            "replacement",
            "failed-publication",
            "wrong-scope",
        ] {
            let (temp, args) = request();
            let (with_events, clean) = event_request(temp.path(), &args, "events");
            let mut gh = Github::default();
            if case == "preexisting" {
                gh.tag = Some(OID.into());
            }
            gh.fail_patch = case == "failed-publication";
            assert_eq!(
                publish_assets(&with_events, &mut gh).is_ok(),
                !gh.fail_patch
            );
            let rows = events(&clean);
            assert_eq!(rows[0]["event"], "draft-create-requested");
            assert_eq!(rows[1]["release_id"], 7);
            assert_eq!(rows.len(), if case == "preexisting" { 2 } else { 3 });
            if case == "moved" {
                gh.tag = Some(OID.into());
            }
            gh.moved_on_push = case == "moved-on-push";
            gh.replacement = case == "replacement";
            if case == "wrong-scope" {
                let mut other = clean.clone();
                other[2] = "production".into();
                assert!(cleanup(&other, &mut gh).is_err());
                assert_eq!(gh.deletions, 0);
                continue;
            }
            cleanup(&clean, &mut gh).unwrap();
            cleanup(&clean, &mut gh).unwrap();
            assert_eq!(gh.deletions, u32::from(case != "replacement"));
            assert_eq!(
                gh.ref_deletions,
                u32::from(case == "owned" || case == "failed-publication")
            );
            if matches!(case, "moved" | "moved-on-push" | "preexisting") {
                assert_eq!(gh.tag.as_deref(), Some(OID));
            }
            if case == "replacement" {
                assert_eq!(gh.tag.as_deref(), Some(TAG_OID));
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn output_failures_are_independent_and_disable_only_failed_writers() {
    use chrono_host_release::process::write_streams;
    let mut errors = vec!["earlier".to_string()];
    let count = chrono_host_release::process::record_writes(
        &mut errors,
        4096,
        Some("retention: full".into()),
        Some("forwarding: closed".into()),
    );
    assert_eq!(count, 4096);
    assert_eq!(errors, ["earlier", "retention: full", "forwarding: closed"]);
    use std::cell::RefCell;
    let calls = RefCell::new(Vec::new());
    let mut file = Some(1u8);
    let mut sink = Some(2u8);
    let failed = write_streams(
        &mut file,
        &mut sink,
        |f| {
            calls.borrow_mut().push(f);
            Err("retention")
        },
        |s| {
            calls.borrow_mut().push(s);
            Err("forwarding")
        },
    );
    assert_eq!(*calls.borrow(), vec![1, 2]);
    assert_eq!(failed, (Some("retention"), Some("forwarding")));
    assert_eq!((file, sink), (None, None));
    let inactive = write_streams(
        &mut file,
        &mut sink,
        |_| -> Result<u8, &str> { panic!("retention already stopped") },
        |_| panic!("forwarding already stopped"),
    );
    assert_eq!(inactive, (None, None));
    let mut file = Some(3);
    let mut sink = Some(4);
    let mixed = write_streams(&mut file, &mut sink, |_| Err(5), |s| Ok(s + 1));
    assert_eq!((mixed, file, sink), ((Some(5), None), None, Some(5)));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn temporary_install_refreshes_each_verified_release_url() {
    use chrono_host_release::template_run::resolve_mise_tool;
    let tmp = tempfile::tempdir().unwrap();
    let assets=["one","two"].map(|name|json!({"name":name,"browser_download_url":format!("https://github.com/x/y/releases/download/v1.0.0-alpha.1/{name}"),"state":"uploaded","digest":format!("sha256:{}","a".repeat(64))}));
    let release = json!([{"tag_name":"v1.0.0-alpha.1","draft":false,"prerelease":true,"published_at":"2026-02-10","assets":assets}]);
    let path = tmp.path().join("page.json");
    fs::write(&path, serde_json::to_vec(&release).unwrap()).unwrap();
    let pages = [path.to_str().unwrap().to_owned()];
    let actual = resolve_mise_tool("tool", "x/y", "preview", "one", "two", &pages).unwrap();
    let fresh = chrono_host_release::template_run::render_install_tool(
        "tool", "x/y", "preview", "one", "two", &pages, true,
    )
    .unwrap();
    fs::write(tmp.path().join("empty page"), b"[]").unwrap();
    for (flag, expected) in [("--mise-tool", &actual), ("--fresh-mise-tool", &fresh)] {
        let mut args = vec![flag, "tool", "x/y", "preview", "one", "two"];
        let missing = install_cli(tmp.path(), &args, b"");
        assert_eq!(missing.status.code(), Some(2));
        assert_eq!(
            missing.stderr,
            b"expected at least one GitHub Release page\n"
        );
        assert!(missing.stdout.is_empty());
        args.extend(["empty page", "page.json"]);
        let out = install_cli(tmp.path(), &args, b"");
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        assert!(out.stderr.is_empty());
        assert_eq!(String::from_utf8(out.stdout).unwrap(), *expected);
        args[6] = "missing first page";
        let absent = install_cli(tmp.path(), &args, b"");
        assert_eq!(absent.status.code(), Some(2));
        assert!(absent.stdout.is_empty() && absent.stderr.starts_with(b"missing first page: "));
    }
    let mut fresh: toml::Value = toml::from_str(&fresh).unwrap();
    let baseline: toml::Value = toml::from_str(&actual).unwrap();
    let record = fresh["tools"]["http:tool"].as_table_mut().unwrap();
    assert_eq!(
        record.remove("headers").unwrap()["Cache-Control"].as_str(),
        Some("no-cache")
    );
    for (_, asset) in record
        .get_mut("platforms")
        .unwrap()
        .as_table_mut()
        .unwrap()
        .iter_mut()
    {
        let url = asset["url"]
            .as_str()
            .unwrap()
            .strip_suffix("?download={{ now() | date(format='%s') }}")
            .unwrap()
            .to_owned();
        asset["url"] = toml::Value::String(url);
    }
    assert_eq!(fresh, baseline);
}

#[test]
fn immutable_asset_upload_returns_the_verified_row_from_the_post_or_the_same_release() {
    use chrono_host_release::publication::{Commands, Reply, content::stage_asset};
    use serde_json::{Value, json};
    use std::{collections::VecDeque, fs, path::Path};

    struct Upload {
        replies: VecDeque<(i32, Value)>,
        original: std::path::PathBuf,
    }

    impl Commands for Upload {
        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            assert_eq!(program, "gh");
            if args[1] == "--method" {
                assert_eq!(args[2], "POST");
                assert_eq!(
                    args[3],
                    "https://uploads.github.com/repos/org/project/releases/73/assets?name=cache.tar.gz"
                );
                assert!(args.iter().any(|a| a == "Content-Length: 5"));
                let snapshot = Path::new(args.last().unwrap());
                assert_ne!(snapshot, self.original);
                assert_eq!(fs::read(snapshot).unwrap(), b"shard");
            } else {
                assert_eq!(
                    args,
                    &[
                        "api",
                        "--paginate",
                        "--slurp",
                        "repos/org/project/releases/73/assets?per_page=100"
                    ]
                );
            }
            let (exit, value) = self.replies.pop_front().expect("unexpected command");
            Ok(Reply {
                exit,
                stdout: serde_json::to_vec(&value).unwrap(),
            })
        }

        fn body(&mut self, _: &Value) -> Result<String, String> {
            panic!("no JSON request body")
        }
    }

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("input");
    fs::write(&path, b"shard").unwrap();
    let digest = "df3598cd66f1bb5bc4e2c17be89b7c7ecf0c81e53939f471a6b72db8d139edae";
    let args = [
        "org/project",
        "73",
        "cache.tar.gz",
        digest,
        path.to_str().unwrap(),
    ]
    .map(String::from);
    let row = json!({"id":51,"name":"cache.tar.gz","size":5,"state":"uploaded","digest":format!("sha256:{digest}")});
    let run = |replies: Vec<(i32, Value)>| {
        let mut gh = Upload {
            replies: replies.into(),
            original: path.clone(),
        };
        let result = stage_asset(&args, &mut gh);
        assert!(gh.replies.is_empty());
        result
    };
    assert_eq!(run(vec![(0, row.clone())]).unwrap(), row);
    assert_eq!(
        run(vec![
            (1, Value::Null),
            (0, json!([[{"name":"other"}],[row]]))
        ])
        .unwrap(),
        row
    );
    for (field, value) in [
        ("id", json!(0)),
        ("name", json!("other")),
        ("size", json!(4)),
        ("state", json!("starter")),
        ("digest", json!("sha256:bad")),
    ] {
        let mut wrong = row.clone();
        wrong[field] = value;
        assert!(run(vec![(0, wrong)]).is_err());
    }
    for pages in [json!([[]]), json!([[row], [row]]), json!([{}])] {
        assert!(run(vec![(1, Value::Null), (0, pages)]).is_err());
    }
    assert!(run(vec![(1, Value::Null), (1, Value::Null)]).is_err());
    fs::write(&path, b"changed").unwrap();
    assert!(run(vec![]).is_err());
}

#[cfg(not(verus_keep_ghost))]
fn scripted_cli(
    root: &Path,
    command: &str,
    args: &[&str],
    input: &[u8],
    calls: &[Value],
) -> std::process::Output {
    fs::write(root.join("mock.json"), serde_json::to_vec(calls).unwrap()).unwrap();
    fs::write(root.join("calls"), "0").unwrap();
    let out = run_cli(
        root,
        command,
        args,
        input,
        &[("TMPDIR", root.to_str().unwrap())],
    );
    assert_eq!(
        fs::read_to_string(root.join("calls")).unwrap(),
        calls.len().to_string(),
        "{command} {args:?}: {out:?}"
    );
    out
}

#[cfg(not(verus_keep_ghost))]
fn assert_publication_child_reaped(root: &Path) {
    let pid = fs::read_to_string(root.join("waiting-child"))
        .unwrap()
        .parse::<i32>()
        .unwrap();
    // Signal 0 observes process existence without sending a signal. A zombie
    // remains visible until the child is joined.
    unsafe extern "C" {
        fn kill(pid: i32, sig: i32) -> i32;
    }
    assert!(pid > 0);
    assert_eq!(unsafe { kill(pid, 0) }, -1, "child {pid} still exists");
    assert_eq!(std::io::Error::last_os_error().raw_os_error(), Some(3));
    assert!(!root.join("child-returned").exists());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publication_command_deadlines_reap_both_component_children_and_keep_the_first_error() {
    use std::time::{Duration, Instant};
    const SHA: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const TAG: &str = "v1.2.3";
    const REPO: &str = "org/repo";
    let endpoint = "repos/org/repo/git/ref/tags/v1.2.3";
    let explicit = [
        "--repository",
        REPO,
        "--source-sha",
        SHA,
        "--tag",
        TAG,
        "--binary",
        "chrono-tool",
        "--action-template",
        "unused",
    ];
    let copier = [
        "--copier-cli",
        "pin.py",
        "80",
        "--repository",
        REPO,
        "--source-sha",
        SHA,
        "--tag",
        TAG,
    ];
    let replay = |args: &[&str], argv: Value, stderr: &str, code: i32| {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        mock(root, "gh");
        let calls = [
            json!({"program":"gh","args":argv,"stdout":"{still incomplete",
            "stderr":"child stderr before timeout\n","hold_seconds":73}),
        ];
        let start = Instant::now();
        let out = scripted_cli(root, "publish-component-action", args, b"", &calls);
        let elapsed = start.elapsed();
        assert!(
            elapsed >= Duration::from_secs(59) && elapsed < Duration::from_secs(72),
            "{elapsed:?}: {out:?}"
        );
        assert_eq!(out.status.code(), Some(code));
        assert!(out.stdout.is_empty());
        assert_eq!(out.stderr, stderr.as_bytes());
        assert_publication_child_reaped(root);
        eprintln!(
            "publication child reaped in {:.2}s, CLI exit {code}",
            elapsed.as_secs_f64()
        );
    };
    std::thread::scope(|scope| {
        let native = scope.spawn(|| replay(&explicit, json!(["api","--method","GET",endpoint]),
            "child stderr before timeout\nE_RELEASE_PUBLICATION: GitHub command timed out after 60 seconds\n", 2));
        replay(
            &copier,
            json!(["api", endpoint]),
            "subprocess.TimeoutExpired: Command '['gh', 'api', 'repos/org/repo/git/ref/tags/v1.2.3']' timed out after 60 seconds\n",
            1,
        );
        native.join().unwrap();
    });
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publication_landing_deadline_stops_the_read_only_classifier_before_output() {
    use std::time::{Duration, Instant};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    mock(root, "gh");
    fs::write(
        root.join("event"),
        br#"{"pull_request":{"head":{"sha":"0123456789abcdef0123456789abcdef01234567"}}}"#,
    )
    .unwrap();
    fs::write(root.join("output"), b"existing=value\n").unwrap();
    let calls = [
        json!({"program":"gh", "args":["api","repos/org/repo/commits/0123456789abcdef0123456789abcdef01234567"],
        "stdout":"{incomplete", "stderr":"original commit diagnostic\n", "hold_seconds":43}),
    ];
    fs::write(root.join("mock.json"), serde_json::to_vec(&calls).unwrap()).unwrap();
    fs::write(root.join("calls"), "0").unwrap();
    let start = Instant::now();
    let out = run_cli(
        root,
        "classify-compatible-update",
        &[],
        b"",
        &[
            ("GITHUB_REPOSITORY", "org/repo"),
            ("GITHUB_EVENT_PATH", "event"),
            ("UPDATES", "[]"),
            ("GITHUB_OUTPUT", "output"),
        ],
    );
    let elapsed = start.elapsed();
    assert!(
        elapsed >= Duration::from_secs(29) && elapsed < Duration::from_secs(42),
        "{elapsed:?}: {out:?}"
    );
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());
    assert_eq!(out.stderr, b"original commit diagnostic\nE_RELEASE_PUBLICATION: GitHub command timed out after 30 seconds\n");
    assert_eq!(fs::read(root.join("calls")).unwrap(), b"1");
    assert_eq!(fs::read(root.join("output")).unwrap(), b"existing=value\n");
    assert_publication_child_reaped(root);
    eprintln!(
        "read-only commit child reaped in {:.2}s",
        elapsed.as_secs_f64()
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publication_template_routes_http_diagnostics_and_preserves_a_signalled_child() {
    const SHA: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    mock(root, "gh");
    let run = |args: &[&str], calls: &[Value]| {
        fs::write(root.join("mock.json"), serde_json::to_vec(calls).unwrap()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let vars = [
            ("MODE", "preview"),
            ("TAG", "v1.2.3-alpha.1"),
            ("SOURCE_SHA", SHA),
            ("GITHUB_REPOSITORY", "org/repo"),
            ("GH_TOKEN", "fixture"),
            ("DIST", "dist"),
        ];
        let out = run_cli(root, "publish-template-release", args, b"", &vars);
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls.len().to_string()
        );
        out
    };
    let config = json!({"program":"gh","args":["api",format!("repos/org/repo/contents/.chrono-harness/release.json?ref={SHA}")],
        "stdout":json!({"content":encode_content(br#"{"kind":"copier"}"#)}).to_string(),"stderr":"original config diagnostic\n"});
    let reply = json!({"program":"gh","args":["api","--method","GET","repos/org/repo/releases/tags/v1.2.3-alpha.1","--include"],
        "stdout":"HTTP/2 403 Forbidden\r\n\r\n{\"message\":\"different access\"}","stderr":"original HTTP diagnostic\n","exit":1});
    let direct = run(&[], &[config.clone(), reply.clone()]);
    let quiet = run(&["--copier-cli"], &[config.clone(), reply]);
    for (out, code, expected) in [
        (
            direct,
            2,
            concat!(
                "original config diagnostic\noriginal HTTP diagnostic\n",
                "HTTP/2 403 Forbidden (GET releases/tags/v1.2.3-alpha.1): \"{\\\"message\\\":\\\"different access\\\"}\"\n"
            ),
        ),
        (
            quiet,
            1,
            concat!(
                "original config diagnostic\n",
                "urllib.error.HTTPError: HTTP Error 403: Forbidden (GET releases/tags/v1.2.3-alpha.1): '{\"message\":\"different access\"}'\n"
            ),
        ),
    ] {
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        assert!(out.stdout.is_empty());
        assert_eq!(String::from_utf8(out.stderr).unwrap(), expected);
    }
    let mut signal = config;
    signal["abort"] = json!(true);
    signal["stdout"] = json!("bad JSON does not replace the exit");
    let out = run(&["--copier-cli"], &[signal]);
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());
    assert_eq!(
        String::from_utf8(out.stderr).unwrap(),
        format!(
            "original config diagnostic\nsubprocess.CalledProcessError: Command '['gh', 'api', 'repos/org/repo/contents/.chrono-harness/release.json?ref={SHA}']' returned non-zero exit status -1.\n"
        )
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publication_template_enforces_the_http_deadline_in_both_cli_modes() {
    use std::time::{Duration, Instant};
    const SHA: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    let run = |copier: bool| {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        mock(root, "gh");
        let calls = [
            json!({"program":"gh","args":["api",format!("repos/org/repo/contents/.chrono-harness/release.json?ref={SHA}")],
                "stdout":json!({"content":encode_content(br#"{"kind":"copier"}"#)}).to_string(),
                "stderr":"fixed config diagnostic\n"}),
            json!({"program":"gh","args":["api","--method","GET","repos/org/repo/releases/tags/v1.2.3-alpha.1","--include"],
                "stdout":"HTTP/2 403 Forbidden\r\n\r\n{","stderr":"HTTP child diagnostic\n","hold_seconds":56}),
        ];
        fs::write(root.join("mock.json"), serde_json::to_vec(&calls).unwrap()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let args: &[&str] = if copier { &["--copier-cli"] } else { &[] };
        let vars = [
            ("MODE", "preview"),
            ("TAG", "v1.2.3-alpha.1"),
            ("SOURCE_SHA", SHA),
            ("GITHUB_REPOSITORY", "org/repo"),
            ("GH_TOKEN", "fixture"),
            ("DIST", "dist"),
        ];
        let start = Instant::now();
        let out = run_cli(root, "publish-template-release", args, b"", &vars);
        let elapsed = start.elapsed();
        assert!(
            elapsed >= Duration::from_secs(44) && elapsed < Duration::from_secs(55),
            "{elapsed:?}: {out:?}"
        );
        assert_eq!(out.status.code(), Some(if copier { 1 } else { 2 }));
        assert!(out.stdout.is_empty());
        let expected = if copier {
            "fixed config diagnostic\nValueError: E_RELEASE_PUBLICATION: GitHub command timed out after 45 seconds\n"
        } else {
            "fixed config diagnostic\nHTTP child diagnostic\nE_RELEASE_PUBLICATION: GitHub command timed out after 45 seconds\n"
        };
        assert_eq!(out.stderr, expected.as_bytes());
        assert_eq!(fs::read(root.join("calls")).unwrap(), b"2");
        assert_publication_child_reaped(root);
    };
    std::thread::scope(|scope| {
        let native = scope.spawn(|| run(false));
        run(true);
        native.join().unwrap();
    });
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn template_publication_preserves_separator_priority_and_the_http_first_error() {
    const SHA: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    mock(root, "gh");
    let config = json!({"program":"gh","args":["api",format!("repos/org/repo/contents/.chrono-harness/release.json?ref={SHA}")],
        "stdout":json!({"content":encode_content(br#"{"kind":"copier"}"#)}).to_string()});
    let vars = [
        ("MODE", "preview"),
        ("TAG", "v1.2.3-alpha.7"),
        ("SOURCE_SHA", SHA),
        ("DIST", "dist"),
        ("GITHUB_REPOSITORY", "org/repo"),
        ("GH_TOKEN", "fixture"),
    ];
    let get = |endpoint: &str, stdout: &str, exit| {
        json!({"program":"gh","args":["api","--method","GET",format!("repos/org/repo/{endpoint}"),"--include"],
            "stdout":stdout,"exit":exit})
    };
    let tag = "releases/tags/v1.2.3-alpha.7";
    let cases = [
        (
            vec![get(
                tag,
                "HTTP/2 403 Forbidden\n\nignored header\r\n\r\nchosen\r\n\r\ntail",
                1,
            )],
            "HTTP/2 403 Forbidden (GET releases/tags/v1.2.3-alpha.7): \"chosen\\r\\n\\r\\ntail\"\n",
        ),
        (
            vec![get(tag, "HTTP/2 200 OK\n\nnot json", 17)],
            "HTTP/2 200 OK (GET releases/tags/v1.2.3-alpha.7): \"not json\"\n",
        ),
        (
            vec![get(tag, "no HTTP delimiter", 23)],
            "gh api GET releases/tags/v1.2.3-alpha.7 exited 23 without an HTTP response\n",
        ),
        (
            vec![
                get(tag, "HTTP/2 404 Not Found\n\nnot json", 1),
                get(
                    "releases?per_page=100&page=1",
                    "HTTP/2 404 Not Found\r\n\r\nrequired page",
                    1,
                ),
            ],
            "HTTP/2 404 Not Found (GET releases?per_page=100&page=1): \"required page\"\n",
        ),
    ];
    for (calls, diagnostic) in cases {
        let calls = [vec![config.clone()], calls].concat();
        fs::write(root.join("mock.json"), serde_json::to_vec(&calls).unwrap()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let out = run_cli(root, "publish-template-release", &[], b"", &vars);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty());
        assert_eq!(out.stderr, diagnostic.as_bytes());
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls.len().to_string(),
            "{out:?}"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn template_promotion_downloads_only_the_checked_preview_and_preserves_transfer_failure() {
    const SHA: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const PREVIEW: &str = "v1.2.3-alpha.7";
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    mock(root, "gh");
    let config = json!({"program":"gh","args":["api",format!("repos/org/repo/contents/.chrono-harness/release.json?ref={SHA}")],
        "stdout":json!({"content":encode_content(br#"{"kind":"binary","binary":"product"}"#)}).to_string()});
    let include = |path: &str, status: &str, body: Value, exit: i32| {
        json!({"program":"gh","args":["api","--method","GET",format!("repos/org/repo/{path}"),"--include"],
            "stdout":format!("HTTP/2 {status}\r\n\r\n{body}"),"exit":exit})
    };
    let prefix = [
        config,
        include("releases/tags/v1.2.3", "404 Not Found", Value::Null, 1),
        include("releases?per_page=100&page=1", "200 OK", json!([]), 0),
    ];
    let vars = [
        ("MODE", "stable"),
        ("TAG", "v1.2.3"),
        ("PREVIEW", PREVIEW),
        ("SOURCE_SHA", SHA),
        ("DIST", "dist"),
        ("GITHUB_REPOSITORY", "org/repo"),
        ("GH_TOKEN", "fixture"),
    ];
    let reference = |sha: &str| {
        include(
            "git/ref/tags/v1.2.3-alpha.7",
            "200 OK",
            json!({"ref":"refs/tags/v1.2.3-alpha.7","object":{"type":"commit","sha":sha}}),
            0,
        )
    };
    for (sha, expected) in [
        (
            "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
            "reference refs/tags/v1.2.3-alpha.7 does not identify the selected commit\n",
        ),
        (SHA, "transport diagnostic\ngh release exited 23\n"),
    ] {
        let mut calls = prefix.to_vec();
        calls.push(reference(sha));
        if sha == SHA {
            calls.push(json!({"program":"gh","args":["release","download",PREVIEW,"--dir","dist","--repo","org/repo"],
                "stdout":"partial download\n","stderr":"transport diagnostic\n","exit":23}));
        }
        fs::write(root.join("mock.json"), serde_json::to_vec(&calls).unwrap()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let out = run_cli(root, "publish-template-release", &[], b"", &vars);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert_eq!(out.stderr, expected.as_bytes());
        assert_eq!(
            out.stdout,
            if sha == SHA {
                &b"partial download\n"[..]
            } else {
                &b""[..]
            }
        );
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls.len().to_string()
        );
        assert!(fs::read_dir(root.join("dist")).unwrap().next().is_none());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publication_asset_and_qualification_cli_keep_their_payloads_and_owned_target() {
    const SOURCE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const PIN: &str = "f16d05ec6b29248d2c61adb1e9263f78e4f7bace1b955014a2d17872cfe4064d";
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    mock(root, "gh");
    fs::write(root.join("asset"), b"fixture").unwrap();
    let staged = json!({"id":47,"name":"pack.zip","state":"uploaded","size":7,"digest":format!("sha256:{PIN}"),"checksum":"decoy"});
    let upload = json!({"program":"gh","args":["api","--method","POST",
        "https://uploads.github.com/repos/org/repo/releases/73/assets?name=pack.zip",
        "-H","Content-Type: application/octet-stream","-H","Content-Length: 7","--input","<input>"],
        "input_bytes":"fixture","stdout":staged.to_string()});
    let args = ["org/repo", "73", "pack.zip", PIN, "asset"];
    let out = scripted_cli(root, "stage-release-asset", &args, b"", &[upload]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert!(out.stderr.is_empty());
    assert_eq!(
        serde_json::from_slice::<Value>(&out.stdout).unwrap(),
        staged
    );
    fs::write(root.join("asset"), b"changed").unwrap();
    let out = scripted_cli(root, "stage-release-asset", &args, b"", &[]);
    assert_eq!(out.status.code(), Some(2));
    assert!(out.stdout.is_empty());
    assert_eq!(
        out.stderr,
        b"E_RELEASE_PUBLICATION: local asset SHA-256 differs\n"
    );

    let download = json!({"program":"gh","args":["release","download","v0.2.1","--repo","org/repo","--pattern","tool","--dir","./payload"],
        "created_file":"payload/tool","created_bytes":"fixture","stdout":"download stdout\n","stderr":"download stderr\n"});
    fs::write(root.join("github.env"), b"kept=value\n").unwrap();
    fs::write(
        root.join("mock.json"),
        serde_json::to_vec(&[download]).unwrap(),
    )
    .unwrap();
    fs::write(root.join("calls"), "0").unwrap();
    let vars = [
        ("GITHUB_REPOSITORY", "org/repo"),
        ("ASSET", "tool"),
        ("PREFIX", "qualify"),
        ("VERSION", "v0.2.1"),
        ("SHA256", PIN),
        ("GITHUB_RUN_ID", "123"),
        ("GITHUB_RUN_ATTEMPT", "7"),
        ("GITHUB_ENV", "github.env"),
    ];
    let out = run_cli(root, "qualify-publication", &["prepare"], b"", &vars);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(out.stdout, b"download stdout\npayload/tool: OK\n");
    assert_eq!(out.stderr, b"download stderr\n");
    assert_eq!(
        fs::read(root.join("github.env")).unwrap(),
        b"kept=value\nTAG=qualify-123-7\n"
    );
    assert_eq!(fs::read(root.join("calls")).unwrap(), b"1");
    assert_eq!(fs::read(root.join("payload/tool")).unwrap(), b"fixture");

    let started = format!("{SOURCE}");
    let tag = "qualify-123-7";
    let intent = json!({"event":"draft-create-requested","repository":"org/repo","tag":tag,"target_commit":SOURCE});
    let created = json!({"event":"draft-created","repository":"org/repo","tag":tag,"target_commit":SOURCE,"release_id":47});
    let log = format!("{intent}\n{created}\n");
    fs::write(root.join("ownership.jsonl"), log.as_bytes()).unwrap();
    let lookup = json!({"program":"gh","args":["api","--method","POST","graphql","--input","<input>"],
        "input":{"query":"query($owner:String!,$repo:String!,$tag:String!){repository(owner:$owner,name:$repo){release(tagName:$tag){databaseId}}}",
            "variables":{"owner":"org","repo":"repo","tag":tag}},
        "stdout":"{\"data\":{\"repository\":{\"release\":{\"databaseId\":51}}}}"});
    let new_release = json!({"program":"gh","args":["api","--method","GET","repos/org/repo/releases/51"],
        "stdout":json!({"id":51,"tag_name":tag,"target_commitish":SOURCE,"draft":false}).to_string()});
    let args = ["ownership.jsonl", "org/repo", "qualify", started.as_str()];
    let out = scripted_cli(
        root,
        "cleanup-created-assets",
        &args,
        b"",
        &[lookup, new_release],
    );
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert!(out.stdout.is_empty() && out.stderr.is_empty());
    assert_eq!(
        fs::read(root.join("ownership.jsonl")).unwrap(),
        log.as_bytes()
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publication_download_failure_precedes_validation_and_readback() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    mock(root, "gh");
    fs::write(root.join("pack.zip"), b"fixture").unwrap();
    let release = json!({"id":47,"tag_name":"content-123","draft":false});
    let calls = [
        json!({"program":"gh","args":["api","--method","POST","graphql","--input","<input>"],
            "input":{"query":"query($owner:String!,$repo:String!,$tag:String!){repository(owner:$owner,name:$repo){release(tagName:$tag){databaseId}}}",
                "variables":{"owner":"org","repo":"repo","tag":"content-123"}},
            "stdout":"{\"data\":{\"repository\":{\"release\":{\"databaseId\":47}}}}"}),
        json!({"program":"gh","args":["api","--method","GET","repos/org/repo/releases/47"],"stdout":release.to_string()}),
        json!({"program":"gh","args":["api","--method","GET","repos/org/repo/releases/47/assets?per_page=100"],
            "stdout":json!([{"id":9,"name":"pack.zip","state":"uploaded","size":7,
                "digest":"sha256:f16d05ec6b29248d2c61adb1e9263f78e4f7bace1b955014a2d17872cfe4064d"}]).to_string()}),
        json!({"program":"gh","args":["api","repos/org/repo/releases/assets/9","-H","Accept: application/octet-stream"],
            "stdout":"partial","stderr":"original download error\n","exit":23}),
    ];
    let args = [
        "org/repo",
        "content-123",
        "dev",
        "pack.zip",
        "--",
        "unreachable-validator",
        "{dir}",
    ];
    let out = scripted_cli(root, "publish-assets", &args, b"", &calls);
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(out.stdout.is_empty());
    assert_eq!(
        out.stderr,
        b"original download error\nE_RELEASE_PUBLICATION: asset download failed: exit status: 23\n"
    );
    assert_eq!(fs::read(root.join("pack.zip")).unwrap(), b"fixture");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publication_qualification_and_cleanup_cli_bind_the_recorded_target() {
    const TARGET: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const CONSUMER: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    const REF_OID: &str = "cccccccccccccccccccccccccccccccccccccccc";
    const PIN: &str = "f16d05ec6b29248d2c61adb1e9263f78e4f7bace1b955014a2d17872cfe4064d";
    const TAG: &str = "qualify-123-7";
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    mock(root, "gh");
    mock(root, "git");
    fs::create_dir(root.join("payload")).unwrap();
    mock(&root.join("payload"), "tool");
    let intent = json!({"event":"draft-create-requested","repository":"org/repo","tag":TAG,"target_commit":TARGET});
    let created = json!({"event":"draft-created","repository":"org/repo","tag":TAG,"target_commit":TARGET,"release_id":47});
    let reference = json!({"event":"tag-created","repository":"org/repo","tag":TAG,"target_commit":TARGET,"release_id":47,"ref_oid":REF_OID});
    let log = format!("{intent}\n{created}\n{reference}\n");
    let journal = root.join("ownership.jsonl");
    fs::write(&journal, &log).unwrap();
    let vars = [
        ("GITHUB_REPOSITORY", "org/repo"),
        ("ASSET", "tool"),
        ("PREFIX", "qualify"),
        ("SHA256", PIN),
        ("TAG", TAG),
        ("TARGET_COMMIT", TARGET),
        ("GITHUB_SHA", CONSUMER),
    ];
    let run = |step: &str, env: &[(&str, &str)], calls: &[Value]| {
        fs::write(root.join("mock.json"), serde_json::to_vec(calls).unwrap()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let out = run_cli(root, "qualify-publication", &[step], b"", env);
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls.len().to_string(),
            "{out:?}"
        );
        assert_eq!(fs::read(&journal).unwrap(), log.as_bytes());
        out
    };
    let asset =
        json!({"id":6,"name":"tool","state":"uploaded","size":7,"digest":format!("sha256:{PIN}")});
    let release = json!({"id":47,"tag_name":TAG,"draft":false,"assets":[asset]});
    let metadata = json!({"program":"gh","args":["api","repos/org/repo/releases/47"],
        "stdout":release.to_string(),"stderr":"release observation\n"});
    let download = json!({"program":"gh","args":["api","-H","Accept: application/octet-stream","repos/org/repo/releases/assets/6"],
        "stdout":"fixture","stderr":"download observation\n"});
    let missing = run("readback", &vars[..5], &[]);
    assert_eq!(missing.status.code(), Some(1));
    assert!(missing.stdout.is_empty());
    assert_eq!(
        missing.stderr,
        b"E_RELEASE_PUBLICATION: environment variable not found\n"
    );
    assert!(!root.join("release.json").exists());
    let mut failed = metadata.clone();
    failed["exit"] = json!(27);
    failed["stdout"] = json!("partial release document");
    let out = run("readback", &vars, &[failed]);
    assert_eq!(out.status.code(), Some(27));
    assert!(out.stdout.is_empty());
    assert_eq!(out.stderr, b"release observation\n");
    assert_eq!(
        fs::read(root.join("release.json")).unwrap(),
        b"partial release document"
    );
    assert!(!root.join("downloaded").exists());
    let out = run("readback", &vars, &[metadata, download]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(
        out.stdout,
        format!("downloaded: OK\nasset_id=6 sha256={PIN} consumer={CONSUMER}\n").as_bytes()
    );
    assert_eq!(out.stderr, b"release observation\ndownload observation\n");
    assert_eq!(fs::read(root.join("downloaded")).unwrap(), b"fixture");
    let cleanup_child = json!({"program":"payload/tool","args":["cleanup-created-assets","./ownership.jsonl","org/repo","qualify",TARGET],
        "stdout":"cleanup outcome\n","stderr":"cleanup child diagnostic\n","exit":8});
    let out = run("cleanup", &vars, &[cleanup_child]);
    assert_eq!(out.status.code(), Some(8), "{out:?}");
    assert_eq!(out.stdout, format!("{log}cleanup outcome\n").as_bytes());
    assert_eq!(out.stderr, b"cleanup child diagnostic\n");

    let read = |endpoint: &str, row: Value| json!({"program":"gh","args":["api","--method","GET",endpoint],"stdout":row.to_string()});
    let absent = |endpoint: &str| json!({"program":"gh","args":["api","--method","GET",endpoint],"stdout":"{\"status\":\"404\",\"message\":\"Not Found\"}","exit":1});
    let lookup = |row: Value| {
        json!({"program":"gh","args":["api","--method","POST","graphql","--input","<input>"],
            "input":{"query":"query($owner:String!,$repo:String!,$tag:String!){repository(owner:$owner,name:$repo){release(tagName:$tag){databaseId}}}",
                "variables":{"owner":"org","repo":"repo","tag":TAG}},
            "stdout":json!({"data":{"repository":{"release":row}}}).to_string()})
    };
    let release_path = "repos/org/repo/releases/47";
    let tag_path = "repos/org/repo/git/ref/tags/qualify-123-7";
    let candidate =
        json!({"id":47,"tag_name":TAG,"target_commitish":TARGET,"draft":false,"prerelease":true});
    let cleanup = ["ownership.jsonl", "org/repo", "qualify", TARGET];
    let mut malformed = candidate.clone();
    malformed["draft"] = json!("false");
    let out = scripted_cli(
        root,
        "cleanup-created-assets",
        &cleanup,
        b"",
        &[
            lookup(json!({"databaseId":47})),
            read(release_path, malformed),
        ],
    );
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(out.stdout.is_empty());
    assert_eq!(
        out.stderr,
        b"E_RELEASE_PUBLICATION: invalid release visibility\n"
    );
    let trace = vec![
        lookup(json!({"databaseId":47})),
        read(release_path, candidate.clone()),
        read(release_path, candidate),
        json!({"program":"gh","args":["api","--method","DELETE",release_path],"stdout":""}),
        absent(release_path),
        lookup(Value::Null),
        read(
            tag_path,
            json!({"ref":"refs/tags/qualify-123-7","object":{"type":"tag","sha":REF_OID}}),
        ),
        read(
            &format!("repos/org/repo/git/tags/{REF_OID}"),
            json!({"tag":TAG,"sha":REF_OID,"object":{"type":"commit","sha":TARGET},"message":"Verified assets for GitHub release 47\n"}),
        ),
        json!({"program":"git","args":["init","--quiet","--bare","<history>"],"stdout":""}),
        json!({"program":"git","args":["-C","<history>","-c","credential.helper=","-c","credential.helper=!gh auth git-credential",
            "push",format!("--force-with-lease=refs/tags/qualify-123-7:{REF_OID}"),"https://github.com/org/repo.git",":refs/tags/qualify-123-7"],"stdout":""}),
        absent(tag_path),
    ];
    let out = scripted_cli(root, "cleanup-created-assets", &cleanup, b"", &trace);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert!(out.stdout.is_empty() && out.stderr.is_empty());
    assert_eq!(fs::read(journal).unwrap(), log.as_bytes());
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn source_tag_history_follows_the_pinned_first_parent_across_shallow_boundaries() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    mock(root, "git");
    mock(root, "gh");
    let endpoint = "https://github.com/example/host.git";
    // 130 mainline commits and a merge. A tag on its other parent must never be emitted.
    let oid = |n: u32| format!("{n:040x}");
    let first = oid(1);
    let tip = oid(132);
    let side = oid(131);
    let chain = std::iter::once(tip.clone())
        .chain((1..=130).rev().map(oid))
        .collect::<Vec<_>>();
    let listing = format!(
        "{first}\trefs/tags/cache-{first}\n{side}\trefs/tags/cache-other\n{side}\trefs/tags/cache-{side}\n{tip}\trefs/tags/cache-{tip}\n"
    );
    let git = |args: Value, stdout: &str| json!({"program":"git","args":args,"stdout":stdout});
    let advertised = |prefix: &str, output: &str| {
        vec![
            git(
                json!(["check-ref-format", format!("refs/tags/{prefix}{}", oid(0))]),
                "",
            ),
            git(json!(["check-ref-format", "refs/heads/dev"]), ""),
            git(
                json!([
                    "-c",
                    "protocol.version=2",
                    "ls-remote",
                    "--tags",
                    endpoint,
                    format!("refs/tags/{prefix}*")
                ]),
                output,
            ),
        ]
    };
    let branch = |protected: bool| {
        json!({"program":"gh","args":["api","repos/example/host/branches/dev"],
        "stdout":json!({"protected":protected,"commit":{"sha":tip}}).to_string()})
    };
    let run = |prefix, input: &[u8], calls: &[Value]| {
        let mut expected = calls.to_vec();
        for call in &mut expected {
            if call["args"][0] == "-C" {
                call["environment"] = json!({
                    "GIT_DIR":null,"GIT_COMMON_DIR":null,"GIT_WORK_TREE":null,
                    "HISTORY_TEST_ENV":"preserved"
                });
            }
        }
        fs::write(
            root.join("mock.json"),
            serde_json::to_vec(&expected).unwrap(),
        )
        .unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let out = run_cli(
            root,
            "source-tag-history",
            &["example/host", "dev", prefix],
            input,
            &[
                ("TMPDIR", root.to_str().unwrap()),
                ("GIT_DIR", "unrelated.git"),
                ("GIT_COMMON_DIR", "unrelated-common"),
                ("GIT_WORK_TREE", "unrelated-tree"),
                ("HISTORY_TEST_ENV", "preserved"),
            ],
        );
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls.len().to_string(),
            "{out:?}"
        );
        out
    };
    let mut calls = advertised("cache-", &listing);
    calls.push(branch(true));
    calls.push(git(
        json!(["-C", "<history>", "init", "--bare", "--quiet"]),
        "",
    ));
    let fetch = |depth| {
        git(
            json!([
                "-C",
                "<history>",
                "fetch",
                "--quiet",
                "--no-tags",
                "--filter=tree:0",
                format!("--depth={depth}"),
                endpoint,
                tip
            ]),
            "",
        )
    };
    let history = |rows: &[String]| {
        git(
            json!(["-C", "<history>", "rev-list", "--first-parent", tip]),
            &format!("{}\n", rows.join("\n")),
        )
    };
    let mut shallow = fetch(128);
    shallow["shallow"] = json!(format!("{}\n", chain[127]));
    calls.extend([shallow, history(&chain[..128])]);
    let first_only = run("cache-", b"", &calls);
    assert_eq!(first_only.status.code(), Some(0), "{first_only:?}");
    assert!(first_only.stderr.is_empty());
    assert_eq!(first_only.stdout, format!("{tip}\n").as_bytes());

    // With failed stdin, an earlier broken output must still be the reported
    // failure. The test CLI can resolve only the scripted Rust executables.
    for broken in [false, true] {
        use std::process::{Command, Stdio};
        fs::write(root.join("mock.json"), serde_json::to_vec(&calls).unwrap()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let mut cli = Command::new(std::env::var_os("CHRONO_HOST_RELEASE_TEST_EXE").unwrap());
        cli.env_clear()
            .env("PATH", root)
            .env("TMPDIR", root)
            .current_dir(root)
            .args(["source-tag-history", "example/host", "dev", "cache-"])
            .stdin(fs::File::open(root).unwrap());
        if broken {
            let (reader, writer) = std::io::pipe().unwrap();
            drop(reader);
            cli.stdout(Stdio::from(writer));
        }
        let out = cli.output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        let errno = if broken { 32 } else { 21 };
        let error = std::io::Error::from_raw_os_error(errno);
        assert_eq!(out.stderr, format!("{error}\n").as_bytes());
        if broken {
            assert!(out.stdout.is_empty());
        } else {
            assert_eq!(out.stdout, first_only.stdout);
        }
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls.len().to_string()
        );
        assert!(!Path::new(&fs::read_to_string(root.join("history")).unwrap()).exists());
    }
    // No outstanding tags means the final line must not request another byte.
    let one = |id: &str| {
        let mut script = advertised("cache-", &format!("{id}\trefs/tags/cache-{id}\n"));
        script.extend_from_slice(&calls[3..5]);
        script
    };
    let mut last = one(&tip);
    last.extend([fetch(128), history(&chain[..1])]);
    let done = run("cache-", b"x", &last);
    assert_eq!(done.status.code(), Some(0), "{done:?}");
    assert_eq!(done.stdout, first_only.stdout);
    assert!(done.stderr.is_empty());

    // An unmerged source is not an error. A shallow side parent cannot
    // require deepening the pinned first-parent chain.
    for boundary in [None, Some(side.as_str())] {
        let mut absent = one(&side);
        let mut page = fetch(128);
        if let Some(oid) = boundary {
            page["shallow"] = json!(format!("{oid}\n"));
        }
        absent.extend([page, history(&chain[..2])]);
        let none = run("cache-", b"x", &absent);
        assert_eq!(none.status.code(), Some(0), "{none:?}");
        assert!(none.stdout.is_empty() && none.stderr.is_empty());
    }
    let mut missing = one(&side);
    let mut page = fetch(128);
    page["shallow"] = json!(format!("{side}\n"));
    missing.extend([
        page,
        git(
            json!(["-C", "<history>", "rev-list", "--first-parent", tip]),
            "",
        ),
    ]);
    let empty_chain = run("cache-", b"", &missing);
    assert_eq!(empty_chain.status.code(), Some(2));
    assert!(empty_chain.stdout.is_empty());
    assert_eq!(empty_chain.stderr, b"empty first-parent history\n");
    let invalid = run("cache-", b"x", &calls);
    assert_eq!(invalid.status.code(), Some(2));
    assert_eq!(invalid.stdout, first_only.stdout);
    assert_eq!(
        invalid.stderr,
        b"expected a newline to request the next source\n"
    );

    let mut deep = fetch(256);
    deep["shallow"] = json!("");
    calls.extend([deep, history(&chain)]);
    let ok = run("cache-", b"\n\n", &calls);
    assert_eq!(ok.status.code(), Some(0), "{ok:?}");
    assert!(ok.stderr.is_empty());
    assert_eq!(ok.stdout, format!("{tip}\n{first}\n").as_bytes());
    calls.pop();
    let failed = calls.last_mut().unwrap();
    failed["exit"] = json!(23);
    failed["stderr"] = json!("fetch refused");
    failed["stdout"] = json!(format!("{first}\n"));
    let partial = run("cache-", b"\n", &calls);
    assert_eq!(partial.status.code(), Some(2));
    assert_eq!(partial.stdout, first_only.stdout);
    assert!(partial.stderr.ends_with(b"fetch refused\n"));
    let mut undecodable = calls[..calls.len() - 1].to_vec();
    undecodable.extend([fetch(256), history(&chain)]);
    undecodable.last_mut().unwrap()["stdout_bytes"] = json!([255]);
    let out = run("cache-", b"\n", &undecodable);
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert_eq!(out.stdout, first_only.stdout);
    assert_eq!(
        out.stderr,
        b"invalid utf-8 sequence of 1 bytes from index 0\n"
    );
    let missing_git = tempfile::tempdir().unwrap();
    let launch = run_cli(
        missing_git.path(),
        "source-tag-history",
        &["example/host", "dev", "cache-"],
        b"",
        &[],
    );
    assert_eq!(launch.status.code(), Some(2), "{launch:?}");
    assert!(launch.stdout.is_empty());
    let missing = std::io::Error::from_raw_os_error(2);
    assert!(
        launch.stderr.ends_with(format!(": {missing}\n").as_bytes()),
        "{launch:?}"
    );
    let mut unprotected = advertised("cache-", &listing);
    unprotected.push(branch(false));
    let refused = run("cache-", b"", &unprotected);
    assert_eq!(refused.status.code(), Some(2));
    assert!(refused.stdout.is_empty());
    assert_eq!(
        refused.stderr,
        b"expected a protected branch with a fixed commit\n"
    );
    let empty = run("absent-", b"", &advertised("absent-", ""));
    assert!(empty.status.success() && empty.stdout.is_empty() && empty.stderr.is_empty());
    for invalid in [
        format!("{tip}\trefs/tags/cache-{first}\n"),
        format!(
            "{}\trefs/tags/cache-{first}\n{first}\trefs/tags/cache-{first}^{{}}\n",
            oid(133)
        ),
        format!("{first}\trefs/tags/cache-{first}^{{}}\n"),
    ] {
        let out = run("cache-", b"", &advertised("cache-", &invalid));
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
        assert!(
            out.stderr
                .starts_with(b"tag differs from its source: refs/tags/cache-")
        );
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn release_document_observes_status_time_and_tag_on_the_cli() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    // Only the observer runs. Its gh input needs a distinct file identity,
    // so keep that digest input small within the 100 ms request budget.
    fs::copy(
        env!("CARGO_BIN_EXE_chrono-release-query-mock"),
        root.join("chrono-harness"),
    )
    .unwrap();
    fs::write(root.join("gh"), b"gh fixture").unwrap();
    let reply = |exit: i32, stdout: &str, max_ms: u64| {
        json!({
            "program":"gh","args":["api","--include","--hostname","github.com","repos/example/host/releases/tags/r%2Fv1"],
            "exit":exit,"stdout":stdout,"stderr":"","max_ms":max_ms
        })
    };
    let document = r#"{"tag_name":"r/v1"}"#;
    let over_budget = "GitHub rate limit exceeds release read budget\n";
    for (exit, raw, expected, diagnostic) in [
        (
            0,
            "HTTP/2.0 200 OK\r\nETag: 3\r\n\r\n{\"tag_name\":\"r/v1\"}",
            document,
            "",
        ),
        (1, "HTTP/2.0 404 Not Found\n\n{}", "null\n", ""),
        (
            0,
            "HTTP/2.0 200 OK\n\n{\"tag_name\":\"other\"}",
            "",
            "release tag differs from request\n",
        ),
        (
            1,
            "HTTP/2.0 403 Forbidden\n\n{}",
            "",
            "gh release request failed (HTTP 403, exit 1)\n",
        ),
        (
            1,
            "HTTP/2.0 429 Rate limit\nRetry-After: 50\n\n{}",
            "",
            over_budget,
        ),
        (
            1,
            "HTTP/2.0 429 Rate limit\nRetry-After: 50\nretry-after: bad\n\n{}",
            "",
            over_budget,
        ),
        (
            0,
            "not HTTP\nHTTP/2.0 200\n\n{}",
            "",
            "invalid GitHub response status\n",
        ),
        (
            0,
            "HTTP/2.0 200\n \n\n{}",
            "",
            "invalid GitHub response header\n",
        ),
        (
            0,
            "HTTP/2.0 200\nHeader: value\n",
            "",
            "incomplete GitHub response headers\n",
        ),
        (
            0,
            "HTTP/2.0 200\r\nHeader: \tvalue \r\n\n \t{\"tag_name\":\"r/v1\"}\r\n",
            " \t{\"tag_name\":\"r/v1\"}\r\n",
            "",
        ),
        (
            1,
            "HTTP/2.0 429 Busy\nDate: Fri, 01 Jan 2021 00:00:00 GMT\nRetry-After: 1\nX-RateLimit-Remaining: 0\nX-RateLimit-Reset: 1609459230\n\n{}",
            "",
            over_budget,
        ),
        (
            1,
            "HTTP/2.0 429 Busy\nRetry-After: bad\nX-RateLimit-Remaining: 0\nX-RateLimit-Reset: bad\n\n{}",
            "",
            "invalid GitHub Retry-After header\n",
        ),
        (
            1,
            "HTTP/2.0 429 Busy\nDate: Fri, 01 Jan 2021 00:00:00 GMT\nRetry-After: Fri, 01 Jan 2021 00:01:00 GMT\nX-RateLimit-Remaining: 1\nX-RateLimit-Reset: bad\n\n{}",
            "",
            over_budget,
        ),
        (
            1,
            "HTTP/2.0 403 Forbidden\nX-RateLimit-Remaining: 0\nX-RateLimit-Reset: bad\n\n{}",
            "",
            "invalid GitHub X-RateLimit-Reset header\n",
        ),
    ] {
        let out = scripted_cli(
            root,
            "release-document",
            &["example/host", "r/v1", "5000"],
            b"",
            &[reply(exit, raw, 5000)],
        );
        assert_eq!(
            out.status.code(),
            Some(if diagnostic.is_empty() { 0 } else { 2 }),
            "{raw}: {out:?}"
        );
        assert_eq!(out.stdout, expected.as_bytes());
        assert_eq!(out.stderr, diagnostic.as_bytes());
    }
    let success = format!("HTTP/2.0 200 OK\n\n{document}");
    let retry = reply(1, "HTTP/2.0 429 Busy\nRetry-After: 1\n\n{}", 10000);
    let later = scripted_cli(
        root,
        "release-document",
        &["example/host", "r/v1", "10000"],
        b"",
        &[retry, reply(0, &success, 9000)],
    );
    assert_eq!(later.status.code(), Some(0), "{later:?}");
    assert_eq!(later.stdout, document.as_bytes());
    assert!(later.stderr.is_empty());
    let mut stalled = reply(1, "", 100);
    stalled["failure"] = json!("gh timed out");
    let timeout = scripted_cli(
        root,
        "release-document",
        &["example/host", "r/v1", "100"],
        b"",
        &[stalled],
    );
    assert_eq!(timeout.status.code(), Some(2));
    assert!(timeout.stdout.is_empty());
    assert_eq!(timeout.stderr, b"gh timed out\n");

    let expired = scripted_cli(
        root,
        "release-document",
        &["example/host", "r/v1", "0"],
        b"",
        &[],
    );
    assert_eq!(expired.status.code(), Some(2));
    assert!(expired.stdout.is_empty());
    assert_eq!(expired.stderr, b"release read budget exhausted\n");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn roadmap_cli_rejects_failed_pages_even_with_complete_json() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    mock(root, "gh");
    let endpoints = [
        "repos/a/b/releases?per_page=100",
        "repos/a/b/milestones?state=all&per_page=100",
        "repos/a/b/issues?state=open&milestone=none&per_page=100",
    ];
    let pages = |endpoint: &str, exit: i32| {
        json!({
            "program":"gh",
            "args":["api","--paginate","--slurp",endpoint],
            "exit":exit,
            "stdout":"[[],[]]",
            "stderr":if exit == 0 {""} else {"lost connection\n"}
        })
    };
    let mut calls = Vec::new();
    for endpoint in endpoints {
        calls.push(pages(endpoint, 23));
        let out = scripted_cli(
            root,
            "sync-roadmap",
            &["a/b", "missing.json", ""],
            b"",
            &calls,
        );
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty());
        assert_eq!(
            String::from_utf8(out.stderr).unwrap(),
            format!("lost connection\nGitHub {endpoint} exited 23\n")
        );
        *calls.last_mut().unwrap() = pages(endpoint, 0);
    }
    let complete = scripted_cli(
        root,
        "sync-roadmap",
        &["a/b", "missing.json", ""],
        b"",
        &calls,
    );
    assert_eq!(complete.status.code(), Some(0), "{complete:?}");
    assert!(complete.stdout.is_empty() && complete.stderr.is_empty());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn roadmap_cli_uses_the_plan_and_release_tag_and_rejects_unreadable_plans() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    mock(root, "gh");
    let plan = root.join("plan.json");
    fs::write(&plan, b"{").unwrap();
    let out = scripted_cli(
        root,
        "sync-roadmap",
        &["a/b", "plan.json", "v4.3.2"],
        b"",
        &[],
    );
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(out.stdout.is_empty());
    assert_eq!(
        out.stderr,
        b"EOF while parsing an object at line 1 column 1\n"
    );

    fs::create_dir(root.join("directory")).unwrap();
    let out = scripted_cli(
        root,
        "sync-roadmap",
        &["a/b", "directory", "v4.3.2"],
        b"",
        &[],
    );
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(out.stdout.is_empty());
    assert_eq!(
        out.stderr,
        format!("{}\n", std::io::Error::from_raw_os_error(21)).as_bytes()
    );

    fs::write(plan, br#"{"version":"2.0.0"}"#).unwrap();
    let pages = |endpoint: &str, data: Value| {
        json!({
            "program":"gh","args":["api","--paginate","--slurp",endpoint],"stdout":data.to_string(),
        })
    };
    let api = |verb: &str, endpoint: &str, reply: Value, body: Option<Value>| {
        let mut args = vec!["api", "--method", verb, endpoint];
        if body.is_some() {
            args.extend(["--input", "<input>"]);
        }
        json!({"program":"gh","args":args,"stdout":reply.to_string(),"input":body})
    };
    let calls = [
        pages(
            "repos/a/b/releases?per_page=100",
            json!([[{"tag_name":"v7.1.0","draft":false,"prerelease":false,
                "published_at":"2027-01-02","html_url":"https://example/v7.1.0"}],
                [{"tag_name":"v4.3.2","draft":false,"prerelease":false,
                "published_at":"2027-01-01","html_url":"https://example/v4.3.2"}]]),
        ),
        pages("repos/a/b/milestones?state=all&per_page=100", json!([[]])),
        pages(
            "repos/a/b/issues?state=open&milestone=none&per_page=100",
            json!([[{"number":31,"state":"open"}]]),
        ),
        api(
            "POST",
            "repos/a/b/milestones",
            json!({"number":8,"title":"v2.0.0"}),
            Some(json!({"title":"v2.0.0"})),
        ),
        api(
            "PATCH",
            "repos/a/b/issues/31",
            json!({}),
            Some(json!({"milestone":8})),
        ),
        api(
            "POST",
            "repos/a/b/milestones",
            json!({"number":9,"title":"v4.3.2"}),
            Some(json!({"title":"v4.3.2"})),
        ),
        api(
            "GET",
            "repos/a/b/milestones/9",
            json!({"number":9,"open_issues":0,"state":"open","description":"keep"}),
            None,
        ),
        api(
            "PATCH",
            "repos/a/b/milestones/9",
            json!({}),
            Some(json!({"state":"closed",
            "description":"keep\n\n<!-- chrono-harness release -->\nStable release [v4.3.2](https://example/v4.3.2)\n<!-- /chrono-harness release -->"})),
        ),
    ];
    let mut failed = calls[..5].to_vec();
    failed[4]["exit"] = json!(23);
    failed[4]["stderr"] = json!("write failed\n");
    let args = ["a/b", "plan.json", "v4.3.2"];
    let out = scripted_cli(root, "sync-roadmap", &args, b"", &failed);
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(out.stdout.is_empty());
    assert_eq!(out.stderr,b"write failed\nE_RELEASE_PUBLICATION: original GitHub API exited 23: repos/a/b/issues/31\n");
    let out = scripted_cli(root, "sync-roadmap", &args, b"", &calls);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert!(out.stdout.is_empty() && out.stderr.is_empty());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_issue_cli_binds_the_label_race_and_stops_at_the_original_recheck_error() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    mock(root, "gh");
    let label = json!({"name":"release-failure","color":"b60205","description":"Failed product release run"});
    let lookup = |status: u16| {
        json!({"program":"gh",
        "args":["api","--include","--method","GET","repos/a/b/labels/release-failure"],
        "stdout":format!("HTTP/2.0 {status}\r\n\r\n{{}}"),"exit":if status==200 {0} else {1}})
    };
    let calls = [
        json!({"program":"gh","args":["api","--method","GET","repos/a/b/actions/runs/31"],
            "stdout":json!({"status":"completed","conclusion":"failure","name":"Publish","run_number":7,
                "run_attempt":2,"html_url":"https://github.com/a/b/actions/runs/31","head_sha":"abc"}).to_string()}),
        json!({"program":"gh","args":["api","--paginate","--slurp","repos/a/b/issues?labels=release-failure&state=all&per_page=100"],"stdout":"[[],[]]"}),
        lookup(404),
        json!({"program":"gh","args":["api","--include","--method","POST","repos/a/b/labels","--input","<input>"],
            "stdout":"HTTP/2.0 422\r\n\r\n{}","exit":1,"input":label}),
        lookup(200),
        json!({"program":"gh","args":["api","--method","POST","repos/a/b/issues","--input","<input>"],
            "stdout":"{\"number\":8}","input":{"labels":["release-failure"],"title":"Release failed · Publish #7",
                "body":"<!-- chrono-harness release-run 31 -->\n\nAttempt 2 finished with `failure` at commit `abc`. A successful retry of this run closes the issue. If a later release fixes it, link this issue from the fix and retain the original run.\n\n[View release run](https://github.com/a/b/actions/runs/31/attempts/2)"}}),
    ];
    let out = scripted_cli(root, "sync-release-issue", &["a/b", "31"], b"", &calls);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert!(out.stdout.is_empty() && out.stderr.is_empty());
    let mut failed = calls[..5].to_vec();
    failed[4] = lookup(403);
    failed[4]["stderr"] = json!("recheck denied\n");
    let out = scripted_cli(root, "sync-release-issue", &["a/b", "31"], b"", &failed);
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(out.stdout.is_empty());
    assert_eq!(
        out.stderr,
        b"recheck denied\nrelease-failure label request returned HTTP 403, exit 1\n"
    );
    failed[4]["stdout"] = json!("HTTP/2.0 200\r\n \r\n\r\n");
    failed[4]["stderr"] = json!("");
    let out = scripted_cli(root, "sync-release-issue", &["a/b", "31"], b"", &failed);
    assert_eq!(out.status.code(), Some(2));
    assert!(out.stdout.is_empty());
    assert_eq!(out.stderr, b"invalid GitHub response header\n");
}

#[cfg(not(verus_keep_ghost))]
mod github_roadmap {
    use chrono_host_release::{
        publication::{Commands, Reply},
        verified_recipe::roadmap::sync_release_issue,
    };
    use serde_json::{Value, json};
    use std::collections::VecDeque;

    #[derive(Default)]
    struct Github {
        expected: VecDeque<(Vec<String>, Reply)>,
        bodies: Vec<Value>,
    }
    impl Github {
        fn responds(&mut self, args: &[&str], exit: i32, raw: Vec<u8>) {
            self.expected.push_back((
                args.iter().map(|s| s.to_string()).collect(),
                Reply { exit, stdout: raw },
            ));
        }
        fn json(&mut self, args: &[&str], value: Value) {
            self.responds(args, 0, serde_json::to_vec(&value).unwrap());
        }
        fn run(conclusion: &str) -> Self {
            let mut gh = Self::default();
            gh.json(&["api","--method","GET","repos/a/b/actions/runs/3"],json!({
                "status":"completed","conclusion":conclusion,"name":"Release","run_number":7,"run_attempt":2,
                "html_url":"https://github.com/a/b/actions/runs/3","head_sha":"abc"
            }));
            gh
        }
        fn history(&mut self, pages: Value) {
            self.json(
                &[
                    "api",
                    "--paginate",
                    "--slurp",
                    "repos/a/b/issues?labels=release-failure&state=all&per_page=100",
                ],
                pages,
            );
        }
        fn label(&mut self, create: bool, status: u16) {
            let args: &[&str] = if create {
                &[
                    "api",
                    "--include",
                    "--method",
                    "POST",
                    "repos/a/b/labels",
                    "--input",
                    "request",
                ]
            } else {
                &[
                    "api",
                    "--include",
                    "--method",
                    "GET",
                    "repos/a/b/labels/release-failure",
                ]
            };
            self.responds(
                args,
                if status < 300 { 0 } else { 1 },
                format!("HTTP/2.0 {status}\r\n\r\n{{}}").into_bytes(),
            );
        }
        fn sync(&mut self, english: bool) -> Result<(), String> {
            let result = sync_release_issue(self, "a/b", 3, english);
            assert!(self.expected.is_empty());
            result
        }
    }
    impl Commands for Github {
        fn execute(&mut self, tool: &str, args: &[String]) -> Result<Reply, String> {
            assert_eq!(tool, "gh");
            let (expected, reply) = self.expected.pop_front().expect("unexpected API request");
            assert_eq!(args, expected);
            Ok(reply)
        }
        fn body(&mut self, body: &Value) -> Result<String, String> {
            self.bodies.push(body.clone());
            Ok("request".to_owned())
        }
    }
    const MARKER: &str = "<!-- chrono-harness release-run 3 -->";
    fn issue(state: &str) -> Value {
        json!({"number":5,"state":state,"user":{"login":"github-actions[bot]"},"body":format!("{MARKER}\n\noriginal")})
    }
    #[test]
    fn failure_creates_a_localized_issue_even_after_racing_label_creation() {
        for english in [false, true] {
            let mut gh = Github::run("failure");
            gh.history(json!([[], []]));
            gh.label(false, 404);
            gh.label(true, 422);
            gh.label(false, 200);
            gh.json(
                &[
                    "api",
                    "--method",
                    "POST",
                    "repos/a/b/issues",
                    "--input",
                    "request",
                ],
                json!({"number":8}),
            );
            gh.sync(english).unwrap();
            assert_eq!(
                gh.bodies[0],
                json!({"name":"release-failure","color":"b60205","description":"Failed product release run"})
            );
            let expected = if english {
                "Release failed · Release #7"
            } else {
                "发行失败 · Release #7"
            };
            assert_eq!(gh.bodies[1]["title"], expected);
            assert_eq!(gh.bodies[1]["labels"], json!(["release-failure"]));
            let body = gh.bodies[1]["body"].as_str().unwrap();
            assert!(
                body.starts_with(MARKER) && body.contains("`failure`") && body.contains("`abc`")
            );
            assert!(body.ends_with("(https://github.com/a/b/actions/runs/3/attempts/2)"));
        }
    }
    #[test]
    fn success_closes_only_the_owned_issue_from_later_pages_and_preserves_its_body() {
        let mut gh = Github::run("success");
        let mut wrong = issue("open");
        wrong["user"]["login"] = json!("reporter");
        gh.history(json!([[wrong], [issue("open")]]));
        gh.json(
            &[
                "api",
                "--method",
                "PATCH",
                "repos/a/b/issues/5",
                "--input",
                "request",
            ],
            json!({}),
        );
        gh.sync(true).unwrap();
        assert_eq!(
            gh.bodies,
            [
                json!({"state":"closed","body":format!("{MARKER}\n\noriginal\n\nThis run recovered. [Successful attempt 2](https://github.com/a/b/actions/runs/3/attempts/2)")})
            ]
        );
    }
    #[test]
    fn repeated_failure_reopens_only_a_planned_issue() {
        for reason in ["completed", "not_planned"] {
            let mut gh = Github::run("timed_out");
            let mut row = issue("closed");
            row["state_reason"] = json!(reason);
            gh.history(json!([[row]]));
            if reason == "completed" {
                gh.json(
                    &[
                        "api",
                        "--method",
                        "PATCH",
                        "repos/a/b/issues/5",
                        "--input",
                        "request",
                    ],
                    json!({}),
                );
            }
            gh.sync(false).unwrap();
            assert_eq!(
                gh.bodies,
                if reason == "completed" {
                    vec![json!({"state":"open"})]
                } else {
                    vec![]
                }
            );
        }
    }
    #[test]
    fn a_failed_history_command_cannot_close_an_issue_from_valid_pages() {
        let mut gh = Github::run("success");
        gh.responds(
            &[
                "api",
                "--paginate",
                "--slurp",
                "repos/a/b/issues?labels=release-failure&state=all&per_page=100",
            ],
            23,
            serde_json::to_vec(&json!([[], [issue("open")]])).unwrap(),
        );
        assert_eq!(
            gh.sync(false).unwrap_err(),
            "GitHub issue history exited 23"
        );
        assert!(gh.bodies.is_empty());
    }
    #[test]
    fn cancelled_run_skips_history_and_label_failure_stops_before_writing_the_issue() {
        Github::run("cancelled").sync(false).unwrap();
        let mut gh = Github::run("failure");
        gh.history(json!([[]]));
        gh.label(false, 404);
        gh.label(true, 422);
        gh.label(false, 404);
        assert!(gh.sync(false).unwrap_err().contains("HTTP 404"));
        assert_eq!(gh.bodies.len(), 1);
        let mut gh = Github::run("success");
        gh.responds(
            &[
                "api",
                "--paginate",
                "--slurp",
                "repos/a/b/issues?labels=release-failure&state=all&per_page=100",
            ],
            1,
            Vec::new(),
        );
        assert!(gh.sync(false).unwrap_err().contains("history exited 1"));
        assert!(gh.bodies.is_empty());
    }
    #[test]
    fn a_malformed_later_page_stops_before_any_assignment() {
        use chrono_host_release::verified_recipe::roadmap::reconcile;
        let valid_release =
            json!({"tag_name":"v1.0.0","draft":false,"html_url":"https://example/v1"});
        let valid_milestone = json!({"title":"Backlog","number":8});
        let issue = json!({"number":3,"state":"open"});
        let cases = [
            (
                "repos/a/b/releases?per_page=100",
                valid_release,
                json!({"tag_name":"x","draft":false}),
                "html_url",
            ),
            (
                "repos/a/b/milestones?state=all&per_page=100",
                valid_milestone,
                json!({"title":"unused"}),
                "number",
            ),
            (
                "repos/a/b/issues?state=open&milestone=none&per_page=100",
                issue,
                json!({"number":4}),
                "state",
            ),
        ];
        for (i, (endpoint, first, bad, field)) in cases.iter().enumerate() {
            let mut gh = Github::default();
            for (previous, row, _, _) in &cases[..i] {
                gh.json(
                    &["api", "--paginate", "--slurp", previous],
                    json!([[row], []]),
                );
            }
            gh.json(
                &["api", "--paginate", "--slurp", endpoint],
                json!([[first], [bad]]),
            );
            let error = reconcile(&mut gh, "a/b", None, None, true).unwrap_err();
            assert!(
                error.contains(&format!("missing field `{field}`")),
                "{error}"
            );
            assert!(gh.expected.is_empty() && gh.bodies.is_empty());
        }
    }

    #[test]
    fn gh_cli_refuses_milestone_without_number_before_listing_issues() {
        let mut gh = Github::default();
        gh.json(
            &[
                "api",
                "--paginate",
                "--slurp",
                "repos/a/b/releases?per_page=100",
            ],
            json!([[]]),
        );
        gh.json(
            &[
                "api",
                "--paginate",
                "--slurp",
                "repos/a/b/milestones?state=all&per_page=100",
            ],
            json!([[{"title":"v1.0.0"}]]),
        );
        let error = chrono_host_release::verified_recipe::roadmap::reconcile(
            &mut gh, "a/b", None, None, false,
        )
        .unwrap_err();
        assert!(error.contains("missing field `number`"), "{error}");
        assert!(gh.expected.is_empty());
    }

    #[test]
    fn reconciliation_assigns_after_pagination_and_refreshes_the_original_milestone() {
        use chrono_host_release::verified_recipe::roadmap::reconcile;
        let mut gh = Github::default();
        let release = |tag: &str, preview: bool| json!({"tag_name":tag,"html_url":format!("https://example/{tag}"),"draft":false,"prerelease":preview,"published_at":"2026-12-10"});
        gh.json(
            &[
                "api",
                "--paginate",
                "--slurp",
                "repos/a/b/releases?per_page=100",
            ],
            json!([[release("v1.0.0-a", true)], [release("v1.0.0", false)]]),
        );
        gh.json(
            &[
                "api",
                "--paginate",
                "--slurp",
                "repos/a/b/milestones?state=all&per_page=100",
            ],
            json!([[{"title":"v1.0.0","number":3}]]),
        );
        gh.json(
            &[
                "api",
                "--paginate",
                "--slurp",
                "repos/a/b/issues?state=open&milestone=none&per_page=100",
            ],
            json!([
                [{"number":1,"state":"open","pull_request":{}}],
                [{"number":2,"state":"open"},{"number":4,"state":"open"}],
                [],
                [{"number":7,"state":"open"}]
            ]),
        );
        gh.json(
            &[
                "api",
                "--method",
                "POST",
                "repos/a/b/milestones",
                "--input",
                "request",
            ],
            json!({"title":"Backlog","number":8}),
        );
        for number in [2, 4, 7] {
            gh.json(
                &[
                    "api",
                    "--method",
                    "PATCH",
                    &format!("repos/a/b/issues/{number}"),
                    "--input",
                    "request",
                ],
                json!({}),
            );
        }
        gh.json(
            &["api", "--method", "GET", "repos/a/b/milestones/3"],
            json!({"number":3,"open_issues":0,"state":"open","description":"user text"}),
        );
        gh.json(
            &[
                "api",
                "--method",
                "PATCH",
                "repos/a/b/milestones/3",
                "--input",
                "request",
            ],
            json!({}),
        );
        reconcile(&mut gh, "a/b", None, Some("v1.0.0"), true).unwrap();
        assert!(gh.expected.is_empty());
        assert_eq!(gh.bodies[0], json!({"title":"Backlog"}));
        assert_eq!(
            gh.bodies[1..4],
            [
                json!({"milestone":8}),
                json!({"milestone":8}),
                json!({"milestone":8})
            ]
        );
        assert_eq!(gh.bodies[4]["state"], "closed");
        let desc = gh.bodies[4]["description"].as_str().unwrap();
        assert!(
            desc.starts_with("user text")
                && desc.contains("Prerelease [v1.0.0-a]")
                && desc.contains("Stable release [v1.0.0]")
        );
    }

    #[test]
    fn explicit_plan_reuses_a_milestone_and_creates_exactly_once_when_missing() {
        use chrono_host_release::verified_recipe::roadmap::reconcile;
        for existing in [true, false] {
            let mut gh = Github::default();
            gh.json(
                &[
                    "api",
                    "--paginate",
                    "--slurp",
                    "repos/a/b/releases?per_page=100",
                ],
                json!([[]]),
            );
            gh.json(
                &[
                    "api",
                    "--paginate",
                    "--slurp",
                    "repos/a/b/milestones?state=all&per_page=100",
                ],
                if existing {
                    json!([[{"number":2,"title":"v2.1.0"}]])
                } else {
                    json!([[]])
                },
            );
            gh.json(
                &[
                    "api",
                    "--paginate",
                    "--slurp",
                    "repos/a/b/issues?state=open&milestone=none&per_page=100",
                ],
                json!([[]]),
            );
            if !existing {
                gh.json(
                    &[
                        "api",
                        "--method",
                        "POST",
                        "repos/a/b/milestones",
                        "--input",
                        "request",
                    ],
                    json!({"number":2,"title":"v2.1.0"}),
                );
            }
            reconcile(
                &mut gh,
                "a/b",
                Some(&json!({"version":"2.1.0"})),
                None,
                false,
            )
            .unwrap();
            assert!(gh.expected.is_empty());
            assert_eq!(gh.bodies.len(), usize::from(!existing));
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn component_action_publishes_once_replays_and_refuses_to_overwrite_changed_assets() {
    use chrono_host_release::publication::{Commands, Reply};
    use chrono_host_release::verified_recipe::component_pin::host::{Request, publish};

    const REPO: &str = "owner/chrono-tool";
    const SHA: &str = "ffffffffff0000000000ffffffffff0000000000";
    const PARENT: &str = "aa00000000aa00000000aa00000000aa00000000";
    const NEW: &str = "bb11111111bb11111111bb11111111bb11111111";
    const TREE: &str = "cc22222222cc22222222cc22222222cc22222222";
    struct Github {
        body: Value,
        previous: Option<String>,
        action: String,
        commands: Vec<(String, String, Value)>,
        release: Value,
        conflict: bool,
        fail: Option<&'static str>,
        annotated: bool,
    }
    impl Commands for Github {
        fn body(&mut self, data: &Value) -> Result<String, String> {
            self.body = data.clone();
            Ok("request.json".into())
        }
        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            assert_eq!(program, "gh");
            assert_eq!(&args[..2], ["api", "--method"]);
            let method = args[2].as_str();
            let path = args[3].strip_prefix("repos/owner/chrono-tool/").unwrap();
            let body = if method == "GET" {
                Value::Null
            } else {
                self.body.clone()
            };
            self.commands
                .push((method.to_owned(), path.to_owned(), body.clone()));
            let record = |data: Value, exit: i32| {
                Ok(Reply {
                    exit,
                    stdout: serde_json::to_vec(&data).unwrap(),
                })
            };
            if method == "GET" {
                assert_eq!(args.len(), 4);
            } else {
                assert_eq!(&args[4..], ["--input", "request.json"]);
            }
            if self.fail == Some(path) {
                return record(json!({"message":"failed at selected step"}), 23);
            }
            match (method, path) {
                ("GET", p) if p.starts_with("contents/.chrono-harness/release.json?ref=") => {
                    assert_eq!(
                        p,
                        format!("contents/.chrono-harness/release.json?ref={SHA}")
                    );
                    let plan = br#"{"kind":"binary","binary":"chrono-tool"}"#;
                    record(json!({"content":encode_content(plan)}), 0)
                }
                ("GET", "git/ref/tags/v1.2.1") if self.annotated => record(
                    json!({"object":{"type":"tag","sha":"bd059e5983867c7eec87a33f86804ca2c4100662"}}),
                    0,
                ),
                ("GET", "git/tags/bd059e5983867c7eec87a33f86804ca2c4100662") => {
                    record(json!({"object":{"type":"commit","sha":SHA}}), 0)
                }
                ("GET", "git/ref/tags/v1.2.1") => {
                    record(json!({"object":{"type":"commit","sha":SHA}}), 0)
                }
                ("GET", "releases/tags/v1.2.1") => record(self.release.clone(), 0),
                ("GET", "git/ref/heads/component-actions/stable") if self.previous.is_none() => {
                    record(json!({"status":"404","message":"Not Found"}), 1)
                }
                ("GET", "git/ref/heads/component-actions/stable") => {
                    record(json!({"object":{"sha":PARENT}}), 0)
                }
                ("GET", p)
                    if p.starts_with("contents/mise.toml?ref=")
                        || p.starts_with("contents/action.yml?ref=") =>
                {
                    assert!(p.ends_with(PARENT));
                    let data = if p.starts_with("contents/mise.toml") {
                        self.previous.as_ref().unwrap()
                    } else {
                        &self.action
                    };
                    // GitHub content addresses are base64 and may include embedded newlines.
                    record(json!({"content":encode_content(data.as_bytes())}), 0)
                }
                ("POST", "git/trees") => {
                    let entries = body["tree"].as_array().unwrap();
                    assert_eq!(entries.len(), 2);
                    for (entry, path) in entries.iter().zip(["mise.toml", "action.yml"]) {
                        assert_eq!(entry["path"], path);
                        assert_eq!(entry["mode"], "100644");
                        assert_eq!(entry["type"], "blob");
                    }
                    record(json!({"sha":TREE}), 0)
                }
                ("POST", "git/commits") => {
                    assert_eq!(body["tree"], TREE);
                    assert_eq!(body["message"], "Pin chrono-tool v1.2.1");
                    assert_eq!(
                        body["parents"],
                        if self.previous.is_some() {
                            json!([PARENT])
                        } else {
                            json!([])
                        }
                    );
                    record(json!({"sha":NEW}), 0)
                }
                ("POST", "git/refs") => {
                    assert_eq!(
                        body,
                        json!({"ref":"refs/heads/component-actions/stable","sha":NEW})
                    );
                    record(json!({}), 0)
                }
                ("PATCH", "git/refs/heads/component-actions/stable") => {
                    assert_eq!(body, json!({"force":false,"sha":NEW}));
                    if self.conflict {
                        record(json!({"status":"422","message":"not a fast forward"}), 1)
                    } else {
                        record(json!({}), 0)
                    }
                }
                _ => panic!("unexpected {method} {path}"),
            }
        }
    }

    let directory = tempfile::tempdir().unwrap();
    let template = directory.path().join("setup-component.yml");
    fs::write(&template, "install COMPONENT_NAME\n").unwrap();
    let mut request = Request {
        repository: REPO.into(),
        source: SHA.into(),
        tag: "v1.2.1".into(),
        binary: Some("chrono-tool".into()),
        companion: None,
        action_template: template.clone(),
        refresh: false,
    };
    let asset = |name: &str| json!({"name":name,"state":"uploaded","browser_download_url":format!("https://github.com/{REPO}/releases/download/v1.2.1/{name}"),"digest":format!("sha256:{}","d".repeat(64))});
    let mut github = Github {
        body: Value::Null,
        previous: None,
        action: "install chrono-tool\n".into(),
        commands: vec![],
        conflict: false,
        fail: None,
        annotated: true,
        release: json!({"tag_name":"v1.2.1","draft":false,"prerelease":false,"published_at":"2026-12-11T00:00:00Z","html_url":format!("https://github.com/{REPO}/releases/tag/v1.2.1"),"assets":[asset("chrono-tool-linux-x86_64"),asset("chrono-tool-macos-aarch64")]}),
    };
    for failure in ["git/trees", "git/commits", "git/refs"] {
        github.fail = Some(failure);
        github.commands.clear();
        let error = publish(&mut github, &request).unwrap_err();
        assert!(error.contains("exited 23"), "{error}");
        let writes = github
            .commands
            .iter()
            .filter(|(m, _, _)| m != "GET")
            .map(|(_, p, _)| p.as_str())
            .collect::<Vec<_>>();
        let expected = ["git/trees", "git/commits", "git/refs"];
        let count = expected.iter().position(|p| *p == failure).unwrap() + 1;
        assert_eq!(writes, expected[..count]);
        assert_eq!(github.commands.last().unwrap().1, failure);
    }
    github.fail = None;
    github.commands.clear();
    assert_eq!(publish(&mut github, &request).unwrap(), NEW);
    github.annotated = false;
    let tree = github
        .commands
        .iter()
        .find(|(_, p, _)| p == "git/trees")
        .unwrap()
        .2["tree"]
        .clone();
    assert_eq!(tree[0]["path"], "mise.toml");
    assert_eq!(tree[1]["content"], "install chrono-tool\n");
    let original = tree[0]["content"].as_str().unwrap().to_owned();
    assert!(original.contains("[tools.\"http:chrono-tool\".platforms]"));
    github.previous = Some(original.clone());
    github.commands.clear();
    assert_eq!(publish(&mut github, &request).unwrap(), PARENT);
    assert!(github.commands.iter().all(|(m, _, _)| m == "GET"));
    request.binary = None;
    github.commands.clear();
    assert_eq!(publish(&mut github, &request).unwrap(), PARENT);
    assert!(github.commands.iter().all(|(m, _, _)| m == "GET"));
    assert!(
        github
            .commands
            .iter()
            .any(|(_, p, _)| p == &format!("contents/.chrono-harness/release.json?ref={SHA}"))
    );
    request.binary = Some("chrono-tool".into());
    request.refresh = true;
    github.commands.clear();
    assert_eq!(publish(&mut github, &request).unwrap(), PARENT);
    assert!(github.commands.iter().all(|(m, _, _)| m == "GET"));
    fs::write(&template, "changed COMPONENT_NAME\n").unwrap();
    github.conflict = true;
    assert!(publish(&mut github, &request).is_err());
    assert_eq!(github.commands.last().unwrap().0, "PATCH");
    github.conflict = false;
    github.previous = Some(original.replace("1.2.1", "1.2.2"));
    github.commands.clear();
    assert_eq!(publish(&mut github, &request).unwrap(), PARENT);
    assert!(github.commands.iter().all(|(m, _, _)| m == "GET"));
    github.previous = Some(original.clone());
    github.release["assets"][0]["digest"] = json!(format!("sha256:{}", "e".repeat(64)));
    assert!(
        publish(&mut github, &request)
            .unwrap_err()
            .contains("digests changed")
    );
    github.release["assets"][0] = asset("chrono-tool-linux-x86_64");
    request.companion = Some("chrono-tool-profile".into());
    assert!(
        publish(&mut github, &request)
            .unwrap_err()
            .contains("missing asset")
    );
    request.companion = None;
    github.release["assets"]
        .as_array_mut()
        .unwrap()
        .push(asset("chrono-tool-linux-aarch64"));
    github.commands.clear();
    assert_eq!(publish(&mut github, &request).unwrap(), NEW);
    let tree = github
        .commands
        .iter()
        .find(|(_, p, _)| p == "git/trees")
        .unwrap()
        .2["tree"]
        .clone();
    let with_arm = tree[0]["content"].as_str().unwrap().to_owned();
    assert!(with_arm.contains("linux-arm64 =") && with_arm.contains("chrono-tool-linux-aarch64"));
    github.previous = Some(with_arm);
    github.release["assets"].as_array_mut().unwrap().pop();
    assert!(
        publish(&mut github, &request)
            .unwrap_err()
            .contains("missing published platform linux-arm64")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn template_release_preserves_drafts_and_advances_main_only_after_validation() {
    use chrono_host_release::publication::{Commands, Reply};
    use chrono_host_release::verified_recipe::template_publish::host::{Env, Github, publish};
    use std::collections::BTreeMap;

    const SHA: &str = "1111111111111111111111111111111111111111";
    const BEFORE: &str = "2222222222222222222222222222222222222222";
    const PREVIEW: &str = "v0.1.75-alpha.441";
    const TAG: &str = "v0.1.75";
    #[derive(Clone)]
    struct State {
        main: String,
        tag: bool,
        creation_ref: Value,
        draft: Option<Value>,
        fail_update: bool,
        draft_reads: usize,
        changed_at: Option<usize>,
        duplicate: bool,
        writes: Vec<String>,
        body: Value,
    }
    fn reference(name: &str, sha: &str) -> Value {
        json!({"ref":format!("refs/{name}"),"object":{"type":"commit","sha":sha}})
    }
    impl Commands for State {
        fn body(&mut self, data: &Value) -> Result<String, String> {
            self.body = data.clone();
            Ok("request.json".into())
        }
        fn execute(&mut self, p: &str, args: &[String]) -> Result<Reply, String> {
            assert_eq!(p, "gh");
            if args.len() == 2 {
                assert_eq!(args[0], "api");
                assert_eq!(
                    args[1],
                    format!(
                        "repos/component/template/contents/.chrono-harness/release.json?ref={SHA}"
                    )
                );
                return Ok(Reply {
                    exit: 0,
                    stdout: br#"{"content":"eyJraW5kIjoiY29waWVyIn0="}"#.to_vec(),
                });
            }
            let method = args[2].as_str();
            let path = args[3].strip_prefix("repos/component/template/").unwrap();
            if method != "GET" {
                self.writes.push(format!("{method} {path}"));
            }
            let mut code = 0;
            let data = match (method, path) {
                ("GET", p) if p == format!("git/ref/tags/{PREVIEW}") => {
                    reference(&format!("tags/{PREVIEW}"), SHA)
                }
                ("GET", p) if p == format!("releases/tags/{PREVIEW}") => {
                    json!({"id":9,"tag_name":PREVIEW,"prerelease":true,"draft":false,"assets":[]})
                }
                ("GET", p)
                    if p == format!("releases/tags/{TAG}")
                        && self.draft.as_ref().is_some_and(|v| v["draft"] == false) =>
                {
                    self.draft.clone().unwrap()
                }
                ("GET", p) if p == format!("releases/tags/{TAG}") => {
                    code = 1;
                    json!({"status":"404","message":"Not Found"})
                }
                ("GET", "releases?per_page=100&page=1") if self.duplicate => {
                    let mut entries = vec![json!({"tag_name":"other"}); 99];
                    entries.push(json!({"tag_name":TAG}));
                    json!(entries)
                }
                ("GET", "releases?per_page=100&page=2") if self.duplicate => {
                    json!([{"tag_name":TAG}])
                }
                ("GET", "releases?per_page=100&page=1") => {
                    json!(self.draft.iter().collect::<Vec<_>>())
                }
                // The newly created reference becomes readable after the draft is created.
                ("GET", p)
                    if p == format!("git/ref/tags/{TAG}") && self.tag && self.draft.is_some() =>
                {
                    reference(&format!("tags/{TAG}"), SHA)
                }
                ("GET", p) if p == format!("git/ref/tags/{TAG}") => {
                    code = 1;
                    json!({"status":"404","message":"Not Found"})
                }
                ("GET", "git/ref/heads/main") => reference("heads/main", &self.main),
                ("GET", "releases/10") => {
                    self.draft_reads += 1;
                    let mut observed = self.draft.clone().unwrap();
                    if self.changed_at == Some(self.draft_reads) {
                        observed["prerelease"] = json!(true);
                    }
                    observed
                }
                ("POST", "git/refs") => {
                    assert_eq!(
                        self.body,
                        json!({"ref":format!("refs/tags/{TAG}"),"sha":SHA})
                    );
                    self.tag = true;
                    self.creation_ref.clone()
                }
                ("POST", "releases") => {
                    assert_eq!(
                        self.body["body"],
                        format!("Verified preview {PREVIEW} at {SHA}")
                    );
                    let mut pending = self.body.clone();
                    pending["assets"] = json!([]);
                    pending["id"] = json!(10);
                    self.draft = Some(pending.clone());
                    pending
                }
                ("PATCH", "git/refs/heads/main") => {
                    assert_eq!(self.body, json!({"sha":SHA,"force":false}));
                    if self.fail_update {
                        code = 1;
                        json!({"message":"not a fast-forward","status":"422"})
                    } else {
                        self.main = SHA.to_string();
                        reference("heads/main", SHA)
                    }
                }
                ("PATCH", "releases/10") => {
                    assert_eq!(self.main, SHA);
                    assert_eq!(self.body, json!({"draft":false}));
                    let pending = self.draft.as_mut().unwrap();
                    pending["draft"] = json!(false);
                    let mut reply = pending.clone();
                    if self.changed_at == Some(3) {
                        reply["draft"] = json!(true);
                    }
                    reply
                }
                _ => panic!("unexpected {method} {path}"),
            };
            assert!(args.iter().any(|arg| arg == "--include"));
            let status = if code == 0 && method == "POST" {
                "201 Created"
            } else if code == 0 {
                "200 OK"
            } else if data["status"] == "404" {
                "404 Not Found"
            } else {
                "422 Unprocessable Entity"
            };
            let mut stdout =
                format!("HTTP/2.0 {status}\r\nContent-Type: application/json\r\n\r\n").into_bytes();
            stdout.extend(serde_json::to_vec(&data).unwrap());
            Ok(Reply { exit: code, stdout })
        }
    }
    let temp = tempfile::tempdir().unwrap();
    let values = [
        ("MODE", "stable"),
        ("TAG", TAG),
        ("SOURCE_SHA", SHA),
        ("PREVIEW", PREVIEW),
        ("DIST", temp.path().to_str().unwrap()),
    ];
    let env = Env(values
        .into_iter()
        .map(|(k, v)| (k.to_owned(), v.to_owned()))
        .collect::<BTreeMap<_, _>>());
    let mut state = State {
        main: BEFORE.into(),
        tag: false,
        creation_ref: reference(&format!("tags/{TAG}"), SHA),
        draft: None,
        fail_update: true,
        draft_reads: 0,
        changed_at: None,
        duplicate: true,
        writes: vec![],
        body: Value::Null,
    };
    let mut adapter = Github {
        repo: "component/template",
        commands: &mut state,
    };
    let no_token = chrono_host_release::verified_recipe::template_publish::host::publish_script(
        &mut adapter,
        &env,
        false,
    )
    .unwrap_err();
    assert_eq!(no_token.to_string(), "KeyError: 'GH_TOKEN'");
    assert!(state.writes.is_empty());

    let run = |state: &mut State| {
        publish(
            &mut Github {
                repo: "component/template",
                commands: state,
            },
            &env,
        )
    };
    assert!(run(&mut state).unwrap_err().contains("ambiguous"));
    assert!(state.writes.is_empty());
    state.duplicate = false;
    let clean = state.clone();
    // A changed second observation must stop both writes. Check the reply
    // separately: a successful PATCH alone cannot establish public state.
    for change in [2, 1, 3] {
        let mut attempt = clean.clone();
        attempt.fail_update = false;
        attempt.changed_at = Some(change);
        let result = run(&mut attempt);
        let mut writes = vec!["POST git/refs", "POST releases"];
        if change == 3 {
            writes.extend(["PATCH git/refs/heads/main", "PATCH releases/10"]);
        }
        assert_eq!(attempt.writes, writes, "observation {change}: {result:?}");
        assert_eq!(attempt.draft_reads, change.min(2));
        assert_eq!(attempt.main, if change == 3 { SHA } else { BEFORE });
        let error = result.unwrap_err();
        let expected = if change == 1 {
            "existing release identity or channel differs"
        } else {
            "unexpected release tag, draft or prerelease status"
        };
        assert!(error.contains(expected), "{error}");
    }
    let error = run(&mut state).unwrap_err();
    assert!(
        error.contains("422 Unprocessable Entity (PATCH git/refs/heads/main)"),
        "{error}"
    );
    assert!(error.contains("not a fast-forward"));
    assert_eq!(
        state.writes,
        [
            "POST git/refs",
            "POST releases",
            "PATCH git/refs/heads/main"
        ]
    );
    assert_eq!(state.main, BEFORE);
    assert_eq!(state.draft.as_ref().unwrap()["draft"], true);
    let error = chrono_host_release::verified_recipe::template_publish::host::publish_script(
        &mut Github {
            repo: "component/template",
            commands: &mut state,
        },
        &env,
        true,
    )
    .unwrap_err();
    assert_eq!(
        error.to_string(),
        concat!(
            "urllib.error.HTTPError: HTTP Error 422: Unprocessable Entity (PATCH git/refs/heads/main): ",
            r#"'{"message":"not a fast-forward","status":"422"}'"#,
        )
    );
    for invalid in [
        Value::Null,
        reference("tags/other", SHA),
        reference(&format!("tags/{TAG}"), BEFORE),
        json!({"ref":format!("refs/tags/{TAG}"),"object":{"type":"tag","sha":SHA}}),
    ] {
        let mut rejected = clean.clone();
        rejected.creation_ref = invalid;
        let error = run(&mut rejected).unwrap_err();
        assert!(
            error.contains("does not identify the selected commit"),
            "{error}"
        );
        assert_eq!(rejected.writes, ["POST git/refs"]);
    }
    state.fail_update = false;
    state.writes.clear();
    assert_eq!(run(&mut state).unwrap(), None);
    assert_eq!(
        state.writes,
        ["PATCH git/refs/heads/main", "PATCH releases/10"]
    );
    state.writes.clear();
    assert_eq!(run(&mut state).unwrap(), None);
    assert!(state.writes.is_empty());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn landing_and_build_notes_keep_the_published_python_json_spelling() {
    use chrono_host_release::verified_recipe::template_publish::host::notes_json;
    let receipt = json!({"z": ["中😀", "\u{7f}\n\t\u{1}", "\"a,b:c\\", true], "a": null});
    assert_eq!(
        notes_json(&receipt, false).unwrap(),
        r#"{"a": null, "z": ["\u4e2d\ud83d\ude00", "\u007f\n\t\u0001", "\"a,b:c\\", true]}"#
    );
    assert_eq!(
        notes_json(&receipt, true).unwrap(),
        r#"{
  "a": null,
  "z": [
    "\u4e2d\ud83d\ude00",
    "\u007f\n\t\u0001",
    "\"a,b:c\\",
    true
  ]
}"#
    );

    let escaped = json!({"a":r#"\"a,b:c"#,"b":null});
    assert_eq!(
        notes_json(&escaped, false).unwrap(),
        r#"{"a": "\\\"a,b:c", "b": null}"#
    );
    assert_eq!(
        notes_json(&escaped, true).unwrap(),
        r#"{
  "a": "\\\"a,b:c",
  "b": null
}"#
    );
}

#[cfg(not(verus_keep_ghost))]
fn workflow_origin_fixture(
    repo: &str,
    macos_attempt: u64,
    linux_attempt: u64,
) -> serde_json::Value {
    use serde_json::json;
    let sha = "a".repeat(40);
    let workflow_sha = "b".repeat(40);
    let build = |platform: &str, attempt: u64, id: u64| {
        let file = "c".repeat(64);
        let archive = "d".repeat(64);
        json!({
            "selected_run":5,"attempt":attempt,"artifact_id":id,"archive":archive,
            "file":file,"downloaded":file,
            "run":{"id":5,"run_attempt":attempt,"repository":{"full_name":repo},
                "head_repository":{"full_name":repo},"event":"workflow_run","path":".github/workflows/release.yml",
                "head_branch":"dev","head_sha":workflow_sha},
            "jobs":[{"id":id+100,"run_id":5,"run_attempt":attempt,"name":format!("Build {platform}"),
                "conclusion":"success","head_sha":workflow_sha,"steps":[
                    {"name":"Build and exercise the release binary","conclusion":"success"},
                    {"name":"Upload the exercised binary","conclusion":"success"}]}],
            "artifact":{"id":id,"expired":false,"size_in_bytes":1,"name":format!("{platform}-{sha}-{attempt}"),
                "workflow_run":{"id":5,"head_sha":workflow_sha},"digest":format!("sha256:{archive}")}
        })
    };
    json!({"repository":repo,"binary":"product","source":sha,"workflow":"check.yml",
        "check_id":3,"check_attempt":2,"check":{"id":3,"run_attempt":2,"repository":{"full_name":repo},
        "head_repository":{"full_name":repo},"head_branch":"dev","head_sha":sha,"event":"push",
        "path":".github/workflows/check.yml","status":"completed","conclusion":"success"},
        "workflow_sha":workflow_sha,"run_id":5,"current_attempt":2,
        "macos":build("macos-aarch64",macos_attempt,21),"linux":build("linux-x86_64",linux_attempt,20)})
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn workflow_fetches_both_selected_build_attempts_before_accepting_their_artifacts() {
    use serde_json::json;
    let valid = workflow_origin_fixture("owner/release", 2, 1);
    let sha = valid["source"].as_str().unwrap();
    let workflow_sha = valid["workflow_sha"].as_str().unwrap();
    let result = origins_from_workflow_metadata(&valid, sha, workflow_sha).unwrap();
    let temp = tempfile::tempdir().unwrap();
    let out = cli(
        temp.path(),
        "template-binary-origins-v1",
        &[],
        valid.to_string().as_bytes(),
    );
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert!(out.stderr.is_empty());
    assert_eq!(
        serde_json::from_slice::<Value>(out.stdout.strip_suffix(b"\n").unwrap()).unwrap(),
        result
    );
    assert_eq!(result["builds"]["product-linux-x86_64"]["attempt"], 1);
    assert_eq!(result["builds"]["product-macos-aarch64"]["job"], 121);
    let mut expired = valid.clone();
    expired["linux"]["artifact"]["expired"] = json!(true);
    assert!(
        origins_from_workflow_metadata(&expired, sha, workflow_sha)
            .unwrap_err()
            .contains("different original build artifact")
    );
    // A reused earlier attempt has one run and one job listing, but two distinct
    // immutable artifacts. Neither the job nor the downloaded digest is shared.
    let mut same = workflow_origin_fixture("owner/release", 1, 1);
    same["macos"]["file"] = json!("e".repeat(64));
    same["macos"]["downloaded"] = same["macos"]["file"].clone();
    let accepted = origins_from_workflow_metadata(&same, sha, workflow_sha).unwrap();
    assert_eq!(
        accepted,
        json!({
            "source":sha, "check":{"run":3,"attempt":2},
            "builds":{
                "product-macos-aarch64":{"run":5,"attempt":1,"job":121,"artifact":21,
                    "archive_sha256":format!("sha256:{}", "d".repeat(64)), "file_sha256":"e".repeat(64)},
                "product-linux-x86_64":{"run":5,"attempt":1,"job":120,"artifact":20,
                    "archive_sha256":format!("sha256:{}", "d".repeat(64)), "file_sha256":"c".repeat(64)}
            }
        })
    );
    let swapped = workflow_origin_fixture("owner/release", 1, 2);
    let accepted = origins_from_workflow_metadata(&swapped, sha, workflow_sha).unwrap();
    assert_eq!(accepted["builds"]["product-macos-aarch64"]["attempt"], 1);
    assert_eq!(accepted["builds"]["product-linux-x86_64"]["attempt"], 2);
    for (path, bad, error) in [
        (
            "/macos/selected_run",
            json!(6),
            "invalid producing run or attempt for macos-aarch64",
        ),
        (
            "/linux/artifact/id",
            json!(21),
            "different original build artifact for linux-x86_64",
        ),
        (
            "/linux/artifact/workflow_run/id",
            json!(6),
            "different original build artifact for linux-x86_64",
        ),
        (
            "/linux/artifact/name",
            json!("wrong"),
            "different original build artifact for linux-x86_64",
        ),
        (
            "/linux/downloaded",
            json!("e".repeat(64)),
            "downloaded bytes differ from build for product-linux-x86_64",
        ),
        (
            "/linux/jobs/0/run_attempt",
            json!(2),
            "missing successful product build or upload for linux-x86_64",
        ),
        (
            "/macos/jobs/0/steps/0/conclusion",
            json!("failure"),
            "missing successful product build or upload for macos-aarch64",
        ),
        (
            "/linux/jobs/0/steps/1/conclusion",
            json!("skipped"),
            "missing successful product build or upload for linux-x86_64",
        ),
        (
            "/macos/run/run_attempt",
            json!(1),
            "different release workflow or producing attempt",
        ),
        ("/check/run_attempt", json!(1), "different check attempt"),
    ] {
        let mut broken = valid.clone();
        *broken.pointer_mut(path).unwrap() = bad;
        assert_eq!(
            origins_from_workflow_metadata(&broken, sha, workflow_sha).unwrap_err(),
            error,
            "{path}"
        );
    }
    let mut failed = valid.clone();
    let mut newer = failed["macos"]["jobs"][0].clone();
    newer["conclusion"] = json!("failure");
    failed["macos"]["jobs"].as_array_mut().unwrap().push(newer);
    failed["linux"]["selected_run"] = json!(6);
    assert_eq!(
        origins_from_workflow_metadata(&failed, sha, workflow_sha).unwrap_err(),
        "missing successful product build or upload for macos-aarch64"
    );
    failed["check"]["id"] = json!(9);
    assert_eq!(
        origins_from_workflow_metadata(&failed, sha, workflow_sha).unwrap_err(),
        "different check attempt"
    );
    failed["check"]["conclusion"] = json!("failure");
    assert_eq!(
        origins_from_workflow_metadata(&failed, sha, workflow_sha).unwrap_err(),
        format!("unexpected GitHub run for .github/workflows/check.yml on dev at {sha}")
    );
}

#[cfg(not(verus_keep_ghost))]
fn workflow_origin_replies(
    fixture: &serde_json::Value,
) -> (
    std::collections::VecDeque<(String, serde_json::Value)>,
    serde_json::Value,
) {
    use serde_json::json;
    let mut data = std::collections::VecDeque::from([(
        "actions/runs/3/attempts/2".to_string(),
        fixture["check"].clone(),
    )]);
    let mut receipts = json!({});
    let shared = fixture["macos"]["attempt"] == fixture["linux"]["attempt"];
    for key in ["macos", "linux"] {
        let row = &fixture[key];
        let attempt = row["attempt"].as_u64().unwrap();
        let id = row["artifact_id"].as_u64().unwrap();
        if key == "macos" || !shared {
            let run = format!("actions/runs/5/attempts/{attempt}");
            data.push_back((run.clone(), row["run"].clone()));
            let initial = vec![json!({"name":"unrelated"}); 100];
            let mut jobs = row["jobs"].as_array().unwrap().clone();
            if shared {
                jobs.extend_from_slice(fixture["linux"]["jobs"].as_array().unwrap());
            }
            data.push_back((
                format!("{run}/jobs?per_page=100"),
                json!([{"jobs":initial},{"jobs":jobs}]),
            ));
        }
        data.push_back((format!("actions/artifacts/{id}"), row["artifact"].clone()));
        receipts[key] = json!(
            json!({"run":row["selected_run"].to_string(),"attempt":attempt.to_string(),
            "id":id.to_string(),"file":row["file"],"archive":row["archive"]})
            .to_string()
        );
    }
    (data, receipts)
}

#[cfg(not(verus_keep_ghost))]
/// Exercise the same provenance data through the workflow adapter. The selected jobs are
/// on the second page. Shared attempts may be read only once.
fn origins_from_workflow_metadata(
    fixture: &serde_json::Value,
    source: &str,
    workflow_sha: &str,
) -> Result<serde_json::Value, String> {
    use chrono_host_release::publication::{Commands, Reply};
    use chrono_host_release::verified_recipe::template_publish::host::{Env, Github, origins};
    use serde_json::{Value, json};
    use std::collections::{BTreeMap, VecDeque};
    struct Originals(VecDeque<(String, Value)>);
    impl Commands for Originals {
        fn body(&mut self, _: &Value) -> Result<String, String> {
            panic!("unexpected write")
        }
        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            assert_eq!(program, "gh");
            let pages = args.starts_with(&["api".into(), "--paginate".into(), "--slurp".into()]);
            let endpoint = if pages {
                assert_eq!(args.len(), 4);
                &args[3]
            } else {
                assert_eq!(&args[..3], ["api", "--method", "GET"]);
                assert_eq!(&args[4..], ["--include"]);
                &args[3]
            };
            let path = endpoint.strip_prefix("repos/owner/release/").unwrap();
            let (expected, response) = self.0.pop_front().expect("unexpected request");
            assert_eq!(path, expected);
            assert_eq!(pages, path.ends_with("/jobs?per_page=100"));
            let mut stdout = if pages {
                Vec::new()
            } else {
                b"HTTP/2.0 200 OK\r\n\r\n".to_vec()
            };
            stdout.extend(serde_json::to_vec(&response).unwrap());
            Ok(Reply { exit: 0, stdout })
        }
    }
    let (data, receipts) = workflow_origin_replies(fixture);
    let digests = BTreeMap::from([
        (
            "product-macos-aarch64".into(),
            fixture["macos"]["downloaded"].as_str().unwrap().to_owned(),
        ),
        (
            "product-linux-x86_64".into(),
            fixture["linux"]["downloaded"].as_str().unwrap().to_owned(),
        ),
    ]);
    let temp = tempfile::tempdir().unwrap();
    let event = temp.path().join("event.json");
    std::fs::write(&event, br#"{"workflow_run":{"id":3,"run_attempt":2}}"#).unwrap();
    let env = Env(BTreeMap::from([
        ("GITHUB_EVENT_PATH".into(), event.to_str().unwrap().into()),
        ("GITHUB_RUN_ID".into(), "5".into()),
        ("GITHUB_RUN_ATTEMPT".into(), "2".into()),
        ("GITHUB_SHA".into(), workflow_sha.into()),
        ("BUILD_RECEIPTS".into(), receipts.to_string()),
    ]));
    let mut commands = Originals(data);
    let receipt = origins(
        &mut Github {
            commands: &mut commands,
            repo: "owner/release",
        },
        &env,
        &json!({"check":{"file":"check.yml"}}),
        source,
        "product",
        &digests,
    );
    assert!(commands.0.is_empty());
    receipt
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn supplied_host_plan_passes_the_original_five_judge_requests_in_order() {
    use chrono_host_release::publication::{Commands, Reply};
    use chrono_host_release::verified_recipe::template_plan::host::{Github, PlanJudge};
    use std::collections::VecDeque;

    struct Replay(VecDeque<(&'static str, Value, Result<Value, String>)>);
    impl Replay {
        fn reply(&mut self, command: &str, body: Value) -> Result<Value, String> {
            let (expected, input, result) = self.0.pop_front().expect("unexpected judge request");
            assert_eq!(command, expected);
            assert_eq!(body, input);
            result
        }
    }
    impl PlanJudge for Replay {
        fn promotion(&mut self, body: Value) -> Result<Value, String> {
            self.reply("template-promotion-v1", body)
        }
        fn run(&mut self, body: Value) -> Result<(), String> {
            self.reply("template-run-v1", body).map(|_| ())
        }
    }
    struct Api(VecDeque<(String, Result<Value, String>)>);
    impl Commands for Api {
        fn body(&mut self, _: &Value) -> Result<String, String> {
            panic!("unexpected write")
        }
        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            let (path, row) = self.0.pop_front().expect("unexpected API call");
            assert_eq!(program, "gh");
            assert_eq!(args, ["api", &path]);
            Ok(Reply {
                exit: 0,
                stdout: serde_json::to_vec(&row?).unwrap(),
            })
        }
    }
    let repo = "owner/binary";
    let sha = "a".repeat(40);
    let run = json!({"head_sha":sha,"head_branch":"dev","run_number":15});
    let event = json!({"repository":{"full_name":repo},"workflow_run":run});
    let config = json!({"kind":"binary","version":"1.2.3","check":{"file":"check.yml"}});
    let stable = "v1.2.3";
    let comparison = json!({"status":"identical"});
    let mut api = Api(VecDeque::from([
        (
            format!("repos/{repo}/compare/{sha}...dev"),
            Ok(comparison.clone()),
        ),
        (
            format!("repos/{repo}/git/matching-refs/tags/{stable}"),
            Ok(json!([])),
        ),
    ]));
    let mut judge = Replay(VecDeque::from([
        (
            "template-promotion-v1",
            json!({"kind":"event","repository":repo,"event_name":"workflow_run",
            "event":{"repository":event["repository"],"ref":null,"workflow_run":{"head_branch":"dev"}}}),
            Ok(json!("dev")),
        ),
        (
            "template-promotion-v1",
            json!({"kind":"version-policy","config":config}),
            Ok(json!(false)),
        ),
        (
            "template-run-v1",
            json!({"run":run,"repository":repo,"branch":"dev","workflow":"check.yml","sha":sha}),
            Ok(json!(null)),
        ),
        (
            "template-promotion-v1",
            json!({"kind":"contains","comparison":comparison}),
            Ok(json!(null)),
        ),
        (
            "template-promotion-v1",
            json!({"kind":"tag","tag":stable,"refs":[]}),
            Ok(json!(false)),
        ),
    ]));
    let run_plan = |api: &mut Api, judge: &mut Replay| {
        let result = Github { commands: api }.plan_with_judge(
            repo,
            &event,
            "workflow_run",
            &sha,
            Some(&config),
            judge,
        );
        assert!(api.0.is_empty() && judge.0.is_empty());
        result
    };
    // Only a successful read may reach the fourth request. A judge can
    // reject even an identical comparison. Neither failure may read tags.
    let mut unread = Api(VecDeque::from([(
        api.0[0].0.clone(),
        Err("read failed".into()),
    )]));
    let mut before = Replay(judge.0.iter().take(3).cloned().collect());
    let error = run_plan(&mut unread, &mut before).unwrap_err();
    assert_eq!(error.to_string(), "ValueError: read failed");
    let mut read = Api(VecDeque::from([api.0[0].clone()]));
    let mut refused = Replay(judge.0.iter().take(4).cloned().collect());
    refused.0[3].2 = Err("judge refused".into());
    let error = run_plan(&mut read, &mut refused).unwrap_err();
    assert_eq!(error.to_string(), "ValueError: judge refused");
    let plan = run_plan(&mut api, &mut judge).unwrap();
    assert_eq!(
        plan.fields(),
        [
            ("mode", "preview".to_owned()),
            ("sha", sha),
            ("tag", "v1.2.3-alpha.15".to_owned()),
        ]
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_plan_selects_only_the_producers_published_preview() {
    use chrono_host_release::publication::{Commands, Reply};
    use chrono_host_release::verified_recipe::template_plan::host::Github;
    const REPO: &str = "owner/copier";
    const SHA: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const TAG: &str = "v0.1.0-alpha.15";
    struct Producer {
        draft: bool,
        number: u64,
        comparison: &'static str,
    }
    fn run(number: u64) -> Value {
        json!({"id":135,"run_attempt":1,"run_number":number,"repository":{"full_name":REPO},"head_repository":{"full_name":REPO},
            "path":".github/workflows/check.yml","event":"push","status":"completed","conclusion":"success","head_sha":SHA,"head_branch":"dev"})
    }
    impl Commands for Producer {
        fn body(&mut self, _: &Value) -> Result<String, String> {
            panic!("planning must only read")
        }
        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            assert_eq!(program, "gh");
            assert_eq!(args[0], "api");
            let path = args
                .last()
                .unwrap()
                .strip_prefix("repos/owner/copier/")
                .expect("producer API only");
            let data = if path == format!("contents/.chrono-harness/release.json?ref={SHA}") {
                let config =
                    json!({"kind":"copier","version":"0.1.0","check":{"file":"check.yml"}});
                json!({"content":encode_content(config.to_string().as_bytes())})
            } else if path == format!("git/ref/tags/{TAG}") {
                json!({"object":{"type":"commit","sha":SHA}})
            } else if path == format!("releases/tags/{TAG}") {
                json!({"tag_name":TAG,"prerelease":true,"draft":self.draft,"published_at":"2026-12-01T00:00:00Z","assets":[]})
            } else if path
                == format!(
                    "actions/workflows/check.yml/runs?event=push&branch=dev&head_sha={SHA}&per_page=100"
                )
            {
                assert_eq!(&args[1..3], ["--paginate", "--slurp"]);
                let mut failed = run(15);
                failed["conclusion"] = json!("failure");
                let mut pending = run(15);
                pending["status"] = json!("in_progress");
                pending["conclusion"] = Value::Null;
                let mut foreign = run(15);
                foreign["head_repository"]["full_name"] = json!("fork/copier");
                json!([{"workflow_runs":[run(91),failed,pending,foreign]},{"workflow_runs":[run(self.number)]}])
            } else if path == format!("compare/{SHA}...dev") {
                json!({"status":"ahead"})
            } else if path == format!("compare/main...{SHA}") {
                json!({"status":self.comparison})
            } else if path == "git/matching-refs/tags/v0.1.0" {
                json!([])
            } else {
                panic!("unexpected API request {path}")
            };
            Ok(Reply {
                exit: 0,
                stdout: serde_json::to_vec(&data).unwrap(),
            })
        }
    }
    let dispatch = |inputs: Value| json!({"repository":{"full_name":REPO},"ref":"refs/heads/dev","inputs":inputs});
    let mut source = Producer {
        draft: false,
        number: 15,
        comparison: "ahead",
    };
    let mut gh = Github {
        commands: &mut source,
    };
    for inputs in [
        json!({}),
        json!({"adoption":"old"}),
        json!({"preview":""}),
        json!({"preview":"v0.1.0"}),
        json!({"preview":"../../other"}),
        json!({"preview":"v0.1.0-alpha.015"}),
    ] {
        assert!(
            gh.plan(REPO, &dispatch(inputs), "workflow_dispatch", SHA)
                .is_err()
        );
    }
    let event = dispatch(json!({"preview":TAG}));
    let plan = gh.plan(REPO, &event, "workflow_dispatch", SHA).unwrap();
    let temp = tempfile::tempdir().unwrap();
    let output = temp.path().join("output");
    std::fs::write(&output, "prior=kept\n").unwrap();
    let mut stdout = Vec::new();
    plan.write(&mut stdout, &output).unwrap();
    assert_eq!(
        stdout,
        format!("{{\"mode\": \"stable\", \"sha\": \"{SHA}\", \"tag\": \"v0.1.0\", \"preview\": \"{TAG}\"}}\n")
            .as_bytes()
    );
    assert_eq!(
        std::fs::read_to_string(&output).unwrap(),
        format!("prior=kept\nmode=stable\nsha={SHA}\ntag=v0.1.0\npreview={TAG}\n")
    );
    assert_eq!(
        serde_json::from_slice::<Value>(&stdout).unwrap(),
        json!({"mode":"stable","sha":SHA,"tag":"v0.1.0","preview":TAG})
    );

    struct FailingOutput<'a> {
        bytes: &'a mut Vec<u8>,
        remaining: usize,
        failed: &'a mut bool,
    }
    impl std::io::Write for FailingOutput<'_> {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            assert!(
                !*self.failed,
                "attempted another fragment after the first write error"
            );
            if self.remaining == 0 {
                *self.failed = true;
                return Err(std::io::Error::other("output row first"));
            }
            let size = bytes.len().min(self.remaining);
            self.bytes.extend_from_slice(&bytes[..size]);
            self.remaining -= size;
            Ok(size)
        }
        fn flush(&mut self) -> std::io::Result<()> {
            panic!("flushed after the first row error")
        }
    }
    let mut prefix = b"prior=kept\n".to_vec();
    let mut failed = false;
    let mut printed = Vec::new();
    let error = plan
        .write_to_with(
            &mut printed,
            || Ok(output.clone()),
            |path| {
                assert_eq!(path, output);
                Ok(FailingOutput {
                    bytes: &mut prefix,
                    remaining: b"mode=stable\nsha=aaa".len(),
                    failed: &mut failed,
                })
            },
        )
        .unwrap_err();
    assert_eq!(String::from(error), "output row first");
    assert!(failed);
    assert_eq!(prefix, b"prior=kept\nmode=stable\nsha=aaa");
    assert_eq!(printed, stdout);

    struct PartialStdout(Vec<u8>);
    impl std::io::Write for PartialStdout {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            if bytes.is_empty() {
                return Ok(0);
            }
            if !self.0.is_empty() {
                return Err(std::io::Error::other("stdout failed"));
            }
            self.0.push(bytes[0]);
            Ok(1)
        }

        fn flush(&mut self) -> std::io::Result<()> {
            panic!("stdout must not be flushed after a write error")
        }
    }
    let mut partial = PartialStdout(Vec::new());
    let untouched = temp.path().join("untouched");
    assert_eq!(
        plan.write(&mut partial, &untouched).unwrap_err(),
        "stdout failed"
    );
    assert_eq!(partial.0, b"{");
    assert!(!untouched.exists());

    let mut partial = PartialStdout(Vec::new());
    let error = plan
        .write_to_with(
            &mut partial,
            || panic!("looked up the output path after the stdout error"),
            |_| -> std::io::Result<Vec<u8>> { panic!("opened output after the stdout error") },
        )
        .unwrap_err();
    assert_eq!(String::from(error), "stdout failed");
    assert_eq!(partial.0, b"{");

    let mut printed = Vec::new();
    assert_eq!(
        plan.write(&mut printed, temp.path()).unwrap_err(),
        std::io::Error::from_raw_os_error(21).to_string()
    );
    assert_eq!(printed, stdout);
    for mut invalid in [
        Producer {
            draft: true,
            number: 15,
            comparison: "ahead",
        },
        Producer {
            draft: false,
            number: 16,
            comparison: "ahead",
        },
        Producer {
            draft: false,
            number: 15,
            comparison: "diverged",
        },
    ] {
        assert!(
            Github {
                commands: &mut invalid
            }
            .plan(REPO, &event, "workflow_dispatch", SHA)
            .is_err()
        );
    }
    let auto = json!({"repository":{"full_name":REPO},"workflow_run":run(15)});
    let preview = gh.plan(REPO, &auto, "workflow_run", SHA).unwrap();
    let mut rendered = Vec::new();
    preview.write(&mut rendered, &output).unwrap();
    assert_eq!(
        serde_json::from_slice::<Value>(&rendered).unwrap(),
        json!({"mode":"preview","sha":SHA,"tag":TAG})
    );

    // The latest stable release already contains this preview. Replaying it
    // must still validate the origin, but tests ancestry in the other direction.
    const LATEST: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    struct Rolling {
        producer: Producer,
        calls: Vec<String>,
        ancestry: &'static str,
        covered: &'static str,
        last_page: bool,
        comparison: &'static str,
    }
    impl Commands for Rolling {
        fn body(&mut self, _: &Value) -> Result<String, String> {
            panic!("unexpected write")
        }
        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            assert_eq!(program, "gh");
            let path = args
                .last()
                .unwrap()
                .strip_prefix("repos/owner/copier/")
                .unwrap();
            if path.starts_with("actions/") {
                assert_eq!(&args[..args.len() - 1], ["api", "--paginate", "--slurp"]);
            } else {
                assert_eq!(&args[..args.len() - 1], ["api"]);
            }
            self.calls.push(path.to_string());
            let data = if path == format!("contents/.chrono-harness/release.json?ref={SHA}") {
                let config = json!({"kind":"copier","version":"0.1.0","version_policy":"next_patch","check":{"file":"check.yml"}});
                json!({"content":encode_content(config.to_string().as_bytes())})
            } else if self.last_page && path == "releases?per_page=100&page=1" {
                json!(vec![
                    json!({"tag_name":"v8.9.0","draft":true,"prerelease":false,"published_at":null});
                    100
                ])
            } else if path == "releases?per_page=100&page=1"
                || (self.last_page && path == "releases?per_page=100&page=2")
            {
                json!([{"tag_name":"v0.1.1","draft":false,"prerelease":false,"published_at":"2026-12-02T00:00:00Z"}])
            } else if path == "git/ref/tags/v0.1.1" {
                json!({"object":{"type":"commit","sha":LATEST}})
            } else if path == format!("compare/{LATEST}...main") {
                json!({"status":self.ancestry})
            } else if path == format!("compare/{LATEST}...{SHA}") {
                json!({"status":self.comparison})
            } else if path == "git/matching-refs/tags/v0.1.2" {
                json!([])
            } else if path == format!("compare/{SHA}...main") {
                json!({"status":self.covered})
            } else {
                return self.producer.execute(program, args);
            };
            Ok(Reply {
                exit: 0,
                stdout: serde_json::to_vec(&data).unwrap(),
            })
        }
    }
    let mut replay = Rolling {
        producer: Producer {
            draft: false,
            number: 15,
            comparison: "behind",
        },
        calls: Vec::new(),
        ancestry: "identical",
        covered: "ahead",
        last_page: false,
        comparison: "behind",
    };
    let config = format!("contents/.chrono-harness/release.json?ref={SHA}");
    let history = [
        config.clone(),
        "releases?per_page=100&page=1".to_string(),
        "git/ref/tags/v0.1.1".to_string(),
        format!("compare/{LATEST}...main"),
        format!("git/ref/tags/{TAG}"),
        config,
        format!("releases/tags/{TAG}"),
        format!(
            "actions/workflows/check.yml/runs?event=push&branch=dev&head_sha={SHA}&per_page=100"
        ),
        format!("compare/{LATEST}...{SHA}"),
        format!("compare/{SHA}...dev"),
        format!("compare/{SHA}...main"),
    ];
    let plan = Github {
        commands: &mut replay,
    }
    .plan(REPO, &event, "workflow_dispatch", SHA);
    assert_eq!(replay.calls, history);
    assert_eq!(
        plan.unwrap().fields(),
        [
            ("mode", "complete".into()),
            ("sha", LATEST.into()),
            ("tag", "v0.1.1".into())
        ]
    );
    replay.ancestry = "behind";
    replay.calls.clear();
    let rejected = Github {
        commands: &mut replay,
    }
    .plan(REPO, &event, "workflow_dispatch", SHA);
    assert_eq!(
        rejected.unwrap_err(),
        "branch does not contain the selected commit"
    );
    assert_eq!(replay.calls, &history[..4]);
    replay.ancestry = "identical";
    // A full page of drafts must not hide a public version on the final page.
    replay.last_page = true;
    let mut paged = history.to_vec();
    paged.insert(2, "releases?per_page=100&page=2".into());
    replay.calls.clear();
    let again = Github {
        commands: &mut replay,
    }
    .plan(REPO, &event, "workflow_dispatch", SHA)
    .unwrap();
    assert_eq!(replay.calls, paged);
    assert_eq!(
        again.fields(),
        [
            ("mode", "complete".into()),
            ("sha", LATEST.into()),
            ("tag", "v0.1.1".into())
        ]
    );
    replay.comparison = "ahead";
    replay.calls.clear();
    let next = Github {
        commands: &mut replay,
    }
    .plan(REPO, &auto, "workflow_run", SHA)
    .unwrap();
    let mut fresh = paged[..5].to_vec();
    fresh.extend([
        format!("compare/{LATEST}...{SHA}"),
        format!("compare/{SHA}...dev"),
        "git/matching-refs/tags/v0.1.2".into(),
    ]);
    assert_eq!(replay.calls, fresh);
    assert_eq!(
        next.fields(),
        [
            ("mode", "preview".into()),
            ("sha", SHA.into()),
            ("tag", "v0.1.2-alpha.15".into())
        ]
    );
    replay.comparison = "diverged";
    replay.calls.clear();
    let bad = Github {
        commands: &mut replay,
    }
    .plan(REPO, &auto, "workflow_run", SHA);
    assert_eq!(
        bad.unwrap_err(),
        "candidate diverges from stable or has an unknown ancestry"
    );
    assert_eq!(replay.calls, &fresh[..6]);
    replay.comparison = "behind";
    replay.last_page = false;
    replay.covered = "behind";
    replay.calls.clear();
    let failure = Github {
        commands: &mut replay,
    }
    .plan(REPO, &event, "workflow_dispatch", SHA);
    assert_eq!(replay.calls, history);
    assert_eq!(
        failure.err().unwrap(),
        "preview is outside development or main cannot fast-forward"
    );
    replay.producer.number = 16;
    replay.calls.clear();
    let failure = Github {
        commands: &mut replay,
    }
    .plan(REPO, &event, "workflow_dispatch", SHA);
    assert_eq!(replay.calls, &history[..8]);
    assert!(
        failure
            .err()
            .unwrap()
            .contains("no successful check.yml dev push 15")
    );
    replay.calls.clear();
    let main_event = json!({"repository":{"full_name":REPO},"workflow_run":{"head_branch":"main"}});
    let ignored = Github {
        commands: &mut replay,
    }
    .plan(REPO, &main_event, "workflow_run", SHA)
    .unwrap();
    assert_eq!(ignored.fields(), [("mode", "complete".into())]);
    assert!(replay.calls.is_empty());
}

#[cfg(not(verus_keep_ghost))]
fn encode_content(bytes: &[u8]) -> String {
    use base64::{Engine, engine::general_purpose::STANDARD};
    STANDARD.encode(bytes)
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn component_workflow_binds_pushes_and_only_refreshes_on_requested_dispatch() {
    use chrono_host_release::publication::{Commands, Reply};
    use chrono_host_release::verified_recipe::component_pin::host::workflow_request;
    use std::collections::BTreeMap;
    struct Refs;
    impl Commands for Refs {
        fn body(&mut self, _: &Value) -> Result<String, String> {
            panic!("unexpected write")
        }
        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            assert_eq!(program, "gh");
            assert_eq!(
                args,
                [
                    "api",
                    "--method",
                    "GET",
                    "repos/owner/tool/git/ref/tags/v1.2.3"
                ]
            );
            Ok(Reply{exit:0,stdout:br#"{"object":{"type":"commit","sha":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}}"#.to_vec()})
        }
    }
    let mut env: BTreeMap<String, String> = [
        ("GITHUB_REPOSITORY", "owner/tool"),
        ("GITHUB_EVENT_NAME", "push"),
        ("TAG", "v1.2.3"),
        ("GITHUB_SHA", "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"),
        ("COMPANION", ""),
        ("BINARY", "chrono-tool"),
    ]
    .into_iter()
    .map(|(k, v)| (k.into(), v.into()))
    .collect();
    let read = |env: &BTreeMap<String, String>, refresh| {
        workflow_request(&mut Refs, env, "fixed/setup-component.yml".into(), refresh)
    };
    assert!(
        read(&env, true)
            .err()
            .unwrap()
            .contains("differs from the push")
    );
    env.insert("GITHUB_SHA".into(), "a".repeat(40));
    let request = read(&env, true).unwrap();
    assert_eq!(request.companion, None);
    assert!(!request.refresh);
    env.insert("GITHUB_EVENT_NAME".into(), "workflow_dispatch".into());
    env.insert("COMPANION".into(), "chrono-helper".into());
    let request = read(&env, true).unwrap();
    assert_eq!(request.companion.as_deref(), Some("chrono-helper"));
    assert!(request.refresh);
    assert!(!read(&env, false).unwrap().refresh);
    env.insert("TAG".into(), "v1.2.3-alpha.1".into());
    assert!(read(&env, true).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn component_workflow_resolves_annotated_tags_to_the_pushed_commit() {
    use chrono_host_release::publication::{Commands, Reply};
    use chrono_host_release::verified_recipe::component_pin::host::workflow_request;
    use std::collections::BTreeMap;
    const TAG: &str = "bd059e5983867c7eec87a33f86804ca2c4100662";
    const COMMIT: &str = "5000528bc206ef2d8f724aa9eefc4a575e931236";
    struct Tag {
        target: Value,
        reads: usize,
    }
    impl Commands for Tag {
        fn body(&mut self, _: &Value) -> Result<String, String> {
            panic!("unexpected write")
        }
        fn execute(&mut self, p: &str, args: &[String]) -> Result<Reply, String> {
            assert_eq!(p, "gh");
            assert_eq!(&args[..3], ["api", "--method", "GET"]);
            let path = args[3]
                .strip_prefix("repos/chrono-harness/chrono-harness-judge-registration/")
                .unwrap();
            self.reads += 1;
            let object = if path == "git/ref/tags/v0.1.52" {
                json!({"type":"tag","sha":TAG})
            } else if path == format!("git/tags/{TAG}") {
                self.target.clone()
            } else {
                assert_eq!(path, format!("git/tags/{}", "2".repeat(40)));
                json!({"type":"commit","sha":COMMIT})
            };
            Ok(Reply {
                exit: 0,
                stdout: serde_json::to_vec(&json!({"object":object})).unwrap(),
            })
        }
    }
    let env: BTreeMap<String, String> = [
        (
            "GITHUB_REPOSITORY",
            "chrono-harness/chrono-harness-judge-registration",
        ),
        ("GITHUB_EVENT_NAME", "push"),
        ("TAG", "v0.1.52"),
        ("GITHUB_SHA", COMMIT),
        ("BINARY", "chrono-judge-registration"),
    ]
    .into_iter()
    .map(|(k, v)| (k.into(), v.into()))
    .collect();
    for (target, success, reads) in [
        (json!({"type":"commit","sha":COMMIT}), true, 2),
        (json!({"type":"tag","sha":"2".repeat(40)}), true, 3),
        (json!({"type":"commit","sha":"3".repeat(40)}), false, 2),
        (json!({"type":"tree","sha":COMMIT}), false, 2),
        (json!({"type":"tag","sha":"bad"}), false, 2),
        (json!({"type":"tag","sha":TAG}), false, 5),
    ] {
        let mut api = Tag { target, reads: 0 };
        let result = workflow_request(&mut api, &env, "action.yml".into(), false);
        if success {
            assert_eq!(result.unwrap().source, COMMIT);
        } else {
            assert!(result.is_err());
        }
        assert_eq!(api.reads, reads);
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod dependency_landing {
    use chrono_host_release::publication::{Commands, Reply};
    use chrono_host_release::verified_recipe::template_plan::host::{EventSource, select_event};
    use serde_json::{Value, json};
    use std::collections::VecDeque;

    const REPO: &str = "chrono-harness/chrono-harness-copier";

    struct Replay {
        calls: VecDeque<(String, Vec<String>, Reply)>,
        bodies: VecDeque<Value>,
    }

    impl Replay {
        fn new() -> Self {
            Self {
                calls: VecDeque::new(),
                bodies: VecDeque::new(),
            }
        }

        fn read(&mut self, authenticated: bool, path: String, value: &Value) {
            let (command, args) = if authenticated {
                ("gh", vec!["api".into(), format!("repos/{REPO}/{path}")])
            } else {
                (
                    "curl",
                    vec![
                        "--disable".into(),
                        "--silent".into(),
                        "--show-error".into(),
                        "--write-out".into(),
                        "\n%{http_code}".into(),
                        "--location".into(),
                        "--max-time".into(),
                        "30".into(),
                        format!("https://api.github.com/repos/{REPO}/{path}"),
                    ],
                )
            };
            self.calls.push_back((
                command.into(),
                args,
                Reply {
                    exit: 0,
                    stdout: if authenticated {
                        serde_json::to_vec(value).unwrap()
                    } else {
                        format!("{value}\n200").into_bytes()
                    },
                },
            ));
        }

        fn put(&mut self, head: &str, status: u16, response: Value) {
            self.bodies
                .push_back(json!({"sha": head, "merge_method": "merge"}));
            let args = vec![
                "api".into(),
                "--method".into(),
                "PUT".into(),
                format!("repos/{REPO}/pulls/108/merge"),
                "--include".into(),
                "--input".into(),
                "mock-request".into(),
            ];
            self.calls.push_back((
                "gh".into(),
                args,
                Reply {
                    exit: i32::from(status >= 400),
                    stdout: format!(
                        "HTTP/2 {status}\r\nContent-Type: application/json\r\n\r\n{response}"
                    )
                    .into_bytes(),
                },
            ));
        }

        fn drained(&self) {
            assert!(self.calls.is_empty());
            assert!(self.bodies.is_empty());
        }
    }

    impl Commands for Replay {
        fn execute(&mut self, command: &str, args: &[String]) -> Result<Reply, String> {
            let (expected_command, expected_args, reply) =
                self.calls.pop_front().expect("unexpected command");
            assert_eq!(command, expected_command);
            assert_eq!(args, expected_args);
            Ok(reply)
        }
        fn body(&mut self, value: &Value) -> Result<String, String> {
            assert_eq!(self.bodies.pop_front().as_ref(), Some(value));
            Ok("mock-request".into())
        }
    }

    impl Replay {
        fn raw(&mut self, tool: &str, args: &[&str], exit: i32, result: &str) {
            self.calls.push_back((
                tool.into(),
                args.iter().map(|arg| arg.to_string()).collect(),
                Reply {
                    exit,
                    stdout: result.as_bytes().to_vec(),
                },
            ));
        }

        fn cli_calls(&self) -> Vec<Value> {
            let mut bodies = self.bodies.iter();
            let calls = self.calls.iter().map(|(tool, argv, reply)| {
                let mut argv = argv.clone();
                let expected_body = if let Some(file) = argv.last_mut().filter(|arg| *arg == "mock-request") {
                    *file = "<input>".into();
                    Some(bodies.next().expect("missing expected JSON body"))
                } else {
                    None
                };
                let mut call = json!({"program":tool,"args":argv,"exit":reply.exit,"stdout_bytes":reply.stdout});
                if let Some(body) = expected_body {
                    call["input"] = body.clone();
                }
                call
            }).collect();
            assert!(bodies.next().is_none());
            calls
        }

        fn release_http(
            &mut self,
            method: &str,
            path: &str,
            status: &str,
            reply: &Value,
            body: Option<Value>,
        ) {
            let endpoint = format!("repos/{REPO}/{path}");
            let mut args = vec!["api", "--method", method, &endpoint, "--include"];
            if let Some(body) = body {
                self.bodies.push_back(body);
                args.extend(["--input", "mock-request"]);
            }
            let exit = i32::from(status.starts_with("404 "));
            self.raw(
                "gh",
                &args,
                exit,
                &format!("HTTP/2 {status}\r\n\r\n{reply}"),
            );
        }

        fn pages(&mut self, path: &str, total: usize, rows: &[Value]) {
            self.split_pages(path, total, &[], rows);
        }

        fn split_pages(&mut self, path: &str, total: usize, first: &[Value], last: &[Value]) {
            let body = json!([{"total_count":total,"workflow_runs":first},{"workflow_runs":last}]);
            self.raw(
                "gh",
                &[
                    "api",
                    "--paginate",
                    "--slurp",
                    &format!("repos/{REPO}/{path}&per_page=100"),
                ],
                0,
                &body.to_string(),
            );
        }
    }

    fn mismatched_recovery(number: u64, revision: &str) {
        use chrono_host_release::verified_recipe::template_plan::host::recover;
        let mut data = fixture();
        let sha = data["run"]["head_sha"].as_str().unwrap();
        let mut r = Replay::new();
        r.read(true, "pulls/108".into(), &data["pull"]);
        r.pages(
            &format!("actions/runs?event=dynamic&head_sha={sha}"),
            1,
            std::slice::from_ref(&data["run"]),
        );

        // The attempt and all subsequent originals agree with each other.
        // Only the initial request can distinguish the wrong landing.
        data["run"]["head_sha"] = json!(revision);
        data["associated"][0]["number"] = json!(number);
        data["associated"][0]["merge_commit_sha"] = json!(revision);
        data["pull"]["number"] = json!(number);
        data["pull"]["merge_commit_sha"] = json!(revision);
        data["commit"]["sha"] = json!(revision);
        r.read(
            true,
            "actions/runs/45895050659/attempts/1".into(),
            &data["run"],
        );
        r.read(
            true,
            format!("commits/{revision}/pulls?per_page=100&page=1"),
            &data["associated"],
        );
        r.read(true, format!("pulls/{number}"), &data["pull"]);
        r.read(true, format!("git/commits/{revision}"), &data["commit"]);
        let mut stderr = Vec::new();
        assert_eq!(
            recover(&mut r, REPO, 108, Some("copier.yml"), &mut stderr),
            Err("selected landing differs from the requested PR".into())
        );
        assert!(stderr.is_empty());
        r.drained();
    }

    #[test]
    fn recovery_rejects_another_pr_at_the_same_commit_before_reading_history() {
        mismatched_recovery(109, fixture()["run"]["head_sha"].as_str().unwrap());
    }

    #[test]
    fn recovery_rejects_another_commit_for_the_same_pr_before_reading_history() {
        mismatched_recovery(108, &"b".repeat(40));
    }

    #[test]
    fn recovery_counts_all_matches_before_decoding_the_unique_attempt() {
        use chrono_host_release::verified_recipe::template_plan::host::recover;
        let data = fixture();
        let sha = data["run"]["head_sha"].as_str().unwrap();
        let mut missing = data["run"].clone();
        missing["id"] = Value::Null;
        missing["run_attempt"] = Value::Null;
        let mut invalid_attempt = missing.clone();
        invalid_attempt["id"] = json!(3);
        let mut failed = missing.clone();
        failed["conclusion"] = json!("failure");
        let mut other = missing.clone();
        other["head_sha"] = json!("c".repeat(40));
        let mut unrelated = missing.clone();
        unrelated["path"] = json!("other");
        for (mut rows, expected) in [
            (
                vec![missing.clone(); 3],
                format!("expected one successful CodeQL run for {sha}, found 3"),
            ),
            (vec![missing], "invalid id".into()),
            (vec![invalid_attempt], "invalid run_attempt".into()),
        ] {
            rows.insert(0, failed.clone());
            rows.extend([other.clone(), unrelated.clone()]);
            let mut r = Replay::new();
            r.read(true, "pulls/108".into(), &data["pull"]);
            r.pages(
                &format!("actions/runs?event=dynamic&head_sha={sha}"),
                rows.len(),
                &rows,
            );
            let mut stderr = Vec::new();
            assert_eq!(
                recover(&mut r, REPO, 108, Some("copier.yml"), &mut stderr),
                Err(expected)
            );
            assert!(stderr.is_empty());
            r.drained();
        }
    }

    #[test]
    fn recovery_binds_the_original_codeql_attempt_before_dispatching_once_or_reusing_a_run() {
        use chrono_host_release::verified_recipe::template_plan::host::recover;
        let data = fixture();
        let sha = data["run"]["head_sha"].as_str().unwrap();
        let mut run = data["run"].clone();
        run["created_at"] = json!("2026-11-27T00:00:00Z");
        let source = format!("actions/runs?event=dynamic&head_sha={sha}");
        for (total, rows) in [
            (1, vec![]),
            (0, vec![]),
            (2, vec![run.clone(), run.clone()]),
        ] {
            let mut r = Replay::new();
            r.read(true, "pulls/108".into(), &data["pull"]);
            r.pages(&source, total, &rows);
            let err = recover(&mut r, REPO, 108, Some("copier.yml"), &mut Vec::new()).unwrap_err();
            assert!(err.contains(if total == 1 {
                "incomplete run list"
            } else {
                "expected one successful CodeQL"
            }));
            r.drained();
        }
        for action in ["identified", "existing", "dispatched"] {
            let mut r = Replay::new();
            r.read(true, "pulls/108".into(), &data["pull"]);
            r.pages(&source, 1, &[run.clone()]);
            r.read(true, "actions/runs/45895050659/attempts/1".into(), &run);
            r.read(
                true,
                format!("commits/{sha}/pulls?per_page=100&page=1"),
                &data["associated"],
            );
            r.read(true, "pulls/108".into(), &data["pull"]);
            r.read(true, format!("git/commits/{sha}"), &data["commit"]);
            let workflow = (action != "identified").then_some("copier.yml");
            if workflow.is_some() {
                let rows = if action == "existing" {
                    vec![
                        json!({"display_title":"CodeQL 45895050659/1","event":"workflow_dispatch",
                        "html_url":"previous run URL","run_attempt":1,"head_sha":"a".repeat(40),
                        "status":"completed","conclusion":"failure"}),
                    ]
                } else {
                    vec![]
                };
                r.pages("actions/workflows/copier.yml/runs?branch=dev&created=%3E%3D2026-11-27T00%3A00%3A00Z",rows.len(), &rows);
                if action == "dispatched" {
                    r.raw(
                        "gh",
                        &[
                            "workflow",
                            "run",
                            "copier.yml",
                            "--repo",
                            REPO,
                            "--ref",
                            "dev",
                            "-f",
                            "codeql_attempt=45895050659/1",
                        ],
                        0,
                        "recovery run URL\n",
                    );
                }
            }
            let mut err = Vec::new();
            let raw = recover(&mut r, REPO, 108, workflow, &mut err).unwrap();
            let result: Value = serde_json::from_str(&raw).unwrap();
            assert_eq!(result["outcome"], action);
            assert_eq!(result["landing"]["sha"], sha);
            assert_eq!(result["codeql_attempt"], "45895050659/1");
            if action == "existing" {
                assert_eq!(result["runs"][0]["conclusion"], "failure");
            }
            if action == "dispatched" {
                assert_eq!(result["receipt"], "recovery run URL");
            }
            assert_eq!(err.is_empty(), action != "dispatched");
            r.drained();
        }
    }

    fn recovery_history(total: usize, first: &[Value], last: &[Value]) -> Replay {
        recovery_history_at(
            "2026-11-27T00:00:00Z",
            "%3E%3D2026-11-27T00%3A00%3A00Z",
            total,
            first,
            last,
        )
    }

    fn recovery_history_at(
        created: &str,
        encoded: &str,
        total: usize,
        first: &[Value],
        last: &[Value],
    ) -> Replay {
        let data = fixture();
        let sha = data["run"]["head_sha"].as_str().unwrap();
        let mut run = data["run"].clone();
        run["run_attempt"] = json!(2);
        run["created_at"] = json!(created);
        let mut r = Replay::new();
        r.read(true, "pulls/108".into(), &data["pull"]);
        r.pages(
            &format!("actions/runs?event=dynamic&head_sha={sha}"),
            1,
            std::slice::from_ref(&run),
        );
        r.read(true, "actions/runs/45895050659/attempts/2".into(), &run);
        r.read(
            true,
            format!("commits/{sha}/pulls?per_page=100&page=1"),
            &data["associated"],
        );
        r.read(true, "pulls/108".into(), &data["pull"]);
        r.read(true, format!("git/commits/{sha}"), &data["commit"]);
        r.split_pages(
            &format!("actions/workflows/landing.yaml/runs?branch=dev&created={encoded}"),
            total,
            first,
            last,
        );
        r
    }

    #[test]
    fn recovery_encodes_the_created_filter_before_reading_existing_runs() {
        use chrono_host_release::verified_recipe::template_plan::host::recover;
        let run = json!({"display_title":"CodeQL 45895050659/2","event":"workflow_dispatch",
            "html_url":"existing","run_attempt":1,"status":"queued","conclusion":null});
        for (created, encoded) in [
            (
                "2026-11-27T00:00:00+08:00",
                "%3E%3D2026-11-27T00%3A00%3A00%2B08%3A00",
            ),
            (
                " +é/中&%~_.-AZaz09",
                "%3E%3D+%2B%C3%A9%2F%E4%B8%AD%26%25~_.-AZaz09",
            ),
            ("", "%3E%3D"),
        ] {
            let mut r = recovery_history_at(created, encoded, 1, &[], std::slice::from_ref(&run));
            let mut stderr = Vec::new();
            let raw = recover(&mut r, REPO, 108, Some("landing.yaml"), &mut stderr).unwrap();
            let result: Value = serde_json::from_str(&raw).unwrap();
            assert_eq!(result["outcome"], "existing");
            assert_eq!(result["runs"][0]["url"], "existing");
            assert!(stderr.is_empty());
            r.drained();
        }
    }

    #[test]
    fn recovery_checks_the_total_before_the_pages_and_the_pages_before_the_count() {
        use chrono_host_release::verified_recipe::template_plan::host::recover;
        for (body, expected) in [
            (json!([]), "invalid total_count"),
            (json!([{"jobs":[]}]), "invalid total_count"),
            (
                json!([{"total_count":8,"workflow_runs":[]},{"workflow_runs":{}}]),
                "invalid response page",
            ),
            (
                json!([{"total_count":8,"workflow_runs":[]},{"workflow_runs":[]}]),
                "GitHub returned an incomplete run list",
            ),
        ] {
            let mut r = recovery_history(0, &[], &[]);
            r.calls.back_mut().unwrap().2.stdout = body.to_string().into_bytes();
            let mut notices = Vec::new();
            assert_eq!(
                recover(&mut r, REPO, 108, Some("landing.yaml"), &mut notices),
                Err(expected.into())
            );
            assert!(notices.is_empty());
            r.drained();
        }
    }

    #[test]
    fn publication_checks_kind_before_dist_and_landing_after_the_tag() {
        use chrono_host_release::verified_recipe::template_publish::host::{
            Env, Github, publish, publish_script,
        };
        use std::collections::BTreeMap;

        const SHA: &str = "1111111111111111111111111111111111111111";
        const TAG: &str = "v1.2.3-alpha.7";
        let mut env = Env(BTreeMap::from([
            ("MODE".into(), "preview".into()),
            ("TAG".into(), TAG.into()),
            ("SOURCE_SHA".into(), SHA.into()),
        ]));
        let config = |value: Value| {
            let mut r = Replay::new();
            r.read(
                true,
                format!("contents/.chrono-harness/release.json?ref={SHA}"),
                &json!({"content":super::encode_content(value.to_string().as_bytes())}),
            );
            r
        };
        let check = |make: &dyn Fn() -> Replay, env: &Env, native: &str, script: &str| {
            for source in [false, true] {
                let mut r = make();
                let mut github = Github {
                    commands: &mut r,
                    repo: REPO,
                };
                let error = if source {
                    publish_script(&mut github, env, true)
                        .unwrap_err()
                        .to_string()
                } else {
                    publish(&mut github, env).unwrap_err()
                };
                assert_eq!(error, if source { script } else { native });
                r.drained();
            }
        };
        for (value, message) in [
            (json!({}), "missing kind"),
            (json!({"kind":false}), "missing kind"),
            (json!({"kind":"other"}), "unsupported product"),
        ] {
            check(
                &|| config(value.clone()),
                &env,
                message,
                &format!("ValueError: {message}"),
            );
        }
        check(
            &|| config(json!({"kind":"copier"})),
            &env,
            "missing DIST",
            "KeyError: 'DIST'",
        );
        for value in [
            json!({"kind":"binary"}),
            json!({"kind":"binary","binary":false}),
        ] {
            check(
                &|| config(value.clone()),
                &env,
                "missing binary",
                "ValueError: missing binary",
            );
        }
        for value in [
            json!({"kind":"copier","binary":false}),
            json!({"kind":"binary","binary":""}),
        ] {
            check(
                &|| config(value.clone()),
                &env,
                "missing DIST",
                "KeyError: 'DIST'",
            );
        }

        let temp = tempfile::tempdir().unwrap();
        env.0
            .insert("DIST".into(), temp.path().to_str().unwrap().into());
        for (input, native, script) in [
            (
                "{",
                "EOF while parsing an object at line 1 column 1",
                "json.decoder.JSONDecodeError: Expecting property name enclosed in double quotes: line 1 column 2 (char 1)",
            ),
            (
                r#"{"sha":"other"}"#,
                "landing preview source differs from publication",
                "ValueError: landing preview source differs from publication",
            ),
        ] {
            env.0.insert("LANDING".into(), input.into());
            let landing = || {
                let mut r = config(json!({"kind":"copier"}));
                for (path, exit, response) in [
                    (
                        "git/matching-refs/tags/v1.2.3-alpha.",
                        0,
                        "HTTP/2 200 OK\r\n\r\n[]",
                    ),
                    (
                        "releases/tags/v1.2.3-alpha.7",
                        1,
                        "HTTP/2 404 Not Found\r\n\r\n{}",
                    ),
                    ("releases?per_page=100&page=1", 0, "HTTP/2 200 OK\r\n\r\n[]"),
                    (
                        "git/ref/tags/v1.2.3-alpha.7",
                        1,
                        "HTTP/2 404 Not Found\r\n\r\n{}",
                    ),
                ] {
                    r.raw(
                        "gh",
                        &[
                            "api",
                            "--method",
                            "GET",
                            &format!("repos/{REPO}/{path}"),
                            "--include",
                        ],
                        exit,
                        response,
                    );
                }
                let reference = format!("refs/tags/{TAG}");
                r.bodies.push_back(json!({"ref":reference,"sha":SHA}));
                let reply = json!({"ref":reference,"object":{"type":"commit","sha":SHA}});
                r.raw(
                    "gh",
                    &[
                        "api",
                        "--method",
                        "POST",
                        &format!("repos/{REPO}/git/refs"),
                        "--include",
                        "--input",
                        "mock-request",
                    ],
                    0,
                    &format!("HTTP/2 201 Created\r\n\r\n{reply}"),
                );
                r
            };
            check(&landing, &env, native, script);
        }
    }

    #[test]
    fn landing_preview_reads_the_named_ref_before_looking_up_the_release() {
        use chrono_host_release::verified_recipe::template_publish::host::{Env, Github, publish};
        use std::collections::BTreeMap;

        const SHA: &str = "1111111111111111111111111111111111111111";
        let dist = tempfile::tempdir().unwrap();
        let env = Env(BTreeMap::from([
            ("MODE".into(), "preview".into()),
            ("TAG".into(), "v1.2.3-alpha.7".into()),
            ("SOURCE_SHA".into(), SHA.into()),
            ("DIST".into(), dist.path().to_str().unwrap().into()),
            ("LANDING".into(), json!({"sha": SHA}).to_string()),
        ]));

        for (reference, expected) in [
            (json!(false), Err("missing ref".to_owned())),
            (
                json!("refs/tags/v1.2.3-alpha.6"),
                Ok(Some(format!(
                    "Dependency landing {SHA} already has preview v1.2.3-alpha.6"
                ))),
            ),
        ] {
            let mut r = Replay::new();
            r.read(
                true,
                format!("contents/.chrono-harness/release.json?ref={SHA}"),
                &json!({"content":super::encode_content(br#"{"kind":"copier"}"#)}),
            );
            r.release_http(
                "GET",
                "git/matching-refs/tags/v1.2.3-alpha.",
                "200 OK",
                &json!([{"ref":reference,"name":"refs/tags/v1.2.3-alpha.5",
                    "object":{"type":"commit","sha":SHA}}]),
                None,
            );
            if expected.is_ok() {
                r.release_http(
                    "GET",
                    "releases/tags/v1.2.3-alpha.6",
                    "200 OK",
                    &json!({"tag_name":"v1.2.3-alpha.6","prerelease":true,"draft":false,"assets":[]}),
                    None,
                );
            }
            let mut github = Github {
                commands: &mut r,
                repo: REPO,
            };
            assert_eq!(publish(&mut github, &env), expected);
            r.drained();
        }
    }

    #[test]
    fn publication_reads_back_the_exact_landing_body_before_publishing() {
        use chrono_host_release::verified_recipe::template_publish::host::{Env, Github, publish};
        use std::collections::BTreeMap;

        const SHA: &str = "1111111111111111111111111111111111111111";
        const TAG: &str = "v1.2.3-alpha.7";
        const BODY: &str = concat!(
            "Preview of 1111111111111111111111111111111111111111\n\nDependency landing\n",
            r#"{"sha": "1111111111111111111111111111111111111111", "z": "\u00e9\ud83d\ude00\\\"a,b:c"}"#
        );
        let dist = tempfile::tempdir().unwrap();
        let env = Env(BTreeMap::from([
            ("MODE".into(), "preview".into()),
            ("TAG".into(), TAG.into()),
            ("SOURCE_SHA".into(), SHA.into()),
            ("DIST".into(), dist.path().to_str().unwrap().into()),
            (
                "LANDING".into(),
                r#"{"z":"é😀\\\"a,b:c","sha":"1111111111111111111111111111111111111111"}"#.into(),
            ),
        ]));
        let tag_path = format!("git/ref/tags/{TAG}");
        let tag_ref = format!("refs/tags/{TAG}");
        let reference = json!({"ref":tag_ref,"object":{"type":"commit","sha":SHA}});
        let release = |body: &str, draft: bool| {
            json!({"id":10,"tag_name":TAG,"target_commitish":SHA,"name":TAG,
                "draft":draft,"prerelease":true,"assets":[],"body":body})
        };
        let http = Replay::release_http;

        for (second_body, expected) in [
            (BODY.to_owned(), Ok(None)),
            (
                BODY.replacen("a,b:c", "a,b;c", 1),
                Err("different build origins on draft".to_owned()),
            ),
        ] {
            let mut r = Replay::new();
            r.read(
                true,
                format!("contents/.chrono-harness/release.json?ref={SHA}"),
                &json!({"content":super::encode_content(br#"{"kind":"copier"}"#)}),
            );
            for (path, status, reply) in [
                ("git/matching-refs/tags/v1.2.3-alpha.", "200 OK", json!([])),
                ("releases/tags/v1.2.3-alpha.7", "404 Not Found", json!({})),
                ("releases?per_page=100&page=1", "200 OK", json!([])),
                (tag_path.as_str(), "404 Not Found", json!({})),
            ] {
                http(&mut r, "GET", path, status, &reply, None);
            }
            http(
                &mut r,
                "POST",
                "git/refs",
                "201 Created",
                &reference,
                Some(json!({"ref":tag_ref,"sha":SHA})),
            );
            http(
                &mut r,
                "POST",
                "releases",
                "201 Created",
                &release(BODY, true),
                Some(json!({"tag_name":TAG,"target_commitish":SHA,"name":TAG,
                    "body":BODY,"draft":true,"prerelease":true})),
            );
            http(
                &mut r,
                "GET",
                "releases/10",
                "200 OK",
                &release(BODY, true),
                None,
            );
            http(&mut r, "GET", &tag_path, "200 OK", &reference, None);
            http(
                &mut r,
                "GET",
                "releases/10",
                "200 OK",
                &release(&second_body, true),
                None,
            );
            if expected.is_ok() {
                http(&mut r, "GET", &tag_path, "200 OK", &reference, None);
                http(
                    &mut r,
                    "PATCH",
                    "releases/10",
                    "200 OK",
                    &release(BODY, false),
                    Some(json!({"draft":false})),
                );
            }
            let mut github = Github {
                commands: &mut r,
                repo: REPO,
            };
            assert_eq!(publish(&mut github, &env), expected);
            r.drained();
            assert!(std::fs::read_dir(dist.path()).unwrap().next().is_none());
        }
    }

    #[test]
    fn binary_preview_reads_back_the_exact_pretty_build_origins_before_publishing() {
        use chrono_host_release::verified_recipe::template_publish::host::{Env, Github, publish};
        use std::collections::BTreeMap;
        use std::fs;

        const SHA: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        const TAG: &str = "v1.2.3-alpha.7";
        const MAC: &str = "product-macos-aarch64";
        const LINUX: &str = "product-linux-x86_64";
        const MAC_DIGEST: &str = "348a629f5ceed032c3e8706ec47d9bfafb00fb4250b018dd965435ca50cb836e";
        const LINUX_DIGEST: &str =
            "caf90169eefa5f807d577486b9f795ab86ae2983c5c20806cff959117e90af18";
        const MANIFEST_DIGEST: &str =
            "1c920e02181edc213a8c77ea0d7609ad45f72d1780a21ecbc0f717fac48d30ea";
        const BODY: &str = r#"Preview of aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa

Build origins

```json
{
  "builds": {
    "product-linux-x86_64": {
      "archive_sha256": "sha256:dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd",
      "artifact": 20,
      "attempt": 1,
      "file_sha256": "caf90169eefa5f807d577486b9f795ab86ae2983c5c20806cff959117e90af18",
      "job": 120,
      "run": 5
    },
    "product-macos-aarch64": {
      "archive_sha256": "sha256:dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd",
      "artifact": 21,
      "attempt": 1,
      "file_sha256": "348a629f5ceed032c3e8706ec47d9bfafb00fb4250b018dd965435ca50cb836e",
      "job": 121,
      "run": 5
    }
  },
  "check": {
    "attempt": 2,
    "run": 3
  },
  "source": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
}
```"#;

        let mut fixture = super::workflow_origin_fixture(REPO, 1, 1);
        fixture["macos"]["file"] = json!(MAC_DIGEST);
        fixture["linux"]["file"] = json!(LINUX_DIGEST);
        let (origin_replies, receipts) = super::workflow_origin_replies(&fixture);
        let temp = tempfile::tempdir().unwrap();
        let event = temp.path().join("event.json");
        fs::write(&event, br#"{"workflow_run":{"id":3,"run_attempt":2}}"#).unwrap();
        let tag_path = format!("git/ref/tags/{TAG}");
        let tag_ref = format!("refs/tags/{TAG}");
        let reference = json!({"ref":tag_ref,"object":{"type":"commit","sha":SHA}});
        let uploaded = [
            ("SHA256SUMS", MANIFEST_DIGEST),
            (LINUX, LINUX_DIGEST),
            (MAC, MAC_DIGEST),
        ]
        .map(|(name, digest)| json!({"name":name,"state":"uploaded","digest":format!("sha256:{digest}")}));
        let release = |body: &str, draft: bool, assets: &[Value]| {
            json!({"id":10,"tag_name":TAG,"target_commitish":SHA,"name":TAG,
                "draft":draft,"prerelease":true,"assets":assets,"body":body})
        };

        for (second_body, expected) in [
            (BODY.to_owned(), Ok(None)),
            (
                BODY.replacen("\n  \"builds\":", "\n\t \"builds\":", 1),
                Err("different build origins on draft".to_owned()),
            ),
        ] {
            let dist = tempfile::tempdir_in(temp.path()).unwrap();
            fs::write(dist.path().join(MAC), b"mac").unwrap();
            fs::write(dist.path().join(LINUX), b"linux").unwrap();
            let env = Env(BTreeMap::from([
                ("MODE".into(), "preview".into()),
                ("TAG".into(), TAG.into()),
                ("SOURCE_SHA".into(), SHA.into()),
                ("DIST".into(), dist.path().to_str().unwrap().into()),
                ("GITHUB_EVENT_PATH".into(), event.to_str().unwrap().into()),
                ("GITHUB_RUN_ID".into(), "5".into()),
                ("GITHUB_RUN_ATTEMPT".into(), "2".into()),
                (
                    "GITHUB_SHA".into(),
                    fixture["workflow_sha"].as_str().unwrap().into(),
                ),
                ("BUILD_RECEIPTS".into(), receipts.to_string()),
            ]));
            let mut r = Replay::new();
            r.read(
                true,
                format!("contents/.chrono-harness/release.json?ref={SHA}"),
                &json!({"content":super::encode_content(br#"{"kind":"binary","binary":"product","check":{"file":"check.yml","path":"decoy.yml"}}"#)}),
            );
            r.release_http(
                "GET",
                &format!("releases/tags/{TAG}"),
                "404 Not Found",
                &json!({}),
                None,
            );
            r.release_http(
                "GET",
                "releases?per_page=100&page=1",
                "200 OK",
                &json!([]),
                None,
            );
            for (path, reply) in &origin_replies {
                if path.ends_with("/jobs?per_page=100") {
                    r.raw(
                        "gh",
                        &[
                            "api",
                            "--paginate",
                            "--slurp",
                            &format!("repos/{REPO}/{path}"),
                        ],
                        0,
                        &reply.to_string(),
                    );
                } else {
                    r.release_http("GET", path, "200 OK", reply, None);
                }
            }
            r.release_http("GET", &tag_path, "404 Not Found", &json!({}), None);
            r.release_http(
                "POST",
                "git/refs",
                "201 Created",
                &reference,
                Some(json!({"ref":tag_ref,"sha":SHA})),
            );
            r.release_http(
                "POST",
                "releases",
                "201 Created",
                &release(BODY, true, &[]),
                Some(json!({"tag_name":TAG,"target_commitish":SHA,"name":TAG,
                    "body":BODY,"draft":true,"prerelease":true})),
            );
            r.release_http(
                "GET",
                "releases/10",
                "200 OK",
                &release(BODY, true, &[]),
                None,
            );
            r.release_http("GET", &tag_path, "200 OK", &reference, None);
            let sums = dist.path().join("SHA256SUMS");
            let linux = dist.path().join(LINUX);
            let mac = dist.path().join(MAC);
            r.raw(
                "gh",
                &[
                    "release",
                    "upload",
                    TAG,
                    sums.to_str().unwrap(),
                    linux.to_str().unwrap(),
                    mac.to_str().unwrap(),
                    "--repo",
                    REPO,
                ],
                0,
                "",
            );
            r.release_http(
                "GET",
                "releases/10",
                "200 OK",
                &release(&second_body, true, &uploaded),
                None,
            );
            if expected.is_ok() {
                r.release_http("GET", &tag_path, "200 OK", &reference, None);
                r.release_http(
                    "PATCH",
                    "releases/10",
                    "200 OK",
                    &release(BODY, false, &uploaded),
                    Some(json!({"draft":false})),
                );
            }
            let cli = tempfile::tempdir().unwrap();
            let root = cli.path();
            super::mock(root, "gh");
            let calls = r.cli_calls();
            let mut vars = env
                .0
                .iter()
                .map(|(key, value)| (key.as_str(), value.as_str()))
                .collect::<Vec<_>>();
            vars.extend([("GITHUB_REPOSITORY", REPO), ("GH_TOKEN", "fixture")]);
            for (args, rejected) in [(&[][..], 2), (&["--copier-cli"][..], 1)] {
                fs::write(root.join("mock.json"), serde_json::to_vec(&calls).unwrap()).unwrap();
                fs::write(root.join("calls"), "0").unwrap();
                let out = super::run_cli(root, "publish-template-release", args, b"", &vars);
                assert_eq!(
                    fs::read_to_string(root.join("calls")).unwrap(),
                    calls.len().to_string(),
                    "{out:?}",
                );
                assert!(out.stdout.is_empty());
                match &expected {
                    Ok(_) => {
                        assert_eq!(out.status.code(), Some(0), "{out:?}");
                        assert!(out.stderr.is_empty());
                    }
                    Err(reason) => {
                        assert_eq!(out.status.code(), Some(rejected), "{out:?}");
                        let diagnostic = if args.is_empty() {
                            format!("{reason}\n")
                        } else {
                            format!("ValueError: {reason}\n")
                        };
                        assert_eq!(out.stderr, diagnostic.as_bytes());
                    }
                }
            }
            let mut github = Github {
                commands: &mut r,
                repo: REPO,
            };
            assert_eq!(publish(&mut github, &env), expected);
            r.drained();
            assert_eq!(
                fs::read_to_string(sums).unwrap(),
                format!("{MAC_DIGEST}  {MAC}\n{LINUX_DIGEST}  {LINUX}\n"),
            );
            assert_eq!(fs::read(mac).unwrap(), b"mac");
            assert_eq!(fs::read(linux).unwrap(), b"linux");
        }
    }

    #[test]
    fn publication_inputs_preserve_numeric_spelling_and_stop_at_the_first_error() {
        use chrono_host_release::verified_recipe::template_publish::host::{Env, Github, origins};
        use std::collections::BTreeMap;
        let temp = tempfile::tempdir().unwrap();
        let event = temp.path().join("event.json");
        let check = json!({"check":{"file":"check.yml"}});
        let mut env = Env(BTreeMap::from([
            ("GITHUB_EVENT_PATH".into(), event.to_str().unwrap().into()),
            ("GITHUB_RUN_ID".into(), "+005".into()),
            ("GITHUB_RUN_ATTEMPT".into(), "02".into()),
            ("GITHUB_SHA".into(), "sha".into()),
            ("BUILD_RECEIPTS".into(), "{}".into()),
        ]));
        let verify = |id: Value,
                      attempt: Value,
                      env: &Env,
                      config: &Value,
                      path: Option<&str>,
                      expected: &str| {
            std::fs::write(
                &event,
                json!({"workflow_run":{"id":id,"run_attempt":attempt}}).to_string(),
            )
            .unwrap();
            let mut r = Replay::new();
            if let Some(path) = path {
                r.raw(
                    "gh",
                    &[
                        "api",
                        "--method",
                        "GET",
                        &format!("repos/{REPO}/{path}"),
                        "--include",
                    ],
                    0,
                    "HTTP/2 200 OK\r\n\r\n{}",
                );
            }
            let result = origins(
                &mut Github {
                    commands: &mut r,
                    repo: REPO,
                },
                env,
                config,
                "sha",
                "product",
                &BTreeMap::new(),
            );
            assert_eq!(result.unwrap_err(), expected);
            r.drained();
        };
        for bad in [
            json!(true),
            json!(null),
            json!(-1),
            json!(1.0),
            json!("+"),
            json!(" 2"),
            json!("１２"),
            json!("18446744073709551616"),
        ] {
            verify(bad, json!(false), &env, &check, None, "invalid id");
        }
        verify(
            json!(3),
            json!(""),
            &env,
            &check,
            None,
            "invalid run_attempt",
        );
        let missing = json!({"check":{"file":false,"path":"decoy.yml"}});
        env.0.remove("GITHUB_RUN_ID");
        verify(
            json!(3),
            json!(2),
            &env,
            &missing,
            None,
            "missing GITHUB_RUN_ID",
        );
        env.0.insert("GITHUB_RUN_ID".into(), "-1".into());
        verify(
            json!(3),
            json!(2),
            &env,
            &missing,
            None,
            "invalid GITHUB_RUN_ID",
        );
        env.0.insert("GITHUB_RUN_ID".into(), "+005".into());
        verify(json!(3), json!(2), &env, &missing, None, "missing file");
        let path = Some("actions/runs/3/attempts/2");
        env.0.remove("GITHUB_RUN_ATTEMPT");
        let sha = env.0.remove("GITHUB_SHA").unwrap();
        verify(
            json!(3),
            json!(2),
            &env,
            &check,
            path,
            "missing GITHUB_RUN_ATTEMPT",
        );
        env.0.insert("GITHUB_SHA".into(), sha);
        env.0
            .insert("GITHUB_RUN_ATTEMPT".into(), "18446744073709551616".into());
        verify(
            json!("+003"),
            json!("02"),
            &env,
            &check,
            path,
            "invalid GITHUB_RUN_ATTEMPT",
        );
        env.0.insert("GITHUB_RUN_ATTEMPT".into(), "02".into());
        env.0.remove("BUILD_RECEIPTS");
        verify(
            json!(3),
            json!(2),
            &env,
            &check,
            path,
            "missing BUILD_RECEIPTS",
        );
        env.0.insert("BUILD_RECEIPTS".into(), "{".into());
        verify(
            json!(3),
            json!(2),
            &env,
            &check,
            path,
            "EOF while parsing an object at line 1 column 1",
        );
        env.0
            .insert("BUILD_RECEIPTS".into(), r#"{"macos":false}"#.into());
        verify(
            json!(0),
            json!("+18446744073709551615"),
            &env,
            &check,
            Some("actions/runs/0/attempts/18446744073709551615"),
            "missing macos",
        );
    }

    #[test]
    fn publication_rejects_a_failed_or_incomplete_jobs_read_before_the_artifact() {
        use chrono_host_release::verified_recipe::template_publish::host::{Env, Github, origins};
        use std::collections::BTreeMap;
        let temp = tempfile::tempdir().unwrap();
        let event = temp.path().join("event.json");
        std::fs::write(&event, br#"{"workflow_run":{"id":3,"run_attempt":2}}"#).unwrap();
        let sha = "a".repeat(40);
        let mac = json!({"run":5,"attempt":1,"id":21});
        let env = Env(BTreeMap::from([
            ("GITHUB_EVENT_PATH".into(), event.to_str().unwrap().into()),
            ("GITHUB_RUN_ID".into(), "5".into()),
            ("GITHUB_RUN_ATTEMPT".into(), "2".into()),
            ("GITHUB_SHA".into(), sha.clone()),
            (
                "BUILD_RECEIPTS".into(),
                json!({"macos":mac.to_string()}).to_string(),
            ),
        ]));
        for (exit, body, expected) in [
            (9, "{", "cannot read build attempt jobs"),
            (1, r#"[{"jobs":[]}]"#, "cannot read build attempt jobs"),
            (
                0,
                r#"[{"jobs":[{"id":7}]},{"workflow_runs":[]}]"#,
                "missing jobs",
            ),
            (0, r#"[{"jobs":null}]"#, "missing jobs"),
            (0, r#"[{"jobs":{}}]"#, "missing jobs"),
            (0, r#"[{"jobs":[]},{"jobs":[]}]"#, "missing build digest"),
        ] {
            let mut r = Replay::new();
            for path in ["actions/runs/3/attempts/2", "actions/runs/5/attempts/1"] {
                r.raw(
                    "gh",
                    &[
                        "api",
                        "--method",
                        "GET",
                        &format!("repos/{REPO}/{path}"),
                        "--include",
                    ],
                    0,
                    "HTTP/2 200 OK\r\n\r\n{}",
                );
            }
            r.raw(
                "gh",
                &[
                    "api",
                    "--paginate",
                    "--slurp",
                    &format!("repos/{REPO}/actions/runs/5/attempts/1/jobs?per_page=100"),
                ],
                exit,
                body,
            );
            let result = origins(
                &mut Github {
                    commands: &mut r,
                    repo: REPO,
                },
                &env,
                &json!({"check":{"file":"check.yml"}}),
                &sha,
                "product",
                &BTreeMap::new(),
            );
            assert_eq!(result, Err(expected.into()), "exit {exit}, body {body}");
            r.drained();
        }
    }

    #[test]
    fn recovery_keeps_both_pages_in_order_and_never_dispatches_on_incomplete_history() {
        use chrono_host_release::verified_recipe::template_plan::host::recover;
        let first = json!({"display_title":"CodeQL 45895050659/2","event":"workflow_run",
            "html_url":"first","run_attempt":3,"status":"completed","conclusion":"failure"});
        let last = json!({"display_title":"CodeQL 45895050659/2","event":"workflow_dispatch",
            "html_url":"last","run_attempt":1,"status":"queued","conclusion":null});
        let mut errors = Vec::new();
        let mut r = recovery_history(2, std::slice::from_ref(&first), std::slice::from_ref(&last));
        let raw = recover(&mut r, REPO, 108, Some("landing.yaml"), &mut errors).unwrap();
        assert_eq!(
            raw,
            concat!(
                r#"{"repository": "chrono-harness/chrono-harness-copier", "landing": {"pr": 108, "#,
                r#""base": "16ad34c8a6a733f10878dad8bb3d6591edaccf8c", "#,
                r#""head": "792d8e34eafcbfa0a2d404a5386ae876b51a0f16", "#,
                r#""sha": "9798705dd5eb436307b5c84b56e9b086fdfedc3d", "#,
                r#""codeql_run": 45895050659, "codeql_attempt": 2}, "codeql_attempt": "45895050659/2", "#,
                r#""outcome": "existing", "workflow": "landing.yaml", "runs": ["#,
                r#"{"url": "first", "attempt": 3, "status": "completed", "conclusion": "failure"}, "#,
                r#"{"url": "last", "attempt": 1, "status": "queued", "conclusion": null}]}"#
            )
        );
        let result: Value = serde_json::from_str(&raw).unwrap();
        assert_eq!(result["outcome"], "existing");
        assert_eq!(
            result["runs"],
            json!([
                {"url":"first","attempt":3,"status":"completed","conclusion":"failure"},
                {"url":"last","attempt":1,"status":"queued","conclusion":null}
            ])
        );
        r.drained();
        let mut repeated = recovery_history(3, &[first, last.clone()], &[last]);
        let raw = recover(&mut repeated, REPO, 108, Some("landing.yaml"), &mut errors).unwrap();
        let again: Value = serde_json::from_str(&raw).unwrap();
        assert_eq!(again["outcome"], "existing");
        let runs = &result["runs"];
        assert_eq!(again["runs"], json!([runs[0], runs[1], runs[1]]));
        repeated.drained();
        let mut missing = recovery_history(2, &[json!({"event":"push"})], &[]);
        assert_eq!(
            recover(&mut missing, REPO, 108, Some("landing.yaml"), &mut errors),
            Err("GitHub returned an incomplete run list".into())
        );
        assert!(errors.is_empty());
        missing.drained();
    }

    #[test]
    fn recovery_ignores_unrelated_runs_and_stops_at_the_first_dispatch_error() {
        use chrono_host_release::verified_recipe::template_plan::host::recover;
        use std::cell::Cell;
        use std::io::{self, Write};
        struct Notice<'a> {
            fail: &'static str,
            bytes: Vec<u8>,
            flushed: &'a Cell<bool>,
        }
        impl Write for Notice<'_> {
            fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                assert!(!self.flushed.get());
                if self.fail == "write" {
                    return Err(io::Error::other("write"));
                }
                self.bytes.write(bytes)
            }
            fn flush(&mut self) -> io::Result<()> {
                assert!(!self.flushed.replace(true));
                assert_eq!(
                    self.bytes,
                    format!("Dispatching {REPO}/landing.yaml on dev for CodeQL 45895050659/2\n")
                        .as_bytes()
                );
                if self.fail == "flush" {
                    Err(io::Error::other("flush"))
                } else {
                    Ok(())
                }
            }
        }
        struct Dispatch<'a> {
            api: Replay,
            flushed: &'a Cell<bool>,
            launch_error: bool,
        }
        impl Commands for Dispatch<'_> {
            fn body(&mut self, value: &Value) -> Result<String, String> {
                self.api.body(value)
            }
            fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
                let reply = self.api.execute(program, args)?;
                if args[0] == "workflow" {
                    assert!(self.flushed.get());
                    if self.launch_error {
                        return Err("launch".into());
                    }
                }
                Ok(reply)
            }
        }
        let push = json!({"display_title":"CodeQL 45895050659/2","event":"push"});
        let other = json!({"display_title":"CodeQL 45895050659/1","event":"workflow_dispatch"});
        let last = [
            other,
            json!({"display_title":"CodeQL 45895050659/20","event":"workflow_run"}),
            json!({"display_title":"CodeQL 45895050659/2 ","event":"workflow_dispatch"}),
            json!({"display_title":null,"event":"workflow_run"}),
            json!({"display_title":"CodeQL 45895050659/2","event":false}),
        ];
        for fail in ["write", "flush", "launch", "command"] {
            let flushed = Cell::new(false);
            let mut r = Dispatch {
                api: recovery_history(1 + last.len(), std::slice::from_ref(&push), &last),
                flushed: &flushed,
                launch_error: fail == "launch",
            };
            let mut notice = Notice {
                fail,
                bytes: vec![],
                flushed: &flushed,
            };
            if matches!(fail, "command" | "launch") {
                r.api.raw(
                    "gh",
                    &[
                        "workflow",
                        "run",
                        "landing.yaml",
                        "--repo",
                        REPO,
                        "--ref",
                        "dev",
                        "-f",
                        "codeql_attempt=45895050659/2",
                    ],
                    37,
                    "ignored",
                );
            }
            let error = recover(&mut r, REPO, 108, Some("landing.yaml"), &mut notice).unwrap_err();
            if fail == "command" {
                assert!(
                    error.ends_with("returned non-zero exit status 37."),
                    "{error}"
                );
            } else {
                assert_eq!(error, fail);
            }
            assert_eq!(flushed.get(), fail != "write");
            if fail != "write" {
                assert_eq!(
                    notice.bytes,
                    format!("Dispatching {REPO}/landing.yaml on dev for CodeQL 45895050659/2\n")
                        .as_bytes()
                );
            }
            r.api.drained();
        }
    }

    #[test]
    fn export_open_failure_stops_before_show_and_detach() {
        use chrono_host_release::verified_recipe::template_plan::host::{
            WorkflowGit, workflow_git,
        };
        let (sha, base, tip) = ("a".repeat(40), "b".repeat(40), "c".repeat(40));
        let mut r = Replay::new();
        r.raw("git", &["rev-parse", "HEAD"], 0, &tip);
        r.raw("git", &["merge-base", "--is-ancestor", &sha, &tip], 0, "");
        r.raw("git", &["rev-parse", &format!("{sha}^1")], 0, &base);
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("missing/bindings");
        let expected = std::fs::File::create(&path).unwrap_err().to_string();
        let op = WorkflowGit::Prepare(Some(("commit:bindings.json", &path)));
        assert_eq!(workflow_git(&mut r, &sha, &base, op), Err(expected));
        r.drained();
        assert!(!path.exists());
    }

    #[test]
    fn prepare_without_export_detaches_only_after_the_protected_parent() {
        use chrono_host_release::verified_recipe::template_plan::host::{
            WorkflowGit, workflow_git,
        };
        let (sha, base, tip) = ("a".repeat(40), "b".repeat(40), "c".repeat(40));
        for (candidate, parent) in [("dev", base.as_str()), (sha.as_str(), "dev")] {
            let mut r = Replay::new();
            assert_eq!(
                workflow_git(&mut r, candidate, parent, WorkflowGit::Prepare(None)).unwrap(),
                1
            );
            r.drained();
        }
        for (stdout, exit, expected) in [
            (format!("{base}\n\n"), 0, 0),
            (base.clone(), 36, 0),
            (tip.clone(), 0, 1),
            (String::new(), 36, 1),
        ] {
            let mut r = Replay::new();
            r.raw("git", &["rev-parse", "HEAD"], 0, &format!("{tip}\n\n"));
            r.raw("git", &["merge-base", "--is-ancestor", &sha, &tip], 0, "");
            r.raw("git", &["rev-parse", &format!("{sha}^1")], exit, &stdout);
            if expected == 0 {
                r.raw("git", &["checkout", "--detach", &sha], 0, "");
            }
            assert_eq!(
                workflow_git(&mut r, &sha, &base, WorkflowGit::Prepare(None)).unwrap(),
                expected
            );
            r.drained();
        }
    }

    #[test]
    fn head_only_compares_captured_bytes_without_a_base_or_followup() {
        use chrono_host_release::verified_recipe::template_plan::host::{
            WorkflowGit, workflow_git,
        };
        let sha = "a".repeat(40);
        for (stdout, exit, expected) in [
            (format!("{sha}\n\n"), 0, 0),
            (sha.clone(), 41, 0),
            (format!("{sha} \n"), 0, 1),
            ("b".repeat(40), 0, 1),
            (String::new(), 41, 1),
        ] {
            let mut r = Replay::new();
            r.raw("git", &["rev-parse", "HEAD"], exit, &stdout);
            assert_eq!(
                workflow_git(&mut r, &sha, "", WorkflowGit::Head).unwrap(),
                expected
            );
            r.drained();
        }
    }

    #[test]
    fn pin_stops_before_the_next_read_or_append_on_the_first_failure() {
        use chrono_host_release::verified_recipe::template_plan::host::{
            WorkflowGit, workflow_git,
        };
        let (sha, base) = ("a".repeat(40), "b".repeat(40));
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("out");
        std::fs::write(&file, b"prior\n").unwrap();
        for (stop, expected) in [(0, 1), (1, 1), (2, 42), (3, 43)] {
            let mut r = Replay::new();
            r.raw(
                "git",
                &["rev-parse", "HEAD"],
                0,
                if stop == 0 { &base } else { &sha },
            );
            if stop >= 1 {
                r.raw(
                    "git",
                    &["rev-parse", "HEAD^1"],
                    40,
                    if stop == 1 { &sha } else { &base },
                );
            }
            if stop >= 2 {
                r.raw(
                    "git",
                    &["show", "HEAD^1:ci.yml"],
                    if stop == 2 { 42 } else { 0 },
                    "",
                );
            }
            if stop == 3 {
                r.raw(
                    "git",
                    &["show", "HEAD:ci.yml"],
                    43,
                    &format!("uses: owner/action@{sha}\n"),
                );
            }
            let op = WorkflowGit::Pin("ci.yml", "owner/action", &file);
            assert_eq!(workflow_git(&mut r, &sha, &base, op).unwrap(), expected);
            r.drained();
            assert_eq!(std::fs::read(&file).unwrap(), b"prior\n");
        }
    }

    #[test]
    fn workflow_git_checks_ancestry_before_export_and_rechecks_after_setup() {
        use chrono_host_release::verified_recipe::template_plan::host::{
            WorkflowGit, workflow_git,
        };
        let (sha, base, tip) = ("a".repeat(40), "b".repeat(40), "c".repeat(40));
        for (stop, expected) in [(0, 0), (1, 37), (2, 37), (3, 1), (4, 37), (5, 37)] {
            let dir = tempfile::tempdir().unwrap();
            let file = dir.path().join("bindings");
            let mut r = Replay::new();
            let calls = [
                (vec!["rev-parse".into(), "HEAD".into()], tip.as_str()),
                (
                    vec![
                        "merge-base".into(),
                        "--is-ancestor".into(),
                        sha.clone(),
                        tip.clone(),
                    ],
                    "",
                ),
                (
                    vec!["rev-parse".to_string(), format!("{sha}^1")],
                    if stop == 3 { &tip } else { base.as_str() },
                ),
                (
                    vec!["show".to_string(), "commit:bindings.json".to_string()],
                    "partial\n",
                ),
                (
                    vec!["checkout".to_string(), "--detach".to_string(), sha.clone()],
                    "",
                ),
            ];
            for (i, (argv, out)) in calls.into_iter().enumerate() {
                r.raw(
                    "git",
                    &argv.iter().map(String::as_str).collect::<Vec<_>>(),
                    if stop == i + 1 && stop != 3 { 37 } else { 0 },
                    out,
                );
                if stop == i + 1 {
                    break;
                }
            }
            let status = workflow_git(
                &mut r,
                &sha,
                &base,
                WorkflowGit::Prepare(Some(("commit:bindings.json", &file))),
            )
            .unwrap();
            assert_eq!(status, expected);
            assert_eq!(file.exists(), stop == 0 || stop >= 4);
            if file.exists() {
                assert_eq!(std::fs::read(file).unwrap(), b"partial\n");
            }
            r.drained();
        }
        let mut r = Replay::new();
        assert_eq!(
            workflow_git(&mut r, "dev", &base, WorkflowGit::Prepare(None)).unwrap(),
            1
        );
        for stop in 0..5 {
            r.raw(
                "git",
                &["rev-parse", "HEAD"],
                0,
                if stop == 1 { &tip } else { &sha },
            );
            if stop != 1 {
                r.raw(
                    "git",
                    &["rev-parse", "HEAD^1"],
                    0,
                    if stop == 2 { &tip } else { &base },
                );
            }
            if stop == 0 || stop >= 3 {
                r.raw(
                    "git",
                    &["update-ref", "refs/heads/dev", &base],
                    if stop == 3 { 38 } else { 0 },
                    "",
                );
                if stop != 3 {
                    r.raw(
                        "git",
                        &["remote", "set-url", "origin", "/with space"],
                        if stop == 4 { 38 } else { 0 },
                        "",
                    );
                }
            }
            assert_eq!(
                workflow_git(&mut r, &sha, &base, WorkflowGit::Bind("/with space")).unwrap(),
                [0, 1, 1, 38, 38][stop]
            );
            r.drained();
        }
    }

    #[test]
    fn workflow_git_publishes_only_changed_unique_action_pins() {
        use chrono_host_release::verified_recipe::template_plan::host::{
            WorkflowGit, workflow_git,
        };
        let (sha, base, pin) = ("a".repeat(40), "b".repeat(40), "c".repeat(40));
        let old = format!("  uses: owner/action@{base}\n");
        let new = format!("\tuses: owner/action@{pin} \r\n");
        let multiple = format!("{new}{new}");
        let ignored = format!(
            "- uses: owner/action@{pin}\n  uses: owner/action@{pin} # note\n  uses: owner/action@{}\n",
            pin.to_uppercase()
        );
        for (prev, next, exit, publish) in [
            (&old, &new, 0, true),
            (&new, &new, 0, false),
            (&old, &ignored, 0, false),
            (&new, &multiple, 1, false),
            (&multiple, &multiple, 0, false),
            (&multiple, &old, 0, true),
        ] {
            let mut r = Replay::new();
            r.raw("git", &["rev-parse", "HEAD"], 0, &sha);
            r.raw("git", &["rev-parse", "HEAD^1"], 0, &base);
            r.raw("git", &["show", "HEAD^1:file.yml"], 0, prev);
            r.raw("git", &["show", "HEAD:file.yml"], 0, next);
            let d = tempfile::tempdir().unwrap();
            let file = d.path().join("out");
            std::fs::write(&file, b"pre\n").unwrap();
            let status = workflow_git(
                &mut r,
                &sha,
                &base,
                WorkflowGit::Pin("file.yml", "owner/action", &file),
            )
            .unwrap();
            assert_eq!(status, exit);
            let expected = if publish {
                format!(
                    "pre\nsha={sha}\naction={}\n",
                    if next == &old { &base } else { &pin }
                )
            } else {
                "pre\n".into()
            };
            assert_eq!(std::fs::read_to_string(&file).unwrap(), expected);
            r.drained();
        }
    }

    #[test]
    fn only_the_selected_parent_and_protected_ancestor_can_be_checked_out() {
        use chrono_host_release::verified_recipe::template_plan::host::checkout;
        let (sha, base, tip) = ("a".repeat(40), "b".repeat(40), "c".repeat(40));
        for case in [
            "bad sha",
            "ancestor",
            "parent",
            "checkout",
            "different head",
            "ok",
        ] {
            let mut r = Replay::new();
            if case != "bad sha" {
                r.raw("git", &["rev-parse", "HEAD"], 0, &tip);
                r.raw(
                    "git",
                    &["merge-base", "--is-ancestor", &sha, &tip],
                    i32::from(case == "ancestor"),
                    "",
                );
                if case != "ancestor" {
                    r.raw(
                        "git",
                        &["rev-parse", &format!("{sha}^1")],
                        0,
                        if case == "parent" { &tip } else { &base },
                    );
                    if case != "parent" {
                        r.raw(
                            "git",
                            &["checkout", "--detach", &sha],
                            i32::from(case == "checkout"),
                            "",
                        );
                        if case != "checkout" {
                            r.raw(
                                "git",
                                &["rev-parse", "HEAD"],
                                0,
                                if case == "different head" {
                                    &base
                                } else {
                                    &sha
                                },
                            );
                        }
                    }
                }
            }
            let observed = checkout(&mut r, if case == "bad sha" { "dev" } else { &sha }, &base);
            assert_eq!(observed.is_ok(), case == "ok");
            r.drained();
        }
    }

    fn fixture() -> Value {
        serde_json::from_str(include_str!("fixtures/landed-dependency.json")).unwrap()
    }

    #[test]
    fn planning_checks_each_extra_asset_against_the_tag_commit_before_origin_lookup() {
        use chrono_host_release::verified_recipe::template_plan::host::Github;
        let workflow = "a".repeat(40);
        let selected = "b".repeat(40);
        let tag = "v1.2.3-alpha.15";
        let event = json!({"repository":{"full_name":REPO},"ref":"refs/heads/dev","inputs":{"preview":tag}});
        let config = json!({"kind":"binary","binary":"tool","version":"1.2.3","check":{"file":"check.yml"},
            "release_files":["docs/Z.txt",".legal/A"]});
        let contents = json!({"content":super::encode_content(config.to_string().as_bytes())});
        // SHA-256 for the raw bytes "abc" and the empty file, respectively.
        let z = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
        let a = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
        let asset = |name: &str, digest: &str| json!({"name":name,"state":"uploaded","digest":format!("sha256:{digest}")});
        for swapped in [false, true] {
            let mut api = Replay::new();
            let config_path =
                |sha: &str| format!("contents/.chrono-harness/release.json?ref={sha}");
            api.read(true, config_path(&workflow), &contents);
            api.read(
                true,
                format!("git/ref/tags/{tag}"),
                &json!({"object":{"type":"commit","sha":selected}}),
            );
            api.read(true, config_path(&selected), &contents);
            api.read(true,format!("releases/tags/{tag}"),&json!({"tag_name":tag,"published_at":"now",
                "prerelease":true,"draft":false,"assets":[asset("A",if swapped {z} else {a}),
                    asset("tool-linux-x86_64",z),asset("SHA256SUMS",a),asset("tool-macos-aarch64",a),
                    asset("Z.txt",if swapped {a} else {z})]}));
            for (path, bytes) in [("docs/Z.txt", "abc"), (".legal/A", "")] {
                api.raw(
                    "gh",
                    &[
                        "api",
                        "-H",
                        "Accept: application/vnd.github.raw+json",
                        &format!("repos/{REPO}/contents/{path}?ref={selected}"),
                    ],
                    0,
                    bytes,
                );
            }
            if !swapped {
                let run = json!({"id":135,"run_attempt":1,"run_number":15,"repository":{"full_name":REPO},
                    "head_repository":{"full_name":REPO},"path":".github/workflows/check.yml",
                    "event":"push","status":"completed","conclusion":"success","head_sha":selected,"head_branch":"dev"});
                api.raw("gh",&["api","--paginate","--slurp",
                    &format!("repos/{REPO}/actions/workflows/check.yml/runs?event=push&branch=dev&head_sha={selected}&per_page=100")],
                    0,&json!([{"workflow_runs":[run]}]).to_string());
                api.read(
                    true,
                    format!("compare/{selected}...dev"),
                    &json!({"status":"ahead"}),
                );
                api.read(
                    true,
                    format!("compare/main...{selected}"),
                    &json!({"status":"ahead"}),
                );
            }
            let plan =
                Github { commands: &mut api }.plan(REPO, &event, "workflow_dispatch", &workflow);
            if swapped {
                assert_eq!(
                    plan.unwrap_err(),
                    "release assets differ in names, upload state or checksums"
                );
            } else {
                assert_eq!(
                    plan.unwrap().fields(),
                    [
                        ("mode", "stable".into()),
                        ("sha", selected.clone()),
                        ("tag", "v1.2.3".into()),
                        ("preview", tag.into())
                    ]
                );
            }
            api.drained();
        }
    }

    #[test]
    fn preview_checks_publication_before_platforms_and_fixed_files() {
        use chrono_host_release::verified_recipe::template_plan::host::Github;
        let workflow = "a".repeat(40);
        let selected = "b".repeat(40);
        let tag = "v1.2.3-alpha.15";
        let event = json!({"repository":{"full_name":REPO},"ref":"refs/heads/dev","inputs":{"preview":tag}});
        let config = json!({"kind":"binary","binary":"tool","version":"1.2.3","check":{"file":"check.yml"},
            "release_files":["docs/NOTICE"]});
        let contents = json!({"content":super::encode_content(config.to_string().as_bytes())});
        let mac = json!({"name":"tool-macos-aarch64","digest":"sha256:ignored"});
        let broken = json!({"name":"tool-macos-aarch64"});
        for (date, rows, error) in [
            (json!(""), Value::Null, "preview has not been published"),
            (Value::Null, json!([]), "preview has not been published"),
            (json!("now"), Value::Null, "missing preview assets"),
            (
                json!("now"),
                json!([]),
                "missing preview asset tool-macos-aarch64",
            ),
            (json!("now"), json!([broken, mac]), "missing digest"),
            (
                json!("now"),
                json!([mac, broken]),
                "missing preview asset tool-linux-x86_64",
            ),
        ] {
            let mut api = Replay::new();
            let path = |sha: &str| format!("contents/.chrono-harness/release.json?ref={sha}");
            api.read(true, path(&workflow), &contents);
            api.read(
                true,
                format!("git/ref/tags/{tag}"),
                &json!({"object":{"type":"commit","sha":selected}}),
            );
            api.read(true, path(&selected), &contents);
            api.read(
                true,
                format!("releases/tags/{tag}"),
                &json!({"published_at":date,"assets":rows}),
            );
            assert_eq!(
                Github { commands: &mut api }
                    .plan(REPO, &event, "workflow_dispatch", &workflow)
                    .unwrap_err(),
                error
            );
            api.drained();
        }
    }

    #[test]
    fn planning_binds_wrapper_jobs_and_selects_the_source_run_number() {
        landing_plans(
            &[
                "PR",
                "CodeQL",
                "closed",
                "open",
                "unlinked",
                "manual",
                "stale",
                "bad page",
                "exit",
                "envelope",
                "wrapper behind",
                "wrapper exit",
                "merge behind",
                "merge exit",
                "wrong run",
                "wrong attempt",
                "missing upstream id",
                "upstream exit",
            ],
            None,
        );
    }

    #[derive(Clone, Copy)]
    enum PreviewRead {
        Exact,
        WrongRun,
        WrongAttempt,
        Exit,
        TrailingSpace,
    }

    #[test]
    fn attempts_preserves_the_checked_attempt_override_and_its_arguments() {
        use chrono_host_release::verified_recipe::template_plan::host::LandingApi;
        struct Override;
        impl LandingApi for Override {
            fn get(&mut self, _: &str, _: &str) -> Result<Value, String> {
                panic!("the override must own the read")
            }

            fn checked_attempt(
                &mut self,
                repo: &str,
                run: u64,
                attempt: u64,
                mismatch: &str,
            ) -> Result<Value, String> {
                assert_eq!((repo, run, attempt), (REPO, 912, 3));
                assert_eq!(mismatch, "different run or attempt");
                Ok(json!({"id":912,"run_attempt":3,"extra":"original"}))
            }
        }
        assert_eq!(
            Override.attempts(REPO, 912, 3).unwrap(),
            json!({"id":912,"run_attempt":3,"extra":"original"})
        );
    }

    #[test]
    fn preview_checks_the_wrapper_attempt_before_reading_the_landing() {
        use PreviewRead::*;
        for probe in [WrongRun, WrongAttempt, Exit] {
            landing_plans(&["PR"], Some(probe));
        }
    }

    #[test]
    fn promotion_rebuilds_the_exact_landing_notes_for_both_sources() {
        for probe in [PreviewRead::Exact, PreviewRead::TrailingSpace] {
            landing_plans(&["PR", "CodeQL"], Some(probe));
        }
    }

    fn landing_plans(cases: &[&str], promotion: Option<PreviewRead>) {
        use PreviewRead::*;
        use chrono_host_release::verified_recipe::template_plan::host::Github;
        let data = fixture();
        let merge = data["commit"]["sha"].as_str().unwrap();
        let parent = &data["commit"]["parents"][0]["sha"];
        let head = data["pull"]["head"]["sha"].as_str().unwrap();
        let wrapper = "c".repeat(40);
        let config = json!({"kind":"copier","version":"0.1.0",
            "check":{"file":"copier.yml","dependency_landings":true,"pr_check_landings":true}});
        let contents = json!({"content":super::encode_content(config.to_string().as_bytes())});
        let file = |sha: &str| format!("contents/.chrono-harness/release.json?ref={sha}");
        let job = |name: &str, step: &str| {
            json!({
                "name":name,"head_sha":wrapper,"status":"completed","conclusion":"success",
                "run_id":912,"run_attempt":3,"steps":[{"name":step,"conclusion":"success"}]
            })
        };
        let rows = json!([
            {"jobs":[job("Select landed dependency","Select the landed commit")]},
            {"jobs":[job(&format!("Check landed {merge}"),"Check the landed commit")]}
        ]);
        for &case in cases {
            let pr = !matches!(case, "CodeQL" | "unlinked" | "manual");
            let event = if case == "manual" {
                "workflow_dispatch"
            } else {
                "workflow_run"
            };
            let (title, path) = if pr {
                ("PR check 771/2", ".github/workflows/dependency-landing.yml")
            } else {
                ("CodeQL 45895050659/1", ".github/workflows/copier.yml")
            };
            let message = json!({"repository":{"full_name":REPO},"workflow_run":{
                "repository":{"full_name":REPO},"head_repository":{"full_name":REPO},
                "display_title":title,"path":path,"event":event,"head_sha":wrapper,"head_branch":"dev",
                "status":"completed","conclusion":"success","id":912,"run_number":15,"run_attempt":3}});
            // The dispatch input is independent of the plan and of both renderers.
            let (tag, receipt_text) = if pr {
                (
                    "v0.1.0-alpha.37",
                    r#"{"attempt": 3, "base": "16ad34c8a6a733f10878dad8bb3d6591edaccf8c", "event": "workflow_run", "head": "792d8e34eafcbfa0a2d404a5386ae876b51a0f16", "id": 912, "pr": 108, "pr_check_attempt": 2, "pr_check_run": 771, "sha": "9798705dd5eb436307b5c84b56e9b086fdfedc3d"}"#,
                )
            } else {
                (
                    "v0.1.0-alpha.15",
                    r#"{"attempt": 3, "base": "16ad34c8a6a733f10878dad8bb3d6591edaccf8c", "codeql_attempt": 1, "codeql_run": 45895050659, "event": "workflow_run", "head": "792d8e34eafcbfa0a2d404a5386ae876b51a0f16", "id": 912, "pr": 108, "sha": "9798705dd5eb436307b5c84b56e9b086fdfedc3d"}"#,
                )
            };
            let plan = |api: &mut Replay| {
                let mut github = Github { commands: api };
                let result = if promotion.is_some() {
                    let dispatch = json!({"repository":{"full_name":REPO},
                        "ref":"refs/heads/dev","inputs":{"preview":tag}});
                    github.plan(REPO, &dispatch, "workflow_dispatch", &wrapper)
                } else {
                    github.plan(REPO, &message, "workflow_run", &wrapper)
                };
                api.drained();
                result
            };
            let reject = |api: &mut Replay, sha: &str, failed_read: bool| {
                let path = format!("repos/{REPO}/compare/{sha}...dev");
                let (exit, body, error) = if failed_read {
                    (7, "{", format!("gh api {path} exited 7"))
                } else {
                    (
                        0,
                        r#"{"status":"behind"}"#,
                        "branch does not contain the selected commit".to_owned(),
                    )
                };
                api.raw("gh", &["api", &path], exit, body);
                assert_eq!(plan(api).unwrap_err(), error);
            };
            let mut replay = Replay::new();
            replay.read(true, file(&wrapper), &contents);
            if let Some(probe) = promotion {
                replay.read(
                    true,
                    format!("git/ref/tags/{tag}"),
                    &json!({"object":{"type":"commit","sha":merge}}),
                );
                replay.read(true, file(merge), &contents);
                let mut body = format!("Preview of {merge}\n\nDependency landing\n{receipt_text}");
                if matches!(probe, TrailingSpace) {
                    body.push(' ');
                }
                replay.read(
                    true,
                    format!("releases/tags/{tag}"),
                    &json!({"tag_name":tag,"prerelease":true,"draft":false,
                        "published_at":"2026-12-01T00:00:00Z","assets":[],"body":body}),
                );
                let path = "actions/runs/912/attempts/3";
                if matches!(probe, Exit) {
                    let url = format!("repos/{REPO}/{path}");
                    replay.raw("gh", &["api", &url], 7, "{");
                    assert_eq!(
                        plan(&mut replay).unwrap_err(),
                        format!("gh api {url} exited 7")
                    );
                    continue;
                }
                let mut run = message["workflow_run"].clone();
                match probe {
                    WrongRun => run["id"] = json!(913),
                    WrongAttempt => run["run_attempt"] = json!(4),
                    _ => {}
                }
                replay.read(true, path.into(), &run);
                if matches!(probe, WrongRun | WrongAttempt) {
                    assert_eq!(plan(&mut replay).unwrap_err(), "different run or attempt");
                    continue;
                }
            }
            if matches!(case, "wrapper behind" | "wrapper exit") {
                reject(&mut replay, &wrapper, case == "wrapper exit");
                continue;
            }
            replay.read(
                true,
                format!("compare/{wrapper}...dev"),
                &json!({"status":"ahead"}),
            );
            if pr {
                replay.read(true, file(&wrapper), &contents);
                let branch = "dependabot/github_actions/dev/update";
                let mut pull = data["pull"].clone();
                pull["head"]["ref"] = json!(branch);
                if matches!(case, "closed" | "open") {
                    pull["merged"] = json!(false);
                    pull["state"] = json!(case);
                    pull["auto_merge"]["merge_method"] = json!("merge");
                }
                let mut check = json!({"repository":{"full_name":REPO},"head_repository":{"full_name":REPO},
                    "event":"pull_request","id":771,"run_attempt":2,"run_number":37,
                    "head_sha":head,"head_branch":branch,"actor":{"login":"dependabot[bot]"},
                    "path":".github/workflows/copier.yml","status":"completed","conclusion":"success"});
                if case == "upstream exit" {
                    let url = format!("repos/{REPO}/actions/runs/771/attempts/2");
                    replay.raw("gh", &["api", &url], 7, "{");
                    assert_eq!(
                        plan(&mut replay).unwrap_err(),
                        format!("gh api {url} exited 7")
                    );
                    continue;
                }
                if case == "wrong run" {
                    check["id"] = json!(772);
                } else if case == "wrong attempt" {
                    check["run_attempt"] = json!(3);
                } else if case == "missing upstream id" {
                    check.as_object_mut().unwrap().remove("id");
                }
                replay.read(true, "actions/runs/771/attempts/2".into(), &check);
                if matches!(case, "wrong run" | "wrong attempt" | "missing upstream id") {
                    assert_eq!(plan(&mut replay).unwrap_err(), "different run or attempt");
                    continue;
                }
                replay.read(
                    true,
                    format!("commits/{head}/pulls?per_page=100&page=1"),
                    &json!([pull]),
                );
                replay.read(true, "pulls/108".into(), &pull);
            } else {
                replay.read(
                    true,
                    "actions/runs/45895050659/attempts/1".into(),
                    &data["run"],
                );
                let associated = if case == "CodeQL" {
                    data["associated"].clone()
                } else {
                    json!([])
                };
                replay.read(
                    true,
                    format!("commits/{merge}/pulls?per_page=100&page=1"),
                    &associated,
                );
                if case == "CodeQL" {
                    replay.read(true, "pulls/108".into(), &data["pull"]);
                }
            }
            if matches!(
                case,
                "PR" | "CodeQL"
                    | "stale"
                    | "bad page"
                    | "exit"
                    | "envelope"
                    | "merge behind"
                    | "merge exit"
            ) {
                replay.read(true, format!("git/commits/{merge}"), &data["commit"]);
                let endpoint =
                    format!("repos/{REPO}/actions/runs/912/attempts/3/jobs?per_page=100");
                let (exit, body, failure) = match case {
                    "exit" => (
                        7,
                        "{".into(),
                        Some(format!("gh api --paginate --slurp {endpoint} exited 7")),
                    ),
                    "envelope" => (0, "{}".into(), Some("invalid paginated response".into())),
                    "bad page" => (
                        0,
                        json!([rows[0],{"workflow_runs":[]},rows[1]]).to_string(),
                        Some("invalid response page".into()),
                    ),
                    _ => (0, rows.to_string(), None),
                };
                replay.raw(
                    "gh",
                    &["api", "--paginate", "--slurp", &endpoint],
                    exit,
                    &body,
                );
                if let Some(expected) = failure {
                    assert_eq!(plan(&mut replay).unwrap_err(), expected);
                    continue;
                }
                if pr {
                    let mut commit = data["commit"].clone();
                    if case == "stale" {
                        commit["parents"][1]["sha"] = json!(wrapper);
                    }
                    replay.read(true, format!("commits/{merge}"), &commit);
                }
                if let Some(probe) = promotion {
                    if matches!(probe, TrailingSpace) {
                        assert_eq!(
                            plan(&mut replay).unwrap_err(),
                            "preview notes disagree with dependency landing"
                        );
                        continue;
                    }
                    for comparison in [format!("{merge}...dev"), format!("main...{merge}")] {
                        replay.read(
                            true,
                            format!("compare/{comparison}"),
                            &json!({"status":"ahead"}),
                        );
                    }
                    assert_eq!(
                        plan(&mut replay).unwrap().fields(),
                        [
                            ("mode", "stable".into()),
                            ("sha", merge.into()),
                            ("tag", "v0.1.0".into()),
                            ("preview", tag.into())
                        ]
                    );
                    continue;
                }
                replay.read(true, file(merge), &contents);
                if matches!(case, "merge behind" | "merge exit") {
                    reject(&mut replay, merge, case == "merge exit");
                    continue;
                }
                if case != "stale" {
                    replay.read(
                        true,
                        format!("compare/{merge}...dev"),
                        &json!({"status":"ahead"}),
                    );
                    replay.read(true, "git/matching-refs/tags/v0.1.0".into(), &json!([]));
                }
            }
            let result = plan(&mut replay);
            match case {
                "manual" => assert_eq!(
                    result.unwrap_err(),
                    "recovery requires an eligible dependency merge"
                ),
                "open" => assert_eq!(result.unwrap_err(), "the checked PR has not merged"),
                "closed" | "unlinked" => {
                    assert_eq!(result.unwrap().fields(), [("mode", "complete".into())])
                }
                "stale" => assert_eq!(
                    result.unwrap_err(),
                    "PR check does not bind the selected dependency merge"
                ),
                _ => {
                    let plan = result.unwrap();
                    assert_eq!(
                        &plan.fields()[..3],
                        [
                            ("mode", "preview".into()),
                            ("sha", merge.into()),
                            ("tag", tag.into())
                        ]
                    );
                    let mut receipt = json!({"id":912,"attempt":3,"event":event,"pr":108,"sha":merge,"base":parent,"head":head});
                    if pr {
                        receipt["pr_check_run"] = json!(771);
                        receipt["pr_check_attempt"] = json!(2);
                    } else {
                        receipt["codeql_run"] = json!(45895050659_u64);
                        receipt["codeql_attempt"] = json!(1);
                    }
                    assert_eq!(plan.fields().len(), 4);
                    assert_eq!(plan.fields()[3].0, "landing");
                    assert_eq!(plan.fields()[3].1, receipt_text);
                    assert_eq!(
                        serde_json::from_str::<Value>(&plan.fields()[3].1).unwrap(),
                        receipt
                    );
                }
            }
        }
    }

    #[test]
    fn anonymous_rate_limit_reports_the_http_failure() {
        use chrono_host_release::verified_recipe::template_plan::host::LandingApi;
        let mut replay = Replay::new();
        replay.read(false, "pulls/108".into(), &json!({}));
        replay.calls.front_mut().unwrap().2.stdout =
            b"{\"message\":\"API rate limit exceeded\"}\n403".to_vec();
        let error = EventSource {
            commands: &mut replay,
            authenticated: false,
        }
        .get(REPO, "pulls/108")
        .unwrap_err();
        assert_eq!(error, "HTTP Error 403: API rate limit exceeded");
        replay.drained();
    }

    #[test]
    fn unsupported_event_or_missing_manual_input_stops_before_any_request() {
        for (name, workflow, error) in [
            (
                "workflow_dispatch",
                Some(CHECK),
                "expected a workflow_run for --pr-check WORKFLOW_PATH",
            ),
            (
                "push",
                Some(CHECK),
                "expected a workflow_run for --pr-check WORKFLOW_PATH",
            ),
            ("push", None, "unsupported landing event"),
            ("workflow_dispatch", None, "missing codeql_attempt"),
        ] {
            let mut replay = Replay::new();
            let result = select_event(
                &mut EventSource {
                    commands: &mut replay,
                    authenticated: true,
                },
                REPO,
                name,
                &json!({}),
                workflow,
            );
            assert_eq!(result.unwrap_err(), error);
            replay.drained();
        }
    }

    #[test]
    fn manual_attempt_read_preserves_the_first_failure_without_using_the_event_run() {
        let mut replay = Replay::new();
        replay.read(false, "actions/runs/7/attempts/3".into(), &json!({}));
        replay.calls.front_mut().unwrap().2.stdout =
            b"{\"message\":\"not available\"}\n404".to_vec();
        let result = select_event(
            &mut EventSource {
                commands: &mut replay,
                authenticated: false,
            },
            REPO,
            "workflow_dispatch",
            &json!({"inputs":{"codeql_attempt":"7/3"}, "workflow_run":fixture()["run"]}),
            None,
        );
        assert_eq!(result.unwrap_err(), "HTTP Error 404: not available");
        replay.drained();
    }

    #[test]
    fn manual_dependency_recovery_preserves_the_original_attempt_diagnostics() {
        let mut replay = Replay::new();
        for (locator, message) in [
            ("0/1", "expected a CodeQL run ID and attempt"),
            ("01/1", "expected a CodeQL run ID and attempt"),
            ("2/1", "unexpected CodeQL run or attempt"),
        ] {
            if locator == "2/1" {
                replay.read(
                    true,
                    "actions/runs/2/attempts/1".into(),
                    &json!({"id": 2, "run_attempt": 3}),
                );
            }
            let result = select_event(
                &mut EventSource {
                    commands: &mut replay,
                    authenticated: true,
                },
                REPO,
                "workflow_dispatch",
                &json!({"inputs": {"codeql_attempt": locator}}),
                None,
            );
            assert_eq!(result.unwrap_err(), message);
            replay.drained();
        }
    }

    #[test]
    fn recovery_rejects_a_different_run_even_when_the_attempt_matches() {
        let mut replay = Replay::new();
        let mut run = fixture()["run"].clone();
        run["id"] = json!(3);
        replay.read(true, "actions/runs/2/attempts/1".into(), &run);
        let result = select_event(
            &mut EventSource {
                commands: &mut replay,
                authenticated: true,
            },
            REPO,
            "workflow_dispatch",
            &json!({"inputs":{"codeql_attempt":"2/1"}}),
            None,
        );
        assert_eq!(result.unwrap_err(), "unexpected CodeQL run or attempt");
        replay.drained();
    }

    #[test]
    fn codeql_source_rejects_wrong_identity_before_reading_associated_pulls() {
        for (path, value) in [
            ("/repository/full_name", "other/repo"),
            ("/head_repository/full_name", "other/repo"),
            ("/path", "another/workflow"),
            ("/event", "push"),
            ("/head_branch", "main"),
            ("/status", "queued"),
            ("/conclusion", "failure"),
            ("/head_sha", "bad"),
        ] {
            let mut run = fixture()["run"].clone();
            *run.pointer_mut(path).unwrap() = json!(value);
            let mut replay = Replay::new();
            let result = select_event(
                &mut EventSource {
                    commands: &mut replay,
                    authenticated: true,
                },
                REPO,
                "workflow_run",
                &json!({"workflow_run":run}),
                None,
            );
            assert_eq!(
                result.unwrap_err(),
                "expected a successful CodeQL run on this repository's dev branch",
                "{path}"
            );
            replay.drained();
        }
    }

    #[test]
    fn dependency_association_requires_one_match_across_all_pages_before_reading_details() {
        let data = fixture();
        let run = &data["run"];
        let sha = run["head_sha"].as_str().unwrap();
        let row = &data["associated"][0];
        let mut other = row.clone();
        other["base"]["ref"] = json!("main");
        other["number"] = json!(109);
        for case in ["absent", "manual", "later", "duplicate", "missing-number"] {
            let mut replay = Replay::new();
            let (name, event) = if case == "manual" {
                replay.read(true, format!("actions/runs/{}/attempts/1", run["id"]), run);
                (
                    "workflow_dispatch",
                    json!({"inputs":{"codeql_attempt":format!("{}/1", run["id"])}}),
                )
            } else {
                ("workflow_run", json!({"workflow_run":run}))
            };
            let mut page = vec![other.clone(); 100];
            if matches!(case, "duplicate" | "missing-number") {
                page[99] = row.clone();
                if case == "missing-number" {
                    page[99]["number"] = Value::Null;
                }
            }
            replay.read(
                true,
                format!("commits/{sha}/pulls?per_page=100&page=1"),
                &json!(page),
            );
            let last = if matches!(case, "absent" | "manual") {
                json!([])
            } else {
                json!([row])
            };
            replay.read(
                true,
                format!("commits/{sha}/pulls?per_page=100&page=2"),
                &last,
            );
            if case == "later" {
                replay.read(true, "pulls/108".into(), &data["pull"]);
                replay.read(true, format!("git/commits/{sha}"), &data["commit"]);
            }
            let result = select_event(
                &mut EventSource {
                    commands: &mut replay,
                    authenticated: true,
                },
                REPO,
                name,
                &event,
                None,
            );
            match case {
                "absent" => assert_eq!(result.unwrap(), None),
                "manual" => assert_eq!(
                    result.unwrap_err(),
                    "recovery requires a landed dependency merge by GitHub Actions"
                ),
                "later" => assert_eq!(result.unwrap().unwrap()["pr"], 108),
                _ => assert_eq!(
                    result.unwrap_err(),
                    "ambiguous landed dependency pull request"
                ),
            }
            replay.drained();
        }
    }

    #[test]
    fn dependency_merge_rechecks_detail_before_reading_the_commit_and_binds_the_second_parent() {
        let data = fixture();
        let sha = data["run"]["head_sha"].as_str().unwrap();
        for (path, value, stop) in [
            ("/pull/number", json!(109), "detail"),
            ("/pull/merged", json!(false), "detail"),
            ("/pull/merged_at", json!(""), "detail"),
            ("/pull/merge_commit_sha", json!("a".repeat(40)), "detail"),
            ("/pull/base/repo/full_name", json!("other/repo"), "detail"),
            ("/pull/base/ref", json!("main"), "detail"),
            ("/pull/user/login", json!("other"), "detail"),
            ("/pull/merged_by/login", json!("other"), "ignore"),
            (
                "/pull/auto_merge/enabled_by/login",
                json!("other"),
                "ignore",
            ),
            ("/pull/head/repo/full_name", json!("other/repo"), "parents"),
            ("/commit/sha", json!("a".repeat(40)), "parents"),
            ("/commit/parents/0/sha", json!("invalid"), "parents"),
            (
                "/commit/parents",
                json!([data["commit"]["parents"][1], data["commit"]["parents"][0]]),
                "parents",
            ),
        ] {
            let mut changed = data.clone();
            *changed.pointer_mut(path).unwrap() = value;
            let mut replay = Replay::new();
            replay.read(
                true,
                format!("commits/{sha}/pulls?per_page=100&page=1"),
                &data["associated"],
            );
            replay.read(true, "pulls/108".into(), &changed["pull"]);
            if stop == "parents" {
                replay.read(true, format!("git/commits/{sha}"), &changed["commit"]);
            }
            let result = select_event(
                &mut EventSource {
                    commands: &mut replay,
                    authenticated: true,
                },
                REPO,
                "workflow_run",
                &json!({"workflow_run":data["run"]}),
                None,
            );
            match stop {
                "detail" => assert_eq!(
                    result.unwrap_err(),
                    "pull request does not identify this merge",
                    "{path}"
                ),
                "ignore" => assert_eq!(result.unwrap(), None, "{path}"),
                _ => assert_eq!(
                    result.unwrap_err(),
                    "Git merge parents do not bind the dependency pull request head",
                    "{path}"
                ),
            }
            replay.drained();
        }
    }

    #[test]
    fn fixed_codeql_event_and_manual_attempt_select_the_same_parents() {
        let data = fixture();
        let sha = data["run"]["head_sha"].as_str().unwrap();
        for (name, auth, attempt) in [
            ("workflow_run", true, 1),
            ("workflow_dispatch", false, 1),
            ("workflow_run", true, 3),
            ("workflow_dispatch", false, 3),
        ] {
            let mut run = data["run"].clone();
            run["run_attempt"] = json!(attempt);
            let mut replay = Replay::new();
            let event = if name == "workflow_dispatch" {
                replay.read(
                    auth,
                    format!("actions/runs/{}/attempts/{}", run["id"], run["run_attempt"]),
                    &run,
                );
                json!({"inputs": {"codeql_attempt": format!("{}/{}", run["id"], attempt)},
                    "workflow_run": data["run"]})
            } else {
                json!({"workflow_run":run})
            };
            replay.read(
                auth,
                format!("commits/{sha}/pulls?per_page=100&page=1"),
                &data["associated"],
            );
            replay.read(auth, "pulls/108".into(), &data["pull"]);
            replay.read(auth, format!("git/commits/{sha}"), &data["commit"]);
            let result = select_event(
                &mut EventSource {
                    commands: &mut replay,
                    authenticated: auth,
                },
                REPO,
                name,
                &event,
                None,
            )
            .unwrap()
            .unwrap();
            assert_eq!(
                result,
                json!({"pr":108,"base": data["commit"]["parents"][0]["sha"],
                "head": data["pull"]["head"]["sha"], "sha":sha,
                "codeql_run": run["id"], "codeql_attempt": attempt})
            );
            replay.drained();
        }
    }

    const CHECK: &str = ".github/workflows/check.yml";

    fn checked_pull() -> (Value, Value, Value) {
        let data = fixture();
        let mut merged = data["pull"].clone();
        merged["head"]["ref"] = json!("dependabot/tool");
        let mut open = merged.clone();
        open["state"] = json!("open");
        open["merged"] = json!(false);
        open["auto_merge"]["merge_method"] = json!("merge");
        let run = json!({"head_sha":merged["head"]["sha"],"head_branch":"dependabot/tool","event":"pull_request",
            "path":CHECK,"repository":{"full_name":REPO},"head_repository":{"full_name":REPO},
            "status":"completed","conclusion":"success","actor":{"login":"dependabot[bot]"},"id":30,"run_attempt":2});
        (run, open, merged)
    }

    fn checked_event(replay: &mut Replay, run: &Value) -> Result<Option<Value>, String> {
        let result = select_event(
            &mut EventSource {
                commands: replay,
                authenticated: true,
            },
            REPO,
            "workflow_run",
            &json!({"workflow_run":run}),
            Some(CHECK),
        );
        replay.drained();
        result
    }

    #[test]
    fn checked_pull_distinguishes_the_default_refusal_from_an_unauthenticated_writer() {
        use chrono_host_release::verified_recipe::template_plan::host::Github;
        let (run, open, _) = checked_pull();
        let head = run["head_sha"].as_str().unwrap();
        let event = json!({"workflow_run":run});
        for authenticated in [true, false] {
            let mut replay = Replay::new();
            replay.read(
                authenticated,
                format!("commits/{head}/pulls?per_page=100&page=1"),
                &json!([open]),
            );
            replay.read(authenticated, "pulls/108".into(), &open);
            let result = if authenticated {
                let mut api = Github {
                    commands: &mut replay,
                };
                select_event(&mut api, REPO, "workflow_run", &event, Some(CHECK))
            } else {
                let mut api = EventSource {
                    commands: &mut replay,
                    authenticated: false,
                };
                select_event(&mut api, REPO, "workflow_run", &event, Some(CHECK))
            };
            let expected = if authenticated {
                "the checked PR has not merged"
            } else {
                "missing GH_TOKEN"
            };
            assert_eq!(result.unwrap_err(), expected);
            replay.drained();
        }
    }

    #[test]
    fn checked_pull_rejects_a_different_source_before_listing() {
        for (field, value) in [
            ("/head_repository/full_name", "another/repo"),
            ("/repository/full_name", "another/repo"),
            ("/event", "push"),
            ("/path", ".github/workflows/other.yml"),
            ("/status", "in_progress"),
            ("/conclusion", "failure"),
            ("/actor/login", "github-actions[bot]"),
            ("/head_branch", "dependabot-tool"),
            ("/head_sha", "short"),
        ] {
            let (mut run, _, _) = checked_pull();
            *run.pointer_mut(field).unwrap() = json!(value);
            assert_eq!(
                checked_event(&mut Replay::new(), &run).unwrap_err(),
                "expected the successful dependency PR check for this repository",
                "{field}"
            );
        }
    }

    #[test]
    fn checked_pull_validates_matching_numbers_before_uniqueness() {
        let (run, open, _) = checked_pull();
        let head = run["head_sha"].as_str().unwrap();
        let mut other = open.clone();
        other["head"]["repo"]["full_name"] = json!("other/repo");
        other["number"] = Value::Null;
        let mut bad = open.clone();
        bad["number"] = Value::Null;
        let missing = "expected one Dependabot PR at the checked head";
        for (rows, error) in [
            (json!([other]), missing),
            (json!([open, open]), missing),
            (json!([open, open, bad]), "invalid number"),
        ] {
            let mut replay = Replay::new();
            replay.read(
                true,
                format!("commits/{head}/pulls?per_page=100&page=1"),
                &rows,
            );
            assert_eq!(checked_event(&mut replay, &run).unwrap_err(), error);
        }
    }

    #[test]
    fn checked_pull_stops_before_an_unauthorized_write() {
        let (run, open, _) = checked_pull();
        let head = run["head_sha"].as_str().unwrap();
        let identity = "dependency PR identity changed after its check";
        let denied = "checked PR has no authorized native auto-merge; inspect and rerun this check";
        for (field, value, error) in [
            ("/draft", json!(true), denied),
            ("/head/repo/fork", json!(true), denied),
            ("/auto_merge/enabled_by/login", json!("other"), denied),
            ("/auto_merge/merge_method", json!("squash"), denied),
            ("/state", json!("unknown"), denied),
            ("/number", json!(109), identity),
            ("/user/login", json!("other"), identity),
            ("/base/ref", json!("main"), identity),
            ("/base/repo/full_name", json!("other/repo"), identity),
            ("/head/repo/full_name", json!("other/repo"), identity),
            ("/head/ref", json!("dependabot/different"), identity),
            ("/head/sha", json!("a".repeat(40)), identity),
        ] {
            let mut detail = open.clone();
            detail["draft"] = json!(false);
            detail["head"]["repo"]["fork"] = json!(false);
            *detail.pointer_mut(field).unwrap() = value;
            let mut replay = Replay::new();
            replay.read(
                true,
                format!("commits/{head}/pulls?per_page=100&page=1"),
                &json!([open]),
            );
            replay.read(true, "pulls/108".into(), &detail);
            assert_eq!(
                checked_event(&mut replay, &run).unwrap_err(),
                error,
                "{field}"
            );
        }
    }

    #[test]
    fn protected_write_must_land_the_checked_head_and_return_the_same_commit() {
        let (run, mut open, merged) = checked_pull();
        open["auto_merge"]["merge_method"] = json!("MeRgE");
        let head = run["head_sha"].as_str().unwrap();
        let stale = "protected merge did not land the checked head; inspect and rerun this check";
        for (field, value, error) in [
            ("/head/sha", json!("a".repeat(40)), stale),
            ("/number", json!(109), stale),
            ("/merged", json!(false), stale),
            (
                "/merge_commit_sha",
                json!("b".repeat(40)),
                "protected merge and PR record disagree",
            ),
        ] {
            let mut after = merged.clone();
            *after.pointer_mut(field).unwrap() = value;
            let mut replay = Replay::new();
            replay.read(
                true,
                format!("commits/{head}/pulls?per_page=100&page=1"),
                &json!([open]),
            );
            replay.read(true, "pulls/108".into(), &open);
            replay.put(
                head,
                200,
                json!({"merged":true,"sha":merged["merge_commit_sha"]}),
            );
            replay.read(true, "pulls/108".into(), &after);
            assert_eq!(
                checked_event(&mut replay, &run).unwrap_err(),
                error,
                "{field}"
            );
        }
    }

    #[test]
    fn automatic_pull_miss_needs_no_run_numbers_and_never_falls_back_to_codeql() {
        let (mut run, mut closed, _) = checked_pull();
        run["id"] = Value::Null;
        run["run_attempt"] = Value::Null;
        closed["state"] = json!("closed");
        let head = run["head_sha"].as_str().unwrap();
        let mut replay = Replay::new();
        replay.read(
            true,
            format!("commits/{head}/pulls?per_page=100&page=1"),
            &json!([closed]),
        );
        replay.read(true, "pulls/108".into(), &closed);
        assert_eq!(checked_event(&mut replay, &run).unwrap(), None);
    }

    #[test]
    fn selected_pull_validates_id_before_attempt_after_reading_the_merge() {
        let data = fixture();
        for (id, error) in [
            (Value::Null, "invalid id"),
            (json!(30), "invalid run_attempt"),
        ] {
            let (mut run, _, merged) = checked_pull();
            run["id"] = id;
            run["run_attempt"] = Value::Null;
            let head = run["head_sha"].as_str().unwrap();
            let sha = merged["merge_commit_sha"].as_str().unwrap();
            let mut replay = Replay::new();
            replay.read(
                true,
                format!("commits/{head}/pulls?per_page=100&page=1"),
                &json!([merged]),
            );
            replay.read(true, "pulls/108".into(), &merged);
            replay.read(true, format!("git/commits/{sha}"), &data["commit"]);
            assert_eq!(checked_event(&mut replay, &run).unwrap_err(), error);
        }
    }

    #[test]
    fn one_protected_write_then_readback_for_success_and_conflict() {
        let (run, open, merged) = checked_pull();
        let head = run["head_sha"].as_str().unwrap();
        let sha = merged["merge_commit_sha"].as_str().unwrap();
        let data = fixture();
        for status in [200, 405, 409, 403] {
            let mut replay = Replay::new();
            replay.read(
                true,
                format!("commits/{head}/pulls?per_page=100&page=1"),
                &json!([open]),
            );
            replay.read(true, "pulls/108".into(), &open);
            replay.put(head, status, json!({"merged":true,"sha":sha}));
            if status != 403 {
                replay.read(true, "pulls/108".into(), &merged);
                replay.read(true, format!("git/commits/{sha}"), &data["commit"]);
            }
            let result = checked_event(&mut replay, &run);
            if status == 403 {
                assert!(result.unwrap_err().contains("HTTP 403"));
            } else {
                let value = result.unwrap().unwrap();
                assert_eq!(value["sha"], sha);
                assert_eq!(value["pr_check_run"], 30);
                assert_eq!(value["pr_check_attempt"], 2);
                assert_eq!(
                    value,
                    json!({"pr":108,"base":data["commit"]["parents"][0]["sha"],
                    "head":head,"sha":sha,"pr_check_run":30,"pr_check_attempt":2})
                );
            }
        }
    }
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn binary_template_binds_only_the_requested_ancestor_and_preserves_failures() {
    use chrono_host_release::verified_recipe::template_build::host::bind;
    let sha = "ab".repeat(20);
    let mut calls = Vec::new();
    let result = bind(&sha, &mut |program, args, capture| {
        assert_eq!(program, "git");
        calls.push((args.join(" "), capture));
        Ok((0, format!("{sha}\n\n").into_bytes()))
    });
    assert_eq!(result, 0);
    assert_eq!(
        calls,
        [
            (format!("merge-base --is-ancestor {sha} HEAD"), false),
            (format!("checkout --detach {sha}"), false),
            ("rev-parse HEAD".into(), true)
        ]
    );
    assert_eq!(
        bind("ABC", &mut |_, _, _| panic!("invalid SHA invoked Git")),
        1
    );
    assert_eq!(
        bind(&sha, &mut |_, args, _| {
            assert_eq!(args[0], "merge-base");
            Ok((17, vec![]))
        }),
        17
    );
    assert_eq!(bind(&sha, &mut |_, _, _| Ok((0, b"wrong\n".to_vec()))), 1);

    // Exercise the real adapter. Only rev-parse stdout is captured.
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    mock(root, "git");
    let run = |calls: &[Value]| {
        fs::write(root.join("mock.json"), serde_json::to_vec(calls).unwrap()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let out = run_cli(
            root,
            "bind-template-source",
            &[],
            b"",
            &[("SOURCE_SHA", &sha)],
        );
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls.len().to_string()
        );
        out
    };
    let ancestor = json!({
        "program":"git","args":["merge-base","--is-ancestor",sha,"HEAD"],
        "stdout":"ancestor\n","stderr":"ancestor diagnostic\n"
    });
    let out = run(&[
        ancestor.clone(),
        json!({"program":"git","args":["checkout","--detach",sha],
            "stdout":"checkout\n","stderr":"checkout diagnostic\n"}),
        json!({"program":"git","args":["rev-parse","HEAD"],
            "stdout":format!("{sha}\n\n"),"stderr":"head diagnostic\n","exit":73}),
    ]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(out.stdout, b"ancestor\ncheckout\n");
    assert_eq!(
        out.stderr,
        b"ancestor diagnostic\ncheckout diagnostic\nhead diagnostic\n"
    );
    let mut interrupted = ancestor;
    interrupted["abort"] = json!(true);
    let out = run(&[interrupted]);
    assert_eq!(out.status.code(), Some(134), "{out:?}");
    assert_eq!(out.stdout, b"ancestor\n");
    assert_eq!(out.stderr, b"ancestor diagnostic\n");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn template_binary_cli_reads_only_the_selected_environment_prefix() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    fs::create_dir(root.join("runner")).unwrap();
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    fs::write(
        root.join(".chrono-harness/release.json"),
        br#"{"build":"build-probe","binary":"tool"}"#,
    )
    .unwrap();
    let output = root.join("workflow-out");
    fs::write(&output, b"prior=value\n").unwrap();
    let vars = [
        ("RUNNER_TEMP", "runner"),
        ("PLATFORM", "linux"),
        ("GITHUB_OUTPUT", "workflow-out"),
        ("OUTPUT_KEY", "build_artifact"),
        ("ARTIFACT_ID", "31"),
        ("ARCHIVE_SHA", "archive-original"),
        ("GITHUB_RUN_ID", "71"),
        ("GITHUB_RUN_ATTEMPT", "3"),
    ];
    for (command, key) in [
        ("bind-template-source", "SOURCE_SHA"),
        ("build-template-binary", "RUNNER_TEMP"),
    ] {
        let result = run_cli(&root, command, &[], b"", &[("PLATFORM", "unused")]);
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty());
        assert_eq!(
            result.stderr,
            format!("{key}: unbound variable\n").as_bytes()
        );
    }
    for (index, (key, _)) in vars.iter().enumerate() {
        let result = run_cli(&root, "record-template-artifact", &[], b"", &vars[..index]);
        assert_eq!(result.status.code(), Some(1), "{key}: {result:?}");
        assert!(result.stdout.is_empty());
        assert_eq!(
            result.stderr,
            format!("{key}: unbound variable\n").as_bytes()
        );
        assert_eq!(fs::read(&output).unwrap(), b"prior=value\n");
        assert!(!root.join("runner/dist").exists());
    }

    mock(&root, "build-probe");
    replies(
        &root,
        &[(
            &["linux", "runner/dist"],
            json!({"program":"build-probe","stdout":"built\n","stderr":"original\n","exit":37}),
        )],
    );
    let built = run_cli(&root, "build-template-binary", &[], b"", &vars[..2]);
    assert_eq!(built.status.code(), Some(37), "{built:?}");
    assert_eq!(built.stdout, b"built\n");
    assert_eq!(built.stderr, b"original\n");
    assert!(root.join("runner/dist").is_dir());
    assert_eq!(fs::read(&output).unwrap(), b"prior=value\n");

    let config = root.join(".chrono-harness/release.json");
    let original = fs::read(&config).unwrap();
    fs::write(&config, br#"{"build":"build-probe","binary":false}"#).unwrap();
    let silent = run_cli(&root, "record-template-artifact", &[], b"", &vars);
    assert_eq!(silent.status.code(), Some(1), "{silent:?}");
    assert!(silent.stdout.is_empty() && silent.stderr.is_empty());
    assert_eq!(fs::read(&output).unwrap(), b"prior=value\n");
    fs::write(config, original).unwrap();

    let missing = run_cli(&root, "record-template-artifact", &[], b"", &vars);
    assert_eq!(missing.status.code(), Some(1));
    assert!(missing.stdout.is_empty());
    assert_eq!(
        missing.stderr,
        format!("{}\n", std::io::Error::from_raw_os_error(2)).as_bytes()
    );
    assert_eq!(fs::read(&output).unwrap(), b"prior=value\n");
    fs::write(root.join("runner/dist/tool-linux"), b"abc").unwrap();
    let recorded = run_cli(&root, "record-template-artifact", &[], b"", &vars);
    assert_eq!(recorded.status.code(), Some(0), "{recorded:?}");
    assert!(recorded.stdout.is_empty() && recorded.stderr.is_empty());
    assert_eq!(
        fs::read_to_string(&output).unwrap(),
        concat!(
            "prior=value\nbuild_artifact={\"id\":\"31\",\"archive\":\"archive-original\",",
            "\"file\":\"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad\",\"run\":\"71\",\"attempt\":\"3\"}\n"
        )
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn template_script_cli_validates_arity_then_keeps_the_first_build_exit() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let short = run_cli(
        &root,
        "build-template-binary",
        &["--script", "launcher", "manifest"],
        b"",
        &[],
    );
    assert_eq!(short.status.code(), Some(2));
    assert!(short.stdout.is_empty());
    assert_eq!(
        short.stderr,
        b"expected build-template-binary --script LAUNCHER MANIFEST BINARY PLATFORM DESTINATION\n"
    );

    mock(&root, "cargo");
    let args = [
        "--script", "launcher", "manifest", "tool", "platform", "output",
    ];
    for (cargo, exit, stderr) in [
        (17, 17, "original\n"),
        (
            0,
            1,
            "original\nlauncher: line 6: CARGO_TARGET_DIR: unbound variable\n",
        ),
    ] {
        replies(
            &root,
            &[(
                &[
                    "build",
                    "--release",
                    "--locked",
                    "--manifest-path",
                    "manifest",
                ],
                json!({"program":"cargo","stdout":"compile\n","stderr":"original\n","exit":cargo}),
            )],
        );
        let result = run_cli(&root, "build-template-binary", &args, b"", &[]);
        assert_eq!(result.status.code(), Some(exit), "{result:?}");
        assert_eq!(result.stdout, b"compile\n");
        assert_eq!(result.stderr, stderr.as_bytes());
        assert!(!root.join("output").exists());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn template_cargo_entrypoints_keep_operands_streams_and_the_first_failed_step() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let script = [
        "--script",
        "launcher",
        "manifest path",
        "script-tool",
        "macos-aarch64",
        "artifact path",
    ];
    let vars = [("CARGO_TARGET_DIR", "target path")];
    let program = "target path/release/script-tool";
    let run_script = || run_cli(root, "build-template-binary", &script, b"", &vars);

    let out = run_script();
    assert_eq!(out.status.code(), Some(127), "{out:?}");
    assert!(out.stdout.is_empty());
    assert_eq!(out.stderr, b"launcher: line 5: cargo: command not found\n");

    let cargo = [
        "build",
        "--release",
        "--locked",
        "--manifest-path",
        "manifest path",
    ];
    let compiled =
        json!({"program":"cargo","stdout":"compiled\n","stderr":"compiler diagnostic\n"});
    mock(root, "cargo");
    replies(root, &[(&cargo, compiled.clone())]);
    let out = run_script();
    assert_eq!(out.status.code(), Some(127), "{out:?}");
    assert_eq!(out.stdout, b"compiled\n");
    assert_eq!(out.stderr, b"compiler diagnostic\nlauncher: line 6: target path/release/script-tool: No such file or directory\n");

    fs::create_dir_all(root.join(program)).unwrap();
    let out = run_script();
    assert_eq!(out.status.code(), Some(126), "{out:?}");
    assert_eq!(out.stdout, b"compiled\n");
    assert_eq!(
        out.stderr,
        b"compiler diagnostic\nlauncher: line 6: target path/release/script-tool: Is a directory\n"
    );

    fs::rename(root.join(program), root.join("original-directory")).unwrap();
    mock(root, program);
    let help = json!({"program":"script-tool","stdout":"help\n","stderr":"help diagnostic\n"});
    replies(
        root,
        &[(&cargo, compiled.clone()), (&["--help"], help.clone())],
    );
    let out = run_script();
    assert_eq!(out.status.code(), Some(127), "{out:?}");
    assert_eq!(out.stdout, b"compiled\nhelp\n");
    assert_eq!(
        out.stderr,
        b"compiler diagnostic\nhelp diagnostic\nlauncher: line 7: cp: command not found\n"
    );

    mock(root, "cp");
    let copy =
        |code| json!({"program":"cp","stdout":"copy\n","stderr":"copy diagnostic\n","exit":code});
    let script_copy = [program, "artifact path/script-tool-macos-aarch64"];
    for (help_exit, copy_exit) in [(23, 0), (0, 29), (0, 0)] {
        let mut help = help.clone();
        help["exit"] = json!(help_exit);
        let mut calls = vec![(&cargo[..], compiled.clone()), (&["--help"][..], help)];
        if help_exit == 0 {
            calls.push((&script_copy, copy(copy_exit)));
        }
        replies(root, &calls);
        let out = run_script();
        assert_eq!(
            out.status.code(),
            Some(if help_exit == 0 { copy_exit } else { help_exit }),
            "{out:?}"
        );
        assert_eq!(
            out.stdout,
            if help_exit == 0 {
                &b"compiled\nhelp\ncopy\n"[..]
            } else {
                b"compiled\nhelp\n"
            }
        );
        assert_eq!(
            out.stderr,
            if help_exit == 0 {
                &b"compiler diagnostic\nhelp diagnostic\ncopy diagnostic\n"[..]
            } else {
                b"compiler diagnostic\nhelp diagnostic\n"
            }
        );
        assert!(!root.join("artifact path").exists());
    }

    fs::create_dir(root.join(".chrono-harness")).unwrap();
    fs::create_dir(root.join("runner")).unwrap();
    fs::write(
        root.join(".chrono-harness/release.json"),
        br#"{"build":{"cargo_manifest":"manifest path"},"binary":"script-tool"}"#,
    )
    .unwrap();
    replies(
        root,
        &[
            (&cargo, compiled),
            (&["--help"], help),
            (&[program, "runner/dist/script-tool-linux-x86_64"], copy(0)),
        ],
    );
    let out = run_cli(
        root,
        "build-template-binary",
        &[],
        b"",
        &[
            vars[0],
            ("RUNNER_TEMP", "runner"),
            ("PLATFORM", "linux-x86_64"),
        ],
    );
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(out.stdout, b"compiled\nhelp\ncopy\n");
    assert_eq!(
        out.stderr,
        b"compiler diagnostic\nhelp diagnostic\ncopy diagnostic\n"
    );
    assert!(root.join("runner/dist").is_dir());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn template_script_diagnostics_distinguish_the_explicit_bash_mode() {
    use chrono_host_release::verified_recipe::template_build::host::script_build_for_bash;
    use std::{ffi::OsStr, io};

    let temp = tempfile::tempdir().unwrap();
    let target = temp.path();
    let program = target.join("release/tool");
    fs::create_dir_all(program.parent().unwrap()).unwrap();
    for directory in [false, true] {
        if directory {
            fs::create_dir(&program).unwrap();
        }
        for bash3 in [false, true] {
            let mut stderr = Vec::new();
            let mut calls = 0;
            let code = script_build_for_bash(
                OsStr::new("launcher"),
                OsStr::new("manifest"),
                OsStr::new("tool"),
                OsStr::new("platform"),
                OsStr::new("output"),
                Some(target.as_os_str()),
                bash3,
                &mut |name, args| {
                    calls += 1;
                    if calls == 1 {
                        assert_eq!(name, "cargo");
                        assert_eq!(
                            args,
                            [
                                "build",
                                "--release",
                                "--locked",
                                "--manifest-path",
                                "manifest"
                            ]
                        );
                        return Ok(0);
                    }
                    assert_eq!(name, program.as_os_str());
                    assert_eq!(args, ["--help"]);
                    Err(io::Error::from_raw_os_error(if directory { 13 } else { 2 }))
                },
                &mut stderr,
            );
            assert_eq!(calls, 2);
            let (expected, reason) = match (directory, bash3) {
                (true, true) => (126, "is a directory"),
                (true, false) => (126, "Is a directory"),
                (false, true) => (1, "No such file or directory"),
                (false, false) => (127, "No such file or directory"),
            };
            assert_eq!(code, expected);
            assert_eq!(
                stderr,
                format!("launcher: line 6: {}: {reason}\n", program.display()).as_bytes()
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn binary_template_build_and_receipt_use_the_original_artifact() {
    use chrono_host_release::verified_recipe::template_build::host::{Producer, build, receipt};
    use std::fs;
    let root = tempfile::tempdir().unwrap();
    let config = root.path().join("release.json");
    let dist = root.path().join("dist");
    let output = root.path().join("out");
    fs::write(
        &config,
        r#"{"build":"release/test program","binary":"chrono-pr"}"#,
    )
    .unwrap();
    let result = build(
        &config,
        &dist,
        "linux-x86_64",
        None,
        &mut |cmd, args, capture| {
            assert_eq!(cmd, "./release/test program");
            assert_eq!(args, ["linux-x86_64", dist.to_str().unwrap()]);
            assert!(!capture && dist.is_dir());
            Ok((41, vec![]))
        },
    )
    .unwrap();
    assert_eq!(result, 41);
    assert_eq!(
        build(&config, &dist, "linux-x86_64", None, &mut |_, _, _| panic!(
            "existing directory invoked build"
        ))
        .unwrap_err()
        .0,
        1
    );
    let producer = || Producer {
        platform: "linux-x86_64",
        key: "linux",
        id: "12",
        archive: "hash",
        run: "5",
        attempt: "2",
    };
    assert_eq!(
        receipt(&config, &dist, &output, producer()).unwrap_err().0,
        1
    );
    assert!(!output.exists());
    fs::write(dist.join("chrono-pr-linux-x86_64"), b"abc").unwrap();
    fs::write(&output, "previous=value\n").unwrap();
    receipt(&config, &dist, &output, producer()).unwrap();
    assert_eq!(
        fs::read_to_string(output).unwrap(),
        concat!(
            "previous=value\nlinux={\"id\":\"12\",\"archive\":\"hash\",",
            "\"file\":\"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad\",\"run\":\"5\",\"attempt\":\"2\"}\n"
        )
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn binary_template_configuration_failures_precede_commands_and_receipt_writes() {
    use chrono_host_release::verified_recipe::template_build::host::{Producer, build, receipt};
    use std::fs;
    for (input, code, diagnostic) in [
        (None, 2, std::io::Error::from_raw_os_error(2).to_string()),
        (
            Some("{"),
            5,
            "EOF while parsing an object at line 1 column 1".into(),
        ),
        (Some("{}"), 1, String::new()),
        (Some(r#"{"build":null,"binary":null}"#), 1, String::new()),
        (Some(r#"{"build":false,"binary":false}"#), 1, String::new()),
    ] {
        let root = tempfile::tempdir().unwrap();
        let config = root.path().join("release.json");
        let dist = root.path().join("dist");
        let output = root.path().join("out");
        if let Some(input) = input {
            fs::write(&config, input).unwrap();
        }
        let mut invoke = |_: &str, _: &[&str], _: bool| panic!("unexpected command");
        let expected = (code, diagnostic);
        assert_eq!(
            build(&config, &dist, "linux", None, &mut invoke),
            Err(expected.clone())
        );
        assert!(dist.is_dir());
        assert_eq!(
            build(&config, &dist, "linux", None, &mut invoke),
            Err((1, std::io::Error::from_raw_os_error(17).to_string()))
        );
        fs::write(&output, "previous\n").unwrap();
        let source = Producer {
            platform: "linux",
            key: "linux",
            id: "12",
            archive: "hash",
            run: "5",
            attempt: "2",
        };
        assert_eq!(receipt(&config, &dist, &output, source), Err(expected));
        assert_eq!(fs::read_to_string(output).unwrap(), "previous\n");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn binary_template_fields_trim_only_terminal_lf_in_each_consumer() {
    use chrono_host_release::verified_recipe::template_build::host::{Producer, build, receipt};
    use std::fs;
    for (input, expected) in [
        (json!("工具\nname \r\n\n"), "工具\nname \r"),
        (json!("tool \n"), "tool "),
        (json!("\n\n"), ""),
        (json!("plain"), "plain"),
        (json!(true), "true"),
        (json!(0), "0"),
        (json!(17), "17"),
        (json!(["a", 2]), r#"["a",2]"#),
        (json!({"key":"v"}), r#"{"key":"v"}"#),
    ] {
        let root = tempfile::tempdir().unwrap();
        let config = root.path().join("release.json");
        let dist = root.path().join("dist");
        let output = root.path().join("out");
        fs::write(&config, json!({"build":input,"binary":input}).to_string()).unwrap();
        let mut calls = 0;
        let result = build(&config, &dist, "linux", None, &mut |cmd, args, capture| {
            calls += 1;
            assert_eq!(cmd, format!("./{expected}"));
            assert_eq!(args, ["linux", dist.to_str().unwrap()]);
            assert!(!capture);
            Ok((41, vec![]))
        });
        assert_eq!(result, Ok(41));
        assert_eq!(calls, 1);
        fs::write(dist.join(format!("{expected}-linux")), b"abc").unwrap();
        let source = Producer {
            platform: "linux",
            key: "linux",
            id: "12",
            archive: "hash",
            run: "5",
            attempt: "2",
        };
        receipt(&config, &dist, &output, source).unwrap();
        assert_eq!(
            fs::read_to_string(output).unwrap(),
            concat!(
                "linux={\"id\":\"12\",\"archive\":\"hash\",",
                "\"file\":\"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad\",\"run\":\"5\",\"attempt\":\"2\"}\n"
            )
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn script_build_leaves_destination_to_cp_and_preserves_raw_arguments() {
    use chrono_host_release::verified_recipe::template_build::host::script_build;
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;
    let root = tempfile::tempdir().unwrap();
    let missing = root.path().join("absent");
    let existing = root.path().join("exists");
    std::fs::create_dir(&existing).unwrap();
    let script = OsStr::new(".chrono-harness/build-release.sh");
    let manifest = OsStr::new("crates/pr/Cargo.toml");
    let binary = OsStr::new("chrono-pr");
    let platform = OsStr::from_bytes(b"platform-\xff");
    let target = OsStr::from_bytes(b"./build-\xfe");
    let exe = OsStr::from_bytes(b"./build-\xfe/release/chrono-pr");
    for dest in [&existing, &missing] {
        for (failure, expected) in [(0, 0), (1, 101), (2, 17), (3, 1)] {
            let mut stderr = Vec::new();
            let mut calls = 0;
            let code = script_build(
                script,
                manifest,
                binary,
                platform,
                dest.as_os_str(),
                Some(target),
                &mut |program, args| {
                    calls += 1;
                    match calls {
                        1 => {
                            assert_eq!(program, "cargo");
                            let args: Vec<_> = args.iter().map(|arg| arg.as_bytes()).collect();
                            assert_eq!(
                                args,
                                [
                                    b"build".as_slice(),
                                    b"--release",
                                    b"--locked",
                                    b"--manifest-path",
                                    manifest.as_bytes()
                                ]
                            );
                        }
                        2 => {
                            assert_eq!(program, exe);
                            assert_eq!(args, ["--help"]);
                        }
                        3 => {
                            assert_eq!(program, "cp");
                            assert_eq!(args[0], exe);
                            assert_eq!(
                                args[1].as_bytes(),
                                [dest.as_os_str().as_bytes(), b"/chrono-pr-platform-\xff"].concat()
                            );
                        }
                        _ => panic!("unexpected command"),
                    }
                    Ok(if calls == failure { expected } else { 0 })
                },
                &mut stderr,
            );
            assert_eq!(code, expected);
            assert_eq!(calls, if failure == 0 { 3 } else { failure });
            assert!(stderr.is_empty());
            assert!(!missing.exists());
        }
    }
    let mut stderr = Vec::new();
    let code = script_build(
        script,
        manifest,
        binary,
        platform,
        missing.as_os_str(),
        None,
        &mut |program, _| {
            assert_eq!(program, "cargo");
            Ok(0)
        },
        &mut stderr,
    );
    assert_eq!(code, 1);
    assert_eq!(
        stderr,
        b".chrono-harness/build-release.sh: line 6: CARGO_TARGET_DIR: unbound variable\n"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn declared_cargo_build_runs_help_before_copy_and_preserves_the_first_exit() {
    use chrono_host_release::verified_recipe::template_build::host::build;
    use std::fs;
    let root = tempfile::tempdir().unwrap();
    let config = root.path().join("release.json");
    fs::write(
        &config,
        r#"{"binary":"chrono-pr","build":{"cargo_manifest":"crates/my pr/Cargo.toml"}}"#,
    )
    .unwrap();
    let target = "/build target";
    let exe = "/build target/release/chrono-pr";
    for failure in 0..=3 {
        let dist = root.path().join(format!("dist {failure}"));
        let artifact = dist.join("chrono-pr-linux-x86_64");
        let expected = [
            (
                "cargo",
                vec![
                    "build",
                    "--release",
                    "--locked",
                    "--manifest-path",
                    "crates/my pr/Cargo.toml",
                ],
            ),
            (exe, vec!["--help"]),
            ("cp", vec![exe, artifact.to_str().unwrap()]),
        ];
        let mut count = 0;
        let result = build(
            &config,
            &dist,
            "linux-x86_64",
            Some(target),
            &mut |program, args, capture| {
                assert!(!capture);
                assert_eq!(program, expected[count].0);
                assert_eq!(args, expected[count].1);
                count += 1;
                Ok((if count == failure { 73 } else { 0 }, vec![]))
            },
        )
        .unwrap();
        assert_eq!(
            (result, count),
            if failure == 0 { (0, 3) } else { (73, failure) }
        );
    }
    let mut count = 0;
    let error = build(
        &config,
        &root.path().join("no target"),
        "macos-aarch64",
        None,
        &mut |program, _, _| {
            assert_eq!(program, "cargo");
            count += 1;
            Ok((0, vec![]))
        },
    )
    .unwrap_err();
    assert_eq!(count, 1);
    assert_eq!(error.0, 1);
    assert!(error.1.contains("CARGO_TARGET_DIR"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn fixed_config_keeps_native_reasons_and_delivers_the_same_child_to_both_adapters() {
    const SHA: &str = "0000000000000000000000000000000000000000";
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let event = json!({"repository":{"full_name":"owner/repo"},"ref":"refs/heads/dev","inputs":{"preview":"v1.2.3-alpha.1"}});
    fs::write(root.join("event"), event.to_string()).unwrap();
    let path = format!("repos/owner/repo/contents/.chrono-harness/release.json?ref={SHA}");
    let check = |sha: &str, reply: Option<Value>, class: &str, message: &str, inner: &[&str]| {
        let vars = [
            ("GITHUB_REPOSITORY", "owner/repo"),
            ("GITHUB_EVENT_PATH", "event"),
            ("GITHUB_EVENT_NAME", "workflow_dispatch"),
            ("GITHUB_SHA", sha),
            ("MODE", "preview"),
            ("TAG", "v1.2.3"),
            ("SOURCE_SHA", sha),
        ];
        let calls = reply.as_slice();
        fs::write(root.join("mock.json"), serde_json::to_vec(calls).unwrap()).unwrap();
        for (command, outer, native) in [
            (
                "plan-template-release",
                ["plan.call", "event.source_config"],
                format!("gh api {path} exited 13"),
            ),
            (
                "publish-template-release",
                ["publish.call", "main.config"],
                "cannot read release config at fixed source".to_owned(),
            ),
        ] {
            let frames = [outer.as_slice(), inner].concat();
            let mut expected = json!({"class":class, "message":message, "frames":frames});
            let native = if reply.is_some() {
                expected["child"] = json!([13, ["gh", "api", path]]);
                native.as_str()
            } else {
                message
            };
            for (args, code, stderr) in [
                (&[][..], 2, format!("{native}\n")),
                (&["--copier-cli"][..], 1, format!("{class}: {message}\n")),
                (&["--copier-diagnostic", "report"][..], 1, String::new()),
            ] {
                fs::write(root.join("calls"), "0").unwrap();
                fs::write(root.join("report"), "old".repeat(256)).unwrap();
                let out = run_cli(root, command, args, b"", &vars);
                assert_eq!(out.status.code(), Some(code), "{command} {args:?}: {out:?}");
                assert!(out.stdout.is_empty());
                assert_eq!(out.stderr, stderr.as_bytes(), "{command} {args:?}");
                assert_eq!(
                    fs::read_to_string(root.join("calls")).unwrap(),
                    calls.len().to_string()
                );
                if args.len() == 2 {
                    let report: Value =
                        serde_json::from_slice(&fs::read(root.join("report")).unwrap()).unwrap();
                    assert_eq!(report, expected);
                }
            }
        }
    };

    // A non-executable stand-in fails during spawn, before any child can return a status.
    fs::write(root.join("gh"), b"").unwrap();
    let denied = std::io::Error::from_raw_os_error(13);
    check(
        SHA,
        None,
        "ValueError",
        &format!("E_RELEASE_PUBLICATION: {denied}"),
        &[],
    );
    mock(root, "gh");
    check(
        &"g".repeat(40),
        None,
        "ValueError",
        "release config requires a commit SHA",
        &["config.require", "require.raise"],
    );
    check(
        SHA,
        Some(json!({"program":"gh","args":["api",path],"exit":13,"stdout":"invalid JSON"})),
        "subprocess.CalledProcessError",
        &format!("Command '['gh', 'api', '{path}']' returned non-zero exit status 13."),
        &["config.api", "api.check_output"],
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn plan_output_preserves_stdout_and_distinguishes_lookup_from_open() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    mock(root, "gh");
    fs::write(root.join("mock.json"), "[]").unwrap();
    fs::write(root.join("calls"), "0").unwrap();
    let event =
        json!({"repository":{"full_name":"owner/repo"},"workflow_run":{"head_branch":"main"}});
    fs::write(root.join("event"), event.to_string()).unwrap();
    let run = |extra: &[(&str, &str)], code| {
        let mut vars = vec![
            ("GITHUB_REPOSITORY", "owner/repo"),
            ("GITHUB_EVENT_PATH", "event"),
            ("GITHUB_EVENT_NAME", "workflow_run"),
            ("GITHUB_SHA", "0000000000000000000000000000000000000000"),
        ];
        vars.extend_from_slice(extra);
        fs::write(root.join("report"), b"prior receipt").unwrap();
        let out = run_cli(
            root,
            "plan-template-release",
            &["--copier-diagnostic", "report"],
            b"",
            &vars,
        );
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        assert_eq!(out.stdout, b"{\"mode\": \"complete\"}\n");
        assert!(out.stderr.is_empty(), "{out:?}");
        assert_eq!(fs::read(root.join("calls")).unwrap(), b"0");
        fs::read(root.join("report")).unwrap()
    };

    assert_eq!(
        serde_json::from_slice::<Value>(&run(&[], 1)).unwrap(),
        json!({"class":"KeyError","message":"'GITHUB_OUTPUT'","frames":["plan.output_variable"]})
    );
    fs::write(root.join("output"), b"prior=value\n").unwrap();
    assert_eq!(run(&[("GITHUB_OUTPUT", "output")], 0), b"prior receipt");
    assert_eq!(
        fs::read(root.join("output")).unwrap(),
        b"prior=value\nmode=complete\n"
    );

    // Use the original empty command directory for the failing open.
    fs::create_dir(root.join("empty-bin")).unwrap();
    fs::create_dir(root.join("out-dir")).unwrap();
    let report = run(&[("GITHUB_OUTPUT", "out-dir"), ("PATH", "empty-bin")], 1);
    assert_eq!(
        serde_json::from_slice::<Value>(&report).unwrap(),
        json!({
            "class":"IsADirectoryError",
            "message":"[Errno 21] Is a directory: 'out-dir'",
            "frames":["plan.open_output"]
        })
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn plan_event_failure_keeps_the_first_input_and_its_original_bytes_or_text() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    mock(root, "gh");
    fs::write(root.join("mock.json"), "[]").unwrap();
    fs::write(root.join("calls"), "0").unwrap();
    let report = |path: &str, route: bool| {
        fs::write(root.join("report"), "old".repeat(256)).unwrap();
        let vars = [
            ("GITHUB_REPOSITORY", "owner/repo"),
            ("GITHUB_EVENT_PATH", path),
            ("GITHUB_EVENT_NAME", "workflow_dispatch"),
            ("GITHUB_SHA", "bad"),
        ];
        let out = run_cli(
            root,
            "plan-template-release",
            &["--copier-diagnostic", "report"],
            b"",
            if route { &vars } else { &vars[..2] },
        );
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty() && out.stderr.is_empty(), "{out:?}");
        serde_json::from_slice::<Value>(&fs::read(root.join("report")).unwrap()).unwrap()
    };
    for (bytes, detail) in [
        (
            &b"x\xe2\x98"[..],
            "bytes in position 1-2: unexpected end of data",
        ),
        (
            &b"x\xe2\x98!"[..],
            "bytes in position 1-2: invalid continuation byte",
        ),
        (&b"x\xff"[..], "byte 0xff in position 1: invalid start byte"),
    ] {
        fs::write(root.join("event"), bytes).unwrap();
        assert_eq!(
            report("event", false),
            json!({
                "class":"UnicodeDecodeError", "message":format!("'utf-8' codec can't decode {detail}"),
                "frames":["plan.read_event"], "undecodable":bytes
            })
        );
    }
    for (text, message) in [
        ("[\n\"é\",", "Expecting value: line 2 column 5 (char 6)"),
        ("\"🍎\" x", "Extra data: line 1 column 5 (char 4)"),
    ] {
        fs::write(root.join("event"), text).unwrap();
        assert_eq!(
            report("event", false),
            json!({
                "class":"json.decoder.JSONDecodeError","message":message,
                "frames":["plan.decode_event"], "json_source":text
            })
        );
    }
    for (event, kind, frame) in [
        (json!([]), "list", "route.repository_get"),
        (json!({"workflow_run":null}), "NoneType", "route.branch_get"),
        (json!({"workflow_run":1.5}), "float", "route.branch_get"),
        (json!({"workflow_run":1}), "int", "route.branch_get"),
        (json!({"workflow_run":false}), "bool", "route.branch_get"),
        (json!({"workflow_run":""}), "str", "route.branch_get"),
    ] {
        fs::write(root.join("event"), event.to_string()).unwrap();
        assert_eq!(
            report("event", true),
            json!({
                "class":"AttributeError", "message":format!("'{kind}' object has no attribute 'get'"),
                "frames":["plan.call","event.route",frame]
            })
        );
    }
    for (path, shown) in [
        ("a'b", "\"a'b\""),
        ("a'\"\\\t\n\r", "'a\\'\"\\\\\\t\\n\\r'"),
    ] {
        assert_eq!(
            report(path, false),
            json!({
                "class":"FileNotFoundError", "message":format!("[Errno 2] No such file or directory: {shown}"),
                "frames":["plan.read_event"]
            })
        );
    }
    assert_eq!(fs::read_to_string(root.join("calls")).unwrap(), "0");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn both_release_scripts_report_the_fixed_config_readers_command_and_exit() {
    use chrono_host_release::publication::{Commands, Reply};
    use chrono_host_release::verified_recipe::{template_plan, template_publish};
    use std::collections::BTreeMap;
    const SHA: &str = "0000000000000000000000000000000000000000";
    struct Rejected(usize);
    impl Commands for Rejected {
        fn body(&mut self, _: &Value) -> Result<String, String> {
            panic!("unexpected write")
        }
        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            self.0 += 1;
            assert_eq!(program, "gh");
            assert_eq!(
                args,
                [
                    "api",
                    &format!("repos/owner/repo/contents/.chrono-harness/release.json?ref={SHA}")
                ]
            );
            Ok(Reply {
                exit: 13,
                stdout: vec![],
            })
        }
    }
    let mut gh = Rejected(0);
    let repo = "owner/repo";
    let message = format!(
        "subprocess.CalledProcessError: Command '['gh', 'api', 'repos/owner/repo/contents/.chrono-harness/release.json?ref={SHA}']' returned non-zero exit status 13."
    );
    let event = json!({"repository":{"full_name":repo},"ref":"refs/heads/dev","inputs":{"preview":"v1.2.3-alpha.1"}});
    let plan = template_plan::host::Github { commands: &mut gh }.plan_script(
        repo,
        &event,
        "workflow_dispatch",
        SHA,
    );
    assert_eq!(plan.err().unwrap().to_string(), message);
    let env = template_publish::host::Env(BTreeMap::from([
        ("MODE".into(), "preview".into()),
        ("TAG".into(), "v1.2.3".into()),
        ("SOURCE_SHA".into(), SHA.into()),
    ]));
    let mut publisher = template_publish::host::Github {
        commands: &mut gh,
        repo,
    };
    assert_eq!(
        template_publish::host::publish_component(&mut publisher, &env)
            .unwrap_err()
            .to_string(),
        message
    );
    assert_eq!(gh.0, 2);

    // Matching the length alone must not allow either entry to query GitHub.
    let invalid = "g".repeat(40);
    let mut env = env;
    env.0.insert("SOURCE_SHA".into(), invalid.clone());
    assert_eq!(
        template_plan::host::Github { commands: &mut gh }
            .plan(repo, &event, "workflow_dispatch", &invalid)
            .unwrap_err(),
        "release config requires a commit SHA"
    );
    assert_eq!(
        template_publish::host::publish(
            &mut template_publish::host::Github {
                commands: &mut gh,
                repo
            },
            &env
        )
        .unwrap_err(),
        "release config requires a commit SHA"
    );
    assert_eq!(gh.0, 2);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_script_adapters_keep_environment_failure_type_streams_and_order() {
    let exe = std::env::var_os("CHRONO_HOST_RELEASE_TEST_EXE").unwrap();
    let directory = tempfile::tempdir().unwrap();
    let missing = directory.path().join("missing");
    let event = directory.path().join("event");
    fs::write(&event, "{}").unwrap();
    let invoke = |command: &str, variables: &[(&str, &str)]| {
        let mut cmd = std::process::Command::new(&exe);
        cmd.args([command, "--copier-cli"]);
        for key in [
            "GITHUB_REPOSITORY",
            "GITHUB_EVENT_PATH",
            "GITHUB_EVENT_NAME",
            "GITHUB_SHA",
            "GITHUB_OUTPUT",
            "MODE",
            "TAG",
            "SOURCE_SHA",
        ] {
            cmd.env_remove(key);
        }
        let out = cmd.envs(variables.iter().copied()).output().unwrap();
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
        String::from_utf8(out.stderr).unwrap()
    };
    for command in ["plan-template-release", "publish-template-release"] {
        assert_eq!(invoke(command, &[]), "KeyError: 'GITHUB_REPOSITORY'\n");
        let native = run_cli(directory.path(), command, &[], b"", &[]);
        assert_eq!(native.status.code(), Some(2));
        assert!(native.stdout.is_empty());
        assert_eq!(native.stderr, b"missing GITHUB_REPOSITORY\n");
    }
    for (command, site) in [
        ("plan-template-release", "plan.repository"),
        ("publish-template-release", "publish.repository"),
    ] {
        let destination = directory.path().join("diagnostic.json");
        fs::write(&destination, "old diagnostic").unwrap();
        let result = std::process::Command::new(&exe)
            .arg(command)
            .arg("--copier-diagnostic")
            .arg(&destination)
            .env_remove("GITHUB_REPOSITORY")
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
        let diagnostic: serde_json::Value =
            serde_json::from_slice(&fs::read(&destination).unwrap()).unwrap();
        assert_eq!(
            diagnostic,
            serde_json::json!({"class":"KeyError","message":"'GITHUB_REPOSITORY'","frames":[site]})
        );
    }
    let repo = ("GITHUB_REPOSITORY", "owner/repo");
    let path = ("GITHUB_EVENT_PATH", event.to_str().unwrap());
    assert_eq!(
        invoke("plan-template-release", &[repo]),
        "KeyError: 'GITHUB_EVENT_PATH'\n"
    );
    assert_eq!(
        invoke("plan-template-release", &[repo, path]),
        "KeyError: 'GITHUB_EVENT_NAME'\n"
    );
    assert_eq!(
        invoke(
            "plan-template-release",
            &[repo, ("GITHUB_EVENT_PATH", missing.to_str().unwrap())]
        ),
        format!(
            "FileNotFoundError: [Errno 2] No such file or directory: '{}'\n",
            missing.display()
        )
    );
    assert_eq!(
        invoke("publish-template-release", &[repo]),
        "KeyError: 'MODE'\n"
    );
    assert_eq!(
        invoke("publish-template-release", &[repo, ("MODE", "preview")]),
        "KeyError: 'TAG'\n"
    );
    assert_eq!(
        invoke(
            "publish-template-release",
            &[repo, ("MODE", "preview"), ("TAG", "v1.0.0")]
        ),
        "KeyError: 'SOURCE_SHA'\n"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn copier_failure_reports_the_python_class_and_reason_before_any_write() {
    use chrono_host_release::verified_recipe::component_cli::host::{CopierApi, Output};
    use chrono_host_release::verified_recipe::component_pin::host::{
        ComponentApi, Request, publish_component,
    };
    let sha = "1".repeat(40);
    let tag_ref = format!("repos/owner/repo/git/ref/tags/v1.0.0");
    let plan_path = format!("repos/owner/repo/contents/.chrono-harness/release.json?ref={sha}");
    let request = Request {
        repository: "owner/repo".into(),
        source: sha.clone(),
        tag: "v1.0.0".into(),
        binary: None,
        companion: None,
        refresh: false,
        action_template: "unused".into(),
    };
    let tagged = json!({"object":{"sha":sha,"type":"commit"}}).to_string();
    for (input, diagnostic, plan) in [
        (
            "",
            "json.decoder.JSONDecodeError: Expecting value: line 1 column 1 (char 0)",
            false,
        ),
        (
            "{bad",
            "json.decoder.JSONDecodeError: Expecting property name enclosed in double quotes: line 1 column 2 (char 1)",
            false,
        ),
        ("{}", "KeyError: 'object'", false),
        (
            r#"{"content":"a"}"#,
            "binascii.Error: Invalid base64-encoded string: number of data characters (1) cannot be 1 more than a multiple of 4",
            true,
        ),
        (
            r#"{"content":"/w=="}"#,
            "UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 0: invalid start byte",
            true,
        ),
        (
            r#"{"content":"eyJraW5kIjoiYmluYXJ5In0="}"#,
            "KeyError: 'binary'",
            true,
        ),
    ] {
        let mut refs = 0;
        let mut api = CopierApi(|args: &[String], body: Option<&Value>, patch: bool| {
            assert!(!patch && body.is_none());
            let reply = if refs == 0 {
                assert_eq!(args, ["api", &tag_ref]);
                refs += 1;
                if plan { &tagged } else { input }
            } else {
                assert_eq!(args, ["api", &plan_path]);
                refs += 1;
                input
            };
            Ok(Output {
                exit: 0,
                stdout: reply.as_bytes().to_vec(),
                stderr: vec![],
            })
        });
        assert_eq!(
            publish_component(&mut api, &request)
                .unwrap_err()
                .to_string(),
            diagnostic
        );
        assert_eq!(refs, if plan { 2 } else { 1 });
    }
    let mut api = CopierApi(|args: &[String], _: Option<&Value>, patch: bool| {
        assert!(!patch);
        assert_eq!(args, ["api", "repos/x/y"]);
        Ok(Output {
            exit: 1,
            stdout: vec![],
            stderr: b"gh: Not Found (HTTP 404)\n".to_vec(),
        })
    });
    assert_eq!(
        api.request("GET", "repos/x/y".into(), None, true).unwrap(),
        None
    );
    let failure = api.required("GET", "repos/x/y".into(), None).unwrap_err();
    assert_eq!(
        failure.to_string(),
        "RuntimeError: GitHub rejected repos/x/y: gh: Not Found (HTTP 404)"
    );
    assert_eq!(
        failure.diagnostic(),
        json!({"class":"RuntimeError","message":"GitHub rejected repos/x/y: gh: Not Found (HTTP 404)","frames":[]})
    );
    let mut api = CopierApi(|args: &[String], body: Option<&Value>, patch: bool| {
        assert!(patch && body.is_none());
        assert_eq!(
            args,
            [
                "api",
                "--method",
                "PATCH",
                "repos/x/y",
                "-f",
                "sha=abc",
                "-F",
                "force=false"
            ]
        );
        Ok(Output {
            exit: 7,
            stdout: vec![],
            stderr: vec![],
        })
    });
    assert_eq!(
        api.required(
            "PATCH",
            "repos/x/y".into(),
            Some(json!({"sha":"abc","force":false}))
        )
        .unwrap_err()
        .to_string(),
        "subprocess.CalledProcessError: Command '['gh', 'api', '--method', 'PATCH', 'repos/x/y', '-f', 'sha=abc', '-F', 'force=false']' returned non-zero exit status 7."
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn component_cli_preserves_the_publisher_streams_and_first_rejected_response() {
    const REPO: &str = "owner/tool";
    const SHA: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const TREE: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    const COMMIT: &str = "cccccccccccccccccccccccccccccccccccccccc";
    const TAG: &str = "v1.2.3";
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    mock(root, "gh");
    let replay = |calls: &[Value], args: &[&str], input: &[u8]| {
        fs::write(root.join("mock.json"), serde_json::to_vec(calls).unwrap()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let out = cli(root, "publish-component-action", args, input);
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls.len().to_string()
        );
        out
    };
    let copier = [
        "--copier-cli",
        "pin.py",
        "80",
        "--repository",
        REPO,
        "--source-sha",
        SHA,
        "--tag",
        TAG,
    ];
    let path = |tail: &str| format!("repos/{REPO}/{tail}");
    let read = |tail: &str, stdout: Value| json!({"program":"gh","args":["api",path(tail)],"stdout":stdout.to_string()});
    let tag = read(
        "git/ref/tags/v1.2.3",
        json!({"object":{"sha":SHA,"type":"commit"}}),
    );
    let required_absent = json!({"program":"gh","args":["api",path("git/ref/tags/v1.2.3")],"stdout":"","stderr":"gh: Not Found (HTTP 404)\n","exit":1});
    let out = replay(&[required_absent], &copier, b"");
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());
    assert_eq!(out.stderr, b"RuntimeError: GitHub rejected repos/owner/tool/git/ref/tags/v1.2.3: gh: Not Found (HTTP 404)\n");
    let contents = format!(".chrono-harness/release.json?ref={SHA}");
    let plan = |content: Value| read(&format!("contents/{contents}"), content);
    let encoded = encode_content(br#"{"kind":"binary","binary":"chrono-tool"}"#);
    for (document, message) in [
        (json!({"other":encoded}), "KeyError: 'content'"),
        (
            json!({"content":7,"other":encoded}),
            "TypeError: content must be a string",
        ),
        (
            json!({"content":"äTQ=="}),
            "ValueError: string argument should contain only ASCII characters",
        ),
        (
            json!({"content":"TQ="}),
            "binascii.Error: Incorrect padding",
        ),
        (
            json!({"content":"TQ!!=\n=garbage","other":encoded}),
            "json.decoder.JSONDecodeError: Expecting value: line 1 column 1 (char 0)",
        ),
    ] {
        let out = replay(&[tag.clone(), plan(document)], &copier, b"");
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
        assert_eq!(
            String::from_utf8(out.stderr).unwrap(),
            format!("{message}\n")
        );
    }
    let invalid_utf8 = json!({"program":"gh","args":["api",path("git/ref/tags/v1.2.3")],"stdout_bytes":[123,226,152],"stderr":"later response","exit":8});
    let out = replay(&[invalid_utf8], &copier, b"");
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());
    assert_eq!(out.stderr, b"UnicodeDecodeError: 'utf-8' codec can't decode bytes in position 1-2: unexpected end of data\n");
    let invalid_json = json!({"program":"gh","args":["api",path("git/ref/tags/v1.2.3")],"stdout":"[\n\"é\",!]","stderr":""});
    let out = replay(&[invalid_json], &copier, b"");
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());
    assert_eq!(
        out.stderr,
        b"json.decoder.JSONDecodeError: Expecting value: line 2 column 5 (char 6)\n"
    );

    let asset = |suffix: &str, digit: &str| {
        let name = format!("chrono-tool-{suffix}");
        json!({"name":name,"state":"uploaded","browser_download_url":format!("https://github.com/{REPO}/releases/download/{TAG}/{name}"),"digest":format!("sha256:{}",digit.repeat(64))})
    };
    let release = json!({"tag_name":TAG,"draft":false,"prerelease":false,"published_at":"2026-12-11T00:00:00Z","html_url":"https://github.com/owner/tool/releases/tag/v1.2.3","assets":[asset("linux-aarch64","e"),asset("macos-aarch64","d"),asset("linux-x86_64","c")]});
    let publish_plan = plan(json!({"content":encoded}));
    let mut wrong_release = release.clone();
    wrong_release["prerelease"] = json!(true);
    wrong_release.as_object_mut().unwrap().remove("html_url");
    let mut wrong_url = release.clone();
    wrong_url["html_url"] = json!("https://github.com/owner/other/releases/tag/v1.2.3");
    for rejected in [wrong_release, wrong_url] {
        let out = replay(
            &[
                tag.clone(),
                publish_plan.clone(),
                read("releases/tags/v1.2.3", rejected),
            ],
            &copier,
            b"",
        );
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
        assert_eq!(
            out.stderr,
            b"ValueError: expected the public stable release from the component repository\n"
        );
    }
    let mut companion_release = release.clone();
    for (suffix, digit) in [("linux-x86_64", "f"), ("macos-aarch64", "a")] {
        let mut row = asset(suffix, digit);
        for field in ["name", "browser_download_url"] {
            row[field] = json!(
                row[field]
                    .as_str()
                    .unwrap()
                    .replace("chrono-tool", "chrono-other")
            );
        }
        companion_release["assets"]
            .as_array_mut()
            .unwrap()
            .push(row);
    }
    let release = read("releases/tags/v1.2.3", release);
    let missing_action = replay(
        &[tag.clone(), publish_plan.clone(), release.clone()],
        &copier,
        b"",
    );
    assert_eq!(missing_action.status.code(), Some(1));
    assert!(missing_action.stdout.is_empty());
    assert_eq!(
        missing_action.stderr,
        b"FileNotFoundError: [Errno 2] No such file or directory: 'setup-component.yml'\n"
    );
    fs::write(
        root.join("setup-component.yml"),
        b"uses COMPONENT_NAME\r\n# kept\r",
    )
    .unwrap();
    let absent = json!({"program":"gh","args":["api",path("git/ref/heads/component-actions/stable")],"stdout":"","stderr":"gh: Not Found (HTTP 404)\n","exit":1});
    let post = |tail: &str, body: Value, stdout: Value| json!({"program":"gh","args":["api",path(tail),"--method","POST","--input","-"],"input":body,"stdout":stdout.to_string()});
    let mise = format!(
        concat!(
            "[tools.\"http:chrono-tool\"]\nversion = \"1.2.3\"\nbin = \"chrono-tool\"\n",
            "[tools.\"http:chrono-tool\".platforms]\n",
            "linux-x64 = {{ url = \"https://github.com/owner/tool/releases/download/v1.2.3/chrono-tool-linux-x86_64\", checksum = \"sha256:{}\" }}\n",
            "macos-arm64 = {{ url = \"https://github.com/owner/tool/releases/download/v1.2.3/chrono-tool-macos-aarch64\", checksum = \"sha256:{}\" }}\n",
            "linux-arm64 = {{ url = \"https://github.com/owner/tool/releases/download/v1.2.3/chrono-tool-linux-aarch64\", checksum = \"sha256:{}\" }}\n",
        ),
        "c".repeat(64),
        "d".repeat(64),
        "e".repeat(64),
    );
    let tree = json!({"tree":[
        {"path":"mise.toml","mode":"100644","type":"blob","content":mise},
        {"path":"action.yml","mode":"100644","type":"blob","content":"uses chrono-tool\n# kept\n"},
    ]});
    let calls = [
        tag.clone(),
        publish_plan,
        release,
        absent,
        post("git/trees", tree, json!({"sha":TREE,"id":"wrong tree"})),
        post(
            "git/commits",
            json!({"message":"Pin chrono-tool v1.2.3","tree":TREE,"parents":[]}),
            json!({"sha":COMMIT,"id":"wrong commit"}),
        ),
        post(
            "git/refs",
            json!({"ref":"refs/heads/component-actions/stable","sha":COMMIT}),
            json!({}),
        ),
    ];
    let out = replay(
        &calls,
        &copier,
        b"never pass this caller stdin to GET or POST",
    );
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(out.stdout, format!("{COMMIT}\n").as_bytes());
    assert!(out.stderr.is_empty());
    let mut partial_calls = calls.clone();
    partial_calls[2] = read("releases/tags/v1.2.3", companion_release);
    let first_tool = mise
        .lines()
        .filter(|line| !line.starts_with("linux-arm64"))
        .collect::<Vec<_>>()
        .join("\n");
    let second_tool = format!(
        concat!(
            "[tools.\"http:chrono-other\"]\nversion = \"1.2.3\"\nbin = \"chrono-other\"\n",
            "[tools.\"http:chrono-other\".platforms]\n",
            "linux-x64 = {{ url = \"https://github.com/owner/tool/releases/download/v1.2.3/chrono-other-linux-x86_64\", checksum = \"sha256:{}\" }}\n",
            "macos-arm64 = {{ url = \"https://github.com/owner/tool/releases/download/v1.2.3/chrono-other-macos-aarch64\", checksum = \"sha256:{}\" }}\n",
        ),
        "f".repeat(64),
        "a".repeat(64),
    );
    partial_calls[4]["input"]["tree"][0]["content"] =
        json!(format!("{first_tool}\n\n{second_tool}"));
    let companion = [copier.as_slice(), &["--companion", "chrono-other"]].concat();
    let out = replay(&partial_calls, &companion, b"");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(out.stdout, format!("{COMMIT}\n").as_bytes());
    assert!(out.stderr.is_empty());
    let parent = "dddddddddddddddddddddddddddddddddddddddd";
    let prior_recipe = mise.replace("1.2.3", "1.2.2");
    let mut update = calls[..3].to_vec();
    update.push(read(
        "git/ref/heads/component-actions/stable",
        json!({"object":{"sha":parent}}),
    ));
    update.push(read(
        &format!("contents/mise.toml?ref={parent}"),
        json!({"content":encode_content(prior_recipe.as_bytes())}),
    ));
    update.push(calls[4].clone());
    let mut commit = calls[5].clone();
    commit["input"]["parents"] = json!([parent]);
    update.push(commit);
    update.push(json!({"program":"gh","args":["api","--method","PATCH",path("git/refs/heads/component-actions/stable"),"-f",format!("sha={COMMIT}"),"-F","force=false"],"raw_stdin":"original patch stdin","stdout":"suppressed patch output\n","stderr":"original patch diagnostic\n"}));
    let out = replay(&update, &copier, b"original patch stdin");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(out.stdout, format!("{COMMIT}\n").as_bytes());
    assert_eq!(out.stderr, b"original patch diagnostic\n");
    update.last_mut().unwrap()["exit"] = json!(7);
    let out = replay(&update, &copier, b"original patch stdin");
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());
    assert_eq!(
        String::from_utf8(out.stderr).unwrap(),
        format!(
            "original patch diagnostic\nsubprocess.CalledProcessError: Command '['gh', 'api', '--method', 'PATCH', 'repos/owner/tool/git/refs/heads/component-actions/stable', '-f', 'sha={COMMIT}', '-F', 'force=false']' returned non-zero exit status 7.\n"
        )
    );
    for (reply, error) in [
        (json!({"id":TREE}), "KeyError: 'sha'"),
        (
            json!({"sha":2,"id":TREE}),
            "TypeError: sha must be a string",
        ),
    ] {
        let mut broken = calls[..5].to_vec();
        broken[4]["stdout"] = json!(reply.to_string());
        let out = replay(&broken, &copier, b"");
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
        assert_eq!(out.stderr, format!("{error}\n").as_bytes());
    }
    let absent_native = json!({"program":"gh","args":["api","--method","GET",path("git/ref/heads/component-actions/stable")],"stdout":"{\"status\":\"404\",\"message\":\"Not Found\"}","exit":1});
    let native_tag = json!({"program":"gh","args":["api","--method","GET",path("git/ref/tags/v1.2.3")],"stdout":tag["stdout"]});
    let old = "f".repeat(40);
    let mut vars = [
        ("GITHUB_REPOSITORY", REPO),
        ("TAG", TAG),
        ("GITHUB_EVENT_NAME", "push"),
        ("GITHUB_SHA", old.as_str()),
        ("BINARY", "chrono-tool"),
    ];
    let run_workflow = |args: &[&str], vars: &[(&str, &str)], calls: &[Value]| {
        fs::write(root.join("mock.json"), serde_json::to_vec(calls).unwrap()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let out = run_cli(root, "publish-component-action", args, b"", vars);
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls.len().to_string()
        );
        out
    };
    let workflow = ["--workflow", "setup-component.yml", "--refresh-on-dispatch"];
    let out = run_workflow(
        &["--workflow", "setup-component.yml", "--misspelled"],
        &vars,
        &[],
    );
    assert_eq!(out.status.code(), Some(2));
    assert!(out.stdout.is_empty());
    assert_eq!(
        out.stderr,
        b"expected --workflow ACTION_TEMPLATE [--refresh-on-dispatch]\n"
    );
    let out = run_workflow(&workflow, &vars, &[native_tag.clone()]);
    assert_eq!(out.status.code(), Some(2));
    assert!(out.stdout.is_empty());
    assert_eq!(out.stderr, b"release tag differs from the push source\n");
    vars[3].1 = SHA;
    let mut native_calls = vec![native_tag.clone(), native_tag];
    let mut release = calls[2].clone();
    release["args"] = json!(["api", "--method", "GET", path("releases/tags/v1.2.3")]);
    native_calls.extend([release, absent_native]);
    for (index, tail) in ["git/trees", "git/commits", "git/refs"].iter().enumerate() {
        let mut call = calls[4 + index].clone();
        call["args"] = json!(["api", "--method", "POST", path(tail), "--input", "<input>"]);
        native_calls.push(call);
    }
    let out = run_workflow(&workflow, &vars, &native_calls);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(out.stdout, format!("{COMMIT}\n").as_bytes());
    assert!(out.stderr.is_empty());
    let explicit = [
        "--repository",
        REPO,
        "--source-sha",
        SHA,
        "--tag",
        TAG,
        "--binary",
        "chrono-tool",
        "--action-template",
        "setup-component.yml",
    ];
    let out = replay(&native_calls[1..], &explicit, b"");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(out.stdout, format!("{COMMIT}\n").as_bytes());
    assert!(out.stderr.is_empty());
    let scratch = tempfile::tempdir().unwrap();
    let mut blocked = native_calls[1..4].to_vec();
    blocked.last_mut().unwrap()["block_request_file"] = json!(true);
    fs::write(
        root.join("mock.json"),
        serde_json::to_vec(&blocked).unwrap(),
    )
    .unwrap();
    fs::write(root.join("calls"), "0").unwrap();
    let out = run_cli(
        root,
        "publish-component-action",
        &explicit,
        b"",
        &[("TMPDIR", scratch.path().to_str().unwrap())],
    );
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(out.stdout.is_empty());
    assert_eq!(
        out.stderr,
        format!(
            "E_RELEASE_PUBLICATION: {}\n",
            std::io::Error::from_raw_os_error(21)
        )
        .as_bytes()
    );
    assert_eq!(fs::read(root.join("calls")).unwrap(), b"3");
    for (args, diagnostic) in [
        (
            &["--repository", REPO, "--repository"][..],
            "expected value for --repository",
        ),
        (
            &["--repository", REPO, "--repository", "other/repo"][..],
            "duplicate option: --repository",
        ),
        (
            &["--refresh-action", "--refresh-action"][..],
            "unexpected component publisher argument: --refresh-action",
        ),
        (
            &["--source-sha", SHA, "--tag", TAG][..],
            "missing --repository",
        ),
    ] {
        let out = replay(&[], args, b"");
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
        assert_eq!(out.stderr, format!("{diagnostic}\n").as_bytes());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn component_copier_help_and_usage_keep_the_narrow_cli_layout() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    mock(root, "gh");
    fs::write(root.join("mock.json"), "[]").unwrap();
    fs::write(root.join("calls"), "0").unwrap();
    let help = cli(
        root,
        "publish-component-action",
        &["--copier-cli", "bin/pin.py", "27", "--help"],
        b"",
    );
    assert_eq!(help.status.code(), Some(0));
    assert!(help.stderr.is_empty());
    let usage = concat!(
        "usage: pin.py [-h]\n",
        "              --repository REPOSITORY\n",
        "              --source-sha SOURCE_SHA\n",
        "              --tag TAG\n",
        "              [--binary BINARY]\n",
        "              [--companion COMPANION]\n",
        "              [--refresh-action]",
    );
    let text = String::from_utf8(help.stdout).unwrap();
    assert!(text.starts_with(&format!("{usage}\n\nPublish a fixed mise\nrecipe in the component's\nown repository.\n\noptions:\n")), "{text}");
    let failure = cli(
        root,
        "publish-component-action",
        &["--copier-cli", "bin/pin.py", "27", "--help=a'\"\\\n"],
        b"",
    );
    assert_eq!(failure.status.code(), Some(2));
    assert!(failure.stdout.is_empty());
    assert_eq!(failure.stderr, format!("{usage}\npin.py: error: argument -h/--help: ignored explicit argument 'a\\'\"\\\\\\n'\n").as_bytes());
    assert_eq!(fs::read(root.join("calls")).unwrap(), b"0");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn copier_publisher_accepts_the_existing_recovery_command() {
    use chrono_host_release::verified_recipe::component_cli::host::parse;
    use std::path::Path;
    let file = Path::new("checkout with spaces/.github/release/publish_pin.py");
    let parse_words = |text: &str| {
        parse(
            file,
            &text
                .split_whitespace()
                .map(str::to_string)
                .collect::<Vec<_>>(),
        )
    };
    assert!(parse_words("--help").unwrap().is_none());
    for tag in ["值=a", "", "=v1"] {
        let args = [
            "--repository=x".to_string(),
            "--source-sha=y".to_string(),
            format!("--tag={tag}"),
        ];
        assert_eq!(parse(file, &args).unwrap().unwrap().tag, tag);
    }
    assert!(parse_words("--bogus --help --r").unwrap().is_none());
    let dir = tempfile::tempdir().unwrap();
    let out = cli(
        dir.path(),
        "publish-component-action",
        &[
            "--copier-cli",
            "publish_pin.py",
            "240",
            "--repo=x",
            "--source=y",
            "--tag=z",
            "--",
            "--help",
        ],
        b"",
    );
    assert_eq!(out.status.code(), Some(2));
    assert!(out.stdout.is_empty());
    assert_eq!(
        out.stderr,
        concat!(
            "usage: publish_pin.py [-h] --repository REPOSITORY --source-sha SOURCE_SHA --tag TAG ",
            "[--binary BINARY] [--companion COMPANION] [--refresh-action]\n",
            "publish_pin.py: error: unrecognized arguments: -- --help\n"
        )
        .as_bytes()
    );
    for value in ["-1", "-.5", "-0.25", "-", "-with space", "--odd name"] {
        let args = ["--repo=x", "--source=y", "--tag", value].map(str::to_owned);
        assert_eq!(parse(file, &args).unwrap().unwrap().tag, value);
    }
    for value in [
        "-1.",
        "-1.2.3",
        "-.",
        "-1e3",
        "-has space",
        "--unknown",
        "--r",
        "--",
    ] {
        let args = ["--tag", value].map(str::to_owned);
        assert_eq!(
            parse(file, &args).err().unwrap(),
            "argument --tag: expected one argument"
        );
    }
    let parsed = parse_words("--repo=old --repos owner/product --source=x --tag=v1.2.3 --b chrono-main --c chrono-other --refresh-a").unwrap().unwrap();
    assert_eq!(parsed.repository, "owner/product");
    assert_eq!(parsed.source, "x");
    assert_eq!(parsed.tag, "v1.2.3");
    assert_eq!(parsed.binary.as_deref(), Some("chrono-main"));
    assert_eq!(parsed.companion.as_deref(), Some("chrono-other"));
    assert!(parsed.refresh);
    assert_eq!(
        parsed.action_template,
        file.with_file_name("setup-component.yml")
    );
    for (input, expected) in [
        ("--tag --help", "argument --tag: expected one argument"),
        ("--tag --r", "argument --tag: expected one argument"),
        (
            "--help=",
            "argument -h/--help: ignored explicit argument ''",
        ),
        (
            "",
            "the following arguments are required: --repository, --source-sha, --tag",
        ),
        (
            "--repo=x --bogus",
            "the following arguments are required: --source-sha, --tag",
        ),
        (
            "--r",
            "ambiguous option: --r could match --repository, --refresh-action",
        ),
        (
            "--binary --tag=v",
            "argument --binary: expected one argument",
        ),
        (
            "--refresh-action=yes",
            "argument --refresh-action: ignored explicit argument 'yes'",
        ),
        (
            "-h--foo",
            "argument -h/--help: ignored explicit argument '--foo'",
        ),
        (
            "-hhh-x",
            "argument -h/--help: ignored explicit argument '-x'",
        ),
        (
            "--help=it's",
            "argument -h/--help: ignored explicit argument \"it's\"",
        ),
        (
            "--repo=x --source=y --tag=z extra --unknown",
            "unrecognized arguments: extra --unknown",
        ),
    ] {
        assert_eq!(parse_words(input).err().unwrap(), expected);
    }
}

#[cfg(not(verus_keep_ghost))]
mod injected_roadmap {
    use super::*;
    use chrono_host_release::verified_recipe::roadmap::client::run;

    fn exchange(lines: Vec<Value>) -> (Result<i32, String>, Vec<Value>) {
        let input = lines
            .into_iter()
            .map(|line| format!("{line}\n"))
            .collect::<String>();
        let mut output = Vec::new();
        let result = run(input.as_bytes(), &mut output, false);
        let frames = serde_json::Deserializer::from_slice(&output)
            .into_iter()
            .collect::<Result<Vec<Value>, _>>()
            .unwrap();
        (result, frames)
    }

    #[test]
    fn roadmap_client_keeps_each_response_line_and_the_first_wire_error() {
        let root = tempfile::tempdir().unwrap();
        let start = r#"{"operation":"sync-roadmap","repo":{"owner":"a","repo":"b"},"plan":null}"#;
        let request = b"{\"method\":\"listReleases\",\"namespace\":\"repos\",\"paginate\":true,\"params\":{\"owner\":\"a\",\"per_page\":100,\"repo\":\"b\"}}\n";
        for (suffix, stderr) in [
            ("", "roadmap client closed the response stream\n"),
            ("\n", "EOF while parsing a value at line 2 column 0\n"),
            ("!\n", "expected value at line 1 column 1\n"),
        ] {
            let input = format!("{start}\n{suffix}");
            let out = run_cli(root.path(), "roadmap-client-v1", &[], input.as_bytes(), &[]);
            assert_eq!(out.status.code(), Some(2), "{out:?}");
            assert_eq!(out.stdout, request);
            assert_eq!(out.stderr, stderr.as_bytes());
        }
        let input = format!("{start}\n{{\"data\":[]}}\n{{\"data\":[]}}\n{{\"data\":[]}}");
        let out = run_cli(root.path(), "roadmap-client-v1", &[], input.as_bytes(), &[]);
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        assert!(out.stderr.is_empty());
        assert_eq!(out.stdout, [
            &request[..],
            b"{\"method\":\"listMilestones\",\"namespace\":\"issues\",\"paginate\":true,\"params\":{\"owner\":\"a\",\"per_page\":100,\"repo\":\"b\",\"state\":\"all\"},\"result_ref\":\"milestones\"}\n",
            b"{\"method\":\"listForRepo\",\"namespace\":\"issues\",\"paginate\":true,\"params\":{\"milestone\":\"none\",\"owner\":\"a\",\"per_page\":100,\"repo\":\"b\",\"state\":\"open\"}}\n",
            b"{\"done\":true}\n",
        ].concat());
    }

    #[test]
    fn roadmap_client_preserves_the_decision_error_when_reporting_fails() {
        use std::io::{self, Write};
        struct RejectWrite;
        impl Write for RejectWrite {
            fn write(&mut self, _: &[u8]) -> io::Result<usize> {
                Err(io::Error::other("diagnostic writer failed"))
            }
            fn flush(&mut self) -> io::Result<()> {
                panic!("flush after write failure")
            }
        }
        let input = b"{\"operation\":\"sync-roadmap\",\"plan\":{\"version\":\"bad\"}}\n";
        let normal = run(&input[..], Vec::new(), false).unwrap_err();
        assert!(normal.contains("Expected version"), "{normal}");
        assert_eq!(run(&input[..], RejectWrite, false).unwrap_err(), normal);
    }

    #[test]
    fn roadmap_cli_attributes_version_and_link_errors_before_issues() {
        let root = tempfile::tempdir().unwrap();
        let start = json!({"operation":"sync-roadmap","plan":{
            "version":"1.0.0","kind":"copier","version_policy":"next_patch"
        }});
        for (with_flag, field, command) in [
            (false, "prerelease", "template-latest-stable-v1"),
            (true, "html_url", "roadmap-v1"),
        ] {
            let mut release =
                json!({"tag_name":"v1.0.0","draft":false,"published_at":"2025-01-01"});
            if with_flag {
                release["prerelease"] = json!(false);
            }
            let rows = json!({"data":[release]});
            let milestones = json!({"data":[]});
            let input = format!("{start}\n{rows}\n{milestones}\n");
            let out = run_cli(root.path(), "roadmap-client-v1", &[], input.as_bytes(), &[]);
            assert_eq!(out.status.code(), Some(2), "{out:?}");
            assert_eq!(
                String::from_utf8(out.stderr).unwrap(),
                format!("missing field `{field}`\n")
            );
            let frames: Vec<Value> = serde_json::Deserializer::from_slice(&out.stdout)
                .into_iter()
                .collect::<Result<_, _>>()
                .unwrap();
            assert_eq!(frames.len(), 3, "{frames:?}");
            assert_eq!(frames[0]["method"], "listReleases");
            assert_eq!(frames[1]["method"], "listMilestones");
            assert_eq!(
                frames[2],
                json!({"failed_command":command,"error":{
                    "message":format!("Command failed: chrono-host-release {command}"),
                    "status":2,"signal":null,"output":[null,"",null],"stdout":"","stderr":null
                }})
            );
        }
    }

    #[test]
    fn rolling_assigns_then_ensures_and_refreshes_including_new_milestones() {
        let release = |tag: &str, preview: bool| {
            json!({
                "tag_name":tag,"published_at":"2026-12-15","draft":false,
                "prerelease":preview,"html_url":format!("https://example/{tag}")
            })
        };
        let block = |label: &str, tag: &str| {
            format!(
                "<!-- chrono-harness release -->\n{label} [{tag}](https://example/{tag})\n<!-- /chrono-harness release -->"
            )
        };
        for assign in [true, false] {
            let issues = if assign {
                json!([{"number":51,"state":"open"},{"number":52,"state":"open","pull_request":{}},
                    {"number":53,"state":"open","milestone":{}},{"number":54,"state":"closed"},
                    {"number":55,"state":"open"}])
            } else {
                json!([])
            };
            let mut replies = vec![
                json!({"operation":"sync-roadmap","event_tag":"v1.2.9",
                    "plan":{"version":"1.0.0","kind":"copier","version_policy":"next_patch"}}),
                json!({"data":[release("v1.1.0",false),release("v1.2.10-beta",true),release("v1.2.9",false)]}),
                json!({"data":[{"title":"unmanaged"},{"title":"v1.1.0","number":10}]}),
                json!({"data":issues}),
            ];
            let mut steps = vec![(
                "createMilestone",
                json!({"title":"v1.2.10"}),
                json!({"number":20,"title":"v1.2.10"}),
            )];
            if assign {
                for issue in [51, 55] {
                    steps.push((
                        "update",
                        json!({"issue_number":issue,"milestone":20}),
                        json!({}),
                    ));
                }
            }
            steps.extend([
                ("createMilestone",json!({"title":"v1.2.9"}),json!({"number":30,"title":"v1.2.9"})),
                ("getMilestone",json!({"milestone_number":10}),
                    json!({"number":10,"state":"closed","open_issues":0,"description":block("正式版","v1.1.0")})),
                ("getMilestone",json!({"milestone_number":20}),
                    json!({"number":20,"state":"closed","open_issues":0,"description":"note"})),
                ("updateMilestone",json!({"milestone_number":20,"state":"open",
                    "description":format!("note\n\n{}",block("测试版","v1.2.10-beta"))}),json!({})),
                ("getMilestone",json!({"milestone_number":30}),
                    json!({"number":30,"state":"closed","open_issues":2})),
                ("updateMilestone",json!({"milestone_number":30,"state":"open",
                    "description":block("正式版","v1.2.9")}),json!({})),
            ]);
            for (_, _, data) in &steps {
                replies.push(json!({"data":data}));
            }
            let (result, frames) = exchange(replies.clone());
            assert_eq!(result, Ok(0), "{frames:?}");
            assert_eq!(frames.len(), steps.len() + 4);
            assert_eq!(frames.last(), Some(&json!({"done":true})));
            for (i, (method, params, _)) in steps.iter().enumerate() {
                let mut expected =
                    json!({"namespace":"issues","method":method,"params":params,"paginate":false});
                if *method == "createMilestone" {
                    expected["append_result_to"] = json!("milestones");
                }
                assert_eq!(frames[3 + i], expected);
                let mut failed = replies[..4 + i].to_vec();
                failed.push(json!({"error":{"status":403}}));
                let (exit, stopped) = exchange(failed);
                assert_eq!(exit, Ok(2));
                assert_eq!(&stopped[..4 + i], &frames[..4 + i]);
                assert_eq!(&stopped[4 + i..], &[json!({"rejected":true})]);
            }
        }
    }

    #[test]
    fn roadmap_rejections_stop_at_the_failed_list_or_first_assignment() {
        let mut replies = vec![json!({"operation":"sync-roadmap","plan":null})];
        let steps = [
            ("listReleases", json!([])),
            ("listMilestones", json!([])),
            (
                "listForRepo",
                json!([{"number":31,"state":"open"},{"number":32,"state":"open"}]),
            ),
            ("createMilestone", json!({"title":"Backlog","number":9})),
            ("update", json!({})),
        ];
        for (i, (_, data)) in steps.iter().enumerate() {
            replies.push(json!({"error":{"status":403}}));
            let (result, frames) = exchange(replies.clone());
            assert_eq!(result, Ok(2));
            assert_eq!(frames.len(), i + 2);
            assert_eq!(frames.last(), Some(&json!({"rejected":true})));
            for (request, (method, _)) in frames.iter().zip(&steps[..=i]) {
                assert_eq!(request["method"], *method);
            }
            if i == 4 {
                assert_eq!(
                    frames[i]["params"],
                    json!({"issue_number":31,"milestone":9})
                );
            }
            *replies.last_mut().unwrap() = json!({"data":data});
        }
    }

    #[test]
    fn reads_all_original_lists_with_caller_parameters_and_large_title_only_results() {
        let milestones: Vec<_> = (0..100)
            .map(|i| json!({"title":format!("v1.0.{i}")}))
            .collect();
        let (result, frames) = exchange(vec![
            json!({"operation":"sync-roadmap","repo":{},"plan":null}),
            json!({"data":[]}),
            json!({"data":milestones}),
            json!({"data":[]}),
        ]);
        assert_eq!(result, Ok(0));
        assert_eq!(
            frames,
            vec![
                json!({"namespace":"repos","method":"listReleases","params":{"per_page":100},"paginate":true}),
                json!({"namespace":"issues","method":"listMilestones","params":{"state":"all","per_page":100},"paginate":true,"result_ref":"milestones"}),
                json!({"namespace":"issues","method":"listForRepo","params":{"state":"open","milestone":"none","per_page":100},"paginate":true}),
                json!({"done":true}),
            ]
        );
        let (result, frames) = exchange(vec![
            json!({"operation":"sync-roadmap","plan":{"version":"bad"}}),
        ]);
        assert!(result.unwrap_err().contains("Expected version"));
        assert_eq!(
            frames,
            [
                json!({"failed_command":"roadmap-v1","error":{"message":"Command failed: chrono-host-release roadmap-v1","status":2,"signal":null,"output":[null,"",null],"stdout":"","stderr":null}})
            ]
        );
    }

    #[test]
    fn creation_requests_append_the_original_object_to_the_callers_list() {
        let (result, frames) = exchange(vec![
            json!({"operation":"sync-roadmap","plan":{"version":"1.0.0"}}),
            json!({"data":[]}),
            json!({"data":[]}),
            json!({"data":[]}),
            json!({"data":{"number":4,"title":"v1.0.0"}}),
        ]);
        assert_eq!(result, Ok(0));
        assert_eq!(
            frames
                .iter()
                .filter(|frame| frame.get("result_ref").is_some())
                .count(),
            1
        );
        assert_eq!(
            frames
                .iter()
                .filter(|frame| frame.get("append_result_to").is_some())
                .count(),
            1
        );
        assert_eq!(frames[1]["result_ref"], "milestones");
        assert_eq!(
            frames[3],
            json!({"namespace":"issues","method":"createMilestone","paginate":false,"params":{"title":"v1.0.0"},"append_result_to":"milestones"})
        );
    }

    #[test]
    fn invalid_rolling_release_reports_the_original_version_command() {
        let start = json!({"operation":"sync-roadmap","repo":{},"plan":{"version":"1.0.0","kind":"copier","version_policy":"next_patch"}});
        let (result, frames) = exchange(vec![
            start,
            json!({"data":[{"tag_name":"v1.0.0","draft":false,"published_at":"2025-01-01"}]}),
            json!({"data":[]}),
        ]);
        assert!(result.unwrap_err().contains("missing field `prerelease`"));
        assert_eq!(frames.len(), 3);
        assert_eq!(frames[0]["method"], "listReleases");
        assert_eq!(frames[1]["method"], "listMilestones");
        assert_eq!(
            frames[2],
            json!({"failed_command":"template-latest-stable-v1","error":{"message":"Command failed: chrono-host-release template-latest-stable-v1","status":2,"signal":null,"output":[null,"",null],"stdout":"","stderr":null}})
        );
    }

    #[test]
    fn caller_label_race_recovers_and_create_issue_rejection_stops_the_driver() {
        let first =
            json!({"operation":"sync-release-issue","repo":{"owner":"a","repo":"b"},"run_id":123});
        let run = json!({"data":{"status":"completed","conclusion":"failure","name":"Publish","run_number":7,"run_attempt":1,"html_url":"https://example/run","head_sha":"abc"}});
        let (result, frames) = exchange(vec![
            first,
            run,
            json!({"data":[]}),
            json!({"error":{"status":404}}),
            json!({"error":{"status":422}}),
            json!({"data":null}),
            json!({"error":{"status":null}}),
        ]);
        assert_eq!(result, Ok(2));
        let methods: Vec<_> = frames
            .iter()
            .filter_map(|row| row["method"].as_str())
            .collect();
        assert_eq!(
            methods,
            [
                "getWorkflowRun",
                "listForRepo",
                "getLabel",
                "createLabel",
                "getLabel",
                "create"
            ]
        );
        assert_eq!(
            frames[0]["params"],
            json!({"owner":"a","repo":"b","run_id":123})
        );
        assert_eq!(
            frames[1]["params"],
            json!({"owner":"a","repo":"b","labels":"release-failure","state":"all","per_page":100})
        );
        assert_eq!(frames[5]["params"]["title"], "发行失败 · Publish #7");
        assert_eq!(frames.last(), Some(&json!({"rejected":true})));
    }

    #[test]
    fn recovery_uses_latest_attempt_and_propagates_the_update_rejection() {
        let (result, frames) = exchange(vec![
            json!({"operation":"sync-release-issue","repo":{"owner":"a","repo":"b"},"run_id":123}),
            json!({"data":{"status":"completed","conclusion":"success","run_attempt":2,"html_url":"https://example/run"}}),
            json!({"data":[{"number":17,"state":"open","user":{"login":"github-actions[bot]"},"body":"<!-- chrono-harness release-run 123 -->\noriginal"}]}),
            json!({"error":{"status":403}}),
        ]);
        assert_eq!(result, Ok(2));
        assert_eq!(frames.len(), 4);
        assert_eq!(frames[2]["method"], "update");
        assert_eq!(frames[2]["params"]["issue_number"], 17);
        assert_eq!(frames[2]["params"]["state"], "closed");
        assert!(
            frames[2]["params"]["body"]
                .as_str()
                .unwrap()
                .contains("https://example/run/attempts/2")
        );
        assert_eq!(frames[3], json!({"rejected":true}));
    }
}

#[test]
fn self_release_requires_the_independent_probe_and_publishes_in_manifest_order() {
    use chrono_host_release::verified_recipe::template_build::host::{
        publish_self_release, stage_self_binary,
    };
    let temp = tempfile::tempdir().unwrap();
    let work = temp.path();
    let target = work.join("target");
    let release = target.join("release");
    fs::create_dir_all(&release).unwrap();
    let binary = release.join("chrono-host-release");
    fs::write(&binary, b"fixture").unwrap();
    let mut probe = |program: &Path, out: &Path, err: &Path| {
        assert_eq!(program, binary);
        assert_eq!(out, work.join("out"));
        assert_eq!(err, work.join("error"));
        Ok(2)
    };
    let mut observer = |program: &str, args: &[&str], capture: bool| {
        assert_eq!(program, "cargo");
        assert!(!capture);
        assert_eq!(
            &args[..9],
            &[
                "run",
                "--locked",
                "--quiet",
                "--manifest-path",
                "crates/host-release-tests/Cargo.toml",
                "--example",
                "release_observation",
                "--",
                "2"
            ]
        );
        assert_eq!(Path::new(args[9]), work.join("error"));
        Ok((0, Vec::new()))
    };
    assert_eq!(
        stage_self_binary(
            "linux-x86_64",
            &target,
            work,
            &mut probe,
            &mut |_, _, _| Ok((9, vec![]))
        )
        .unwrap(),
        9
    );
    assert!(!work.join("dist").exists());
    assert!(
        stage_self_binary(
            "../wrong",
            &target,
            work,
            &mut |_, _, _| panic!(),
            &mut observer
        )
        .is_err()
    );
    assert_eq!(
        stage_self_binary("linux-x86_64", &target, work, &mut probe, &mut observer).unwrap(),
        0
    );
    let dist = work.join("dist");
    let linux = "chrono-host-release-linux-x86_64";
    let macos = "chrono-host-release-macos-aarch64";
    let arm = "chrono-host-release-linux-aarch64";
    assert_eq!(fs::read(dist.join(linux)).unwrap(), b"fixture");
    assert!(
        publish_self_release(
            "org/repo",
            "v1.0.0",
            "false",
            &dist,
            &mut |_, _, _| panic!()
        )
        .is_err()
    );
    for name in [macos, arm] {
        fs::write(dist.join(name), b"fixture").unwrap();
    }
    let digest = "f16d05ec6b29248d2c61adb1e9263f78e4f7bace1b955014a2d17872cfe4064d";
    for preview in ["true", "false"] {
        let code = publish_self_release(
            "org/repo",
            "v1.0.0",
            preview,
            &dist,
            &mut |program, args, capture| {
                assert!(!capture);
                assert_eq!(program, "gh");
                assert_eq!(
                    args,
                    [
                        "release",
                        "create",
                        "v1.0.0",
                        "--repo",
                        "org/repo",
                        "--verify-tag",
                        "--title",
                        "v1.0.0",
                        "--generate-notes",
                        &format!("--prerelease={preview}"),
                        macos,
                        linux,
                        arm,
                        "SHA256SUMS"
                    ]
                );
                Ok((19, vec![]))
            },
        )
        .unwrap();
        assert_eq!(code, 19);
        assert_eq!(
            fs::read_to_string(dist.join("SHA256SUMS")).unwrap(),
            format!("{digest}  {macos}\n{digest}  {linux}\n{digest}  {arm}\n")
        );
    }
    assert!(
        publish_self_release(
            "org/repo",
            "v1.0.0",
            "invalid",
            &dist,
            &mut |_, _, _| panic!()
        )
        .is_err()
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn self_release_probe_truncates_stdout_before_failing_to_open_stderr() {
    let temp = tempfile::tempdir().unwrap();
    let work = temp.path();
    let target = work.join("target");
    fs::create_dir_all(target.join("release")).unwrap();
    mock(work, "target/release/chrono-host-release");
    replies(
        work,
        &[(
            &[],
            json!({"program":"chrono-host-release","stdout":"probe ran\n",
                "stderr":"probe diagnostic\n","exit":2}),
        )],
    );
    let stdout = work.join("out");
    let stderr = work.join("error");
    fs::write(&stdout, b"old stdout\n").unwrap();
    fs::create_dir(&stderr).unwrap();
    let out = run_cli(
        work,
        "stage-self-release",
        &[],
        b"",
        &[
            ("PLATFORM", "linux-x86_64"),
            ("CARGO_TARGET_DIR", target.to_str().unwrap()),
            ("RUNNER_TEMP", work.to_str().unwrap()),
        ],
    );
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(out.stdout.is_empty());
    let error = std::io::Error::from_raw_os_error(21);
    assert_eq!(out.stderr, format!("{error}\n").as_bytes());
    assert_eq!(fs::read(&stdout).unwrap(), b"");
    assert!(stderr.is_dir());
    assert!(!work.join("dist").exists());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn self_release_cli_reads_only_the_selected_environment_and_dispatches() {
    let temp = tempfile::tempdir().unwrap();
    let work = temp.path();
    let target = work.join("target");
    fs::create_dir_all(target.join("release")).unwrap();
    mock(work, "target/release/chrono-host-release");
    mock(work, "cargo");
    mock(work, "gh");
    let stage = [
        ("PLATFORM", "linux-x86_64"),
        ("CARGO_TARGET_DIR", target.to_str().unwrap()),
        ("RUNNER_TEMP", work.to_str().unwrap()),
    ];
    let publish = [
        ("GITHUB_REPOSITORY", "org/project"),
        ("GITHUB_REF_NAME", "v2"),
        ("PRERELEASE", "true"),
    ];
    let stdout = work.join("out");
    let stderr = work.join("error");
    let manifest = work.join("SHA256SUMS");
    fs::write(&stdout, b"old stdout\n").unwrap();
    fs::write(&stderr, b"old stderr\n").unwrap();
    fs::write(&manifest, b"old manifest\n").unwrap();
    replies(work, &[]);
    for (operation, vars) in [
        ("stage-self-release", stage),
        ("publish-self-release", publish),
    ] {
        for (i, (missing, _)) in vars.iter().enumerate() {
            let out = run_cli(work, operation, &[], b"", &vars[..i]);
            assert_eq!(out.status.code(), Some(1), "{out:?}");
            assert!(out.stdout.is_empty());
            assert_eq!(
                out.stderr,
                format!("{missing}: environment variable not found\n").as_bytes()
            );
            assert_eq!(fs::read(&stdout).unwrap(), b"old stdout\n");
            assert_eq!(fs::read(&stderr).unwrap(), b"old stderr\n");
            assert_eq!(fs::read(&manifest).unwrap(), b"old manifest\n");
            assert!(!work.join("dist").exists());
        }
    }

    replies(
        work,
        &[
            (
                &[],
                json!({"program":"chrono-host-release","stdout":"probe output\n",
                    "stderr":"probe diagnostic\n","exit":2}),
            ),
            (
                &[
                    "run",
                    "--locked",
                    "--quiet",
                    "--manifest-path",
                    "crates/host-release-tests/Cargo.toml",
                    "--example",
                    "release_observation",
                    "--",
                    "2",
                    stderr.to_str().unwrap(),
                ],
                json!({"program":"cargo","stdout":"observer output\n","exit":17}),
            ),
        ],
    );
    let out = run_cli(work, "stage-self-release", &[], b"", &stage);
    assert_eq!(out.status.code(), Some(17), "{out:?}");
    assert_eq!(out.stdout, b"observer output\n");
    assert!(out.stderr.is_empty());
    assert_eq!(fs::read(&stdout).unwrap(), b"probe output\n");
    assert_eq!(fs::read(&stderr).unwrap(), b"probe diagnostic\n");
    assert_eq!(fs::read(&manifest).unwrap(), b"old manifest\n");
    assert!(!work.join("dist").exists());

    replies(
        work,
        &[
            (
                &[],
                json!({"program":"chrono-host-release","stdout":"probe success\n","stderr":"probe original\n","exit":2}),
            ),
            (
                &[
                    "run",
                    "--locked",
                    "--quiet",
                    "--manifest-path",
                    "crates/host-release-tests/Cargo.toml",
                    "--example",
                    "release_observation",
                    "--",
                    "2",
                    stderr.to_str().unwrap(),
                ],
                json!({"program":"cargo","stdout":"observed\n","stderr":"observer diagnostic\n","exit":0}),
            ),
        ],
    );
    let out = run_cli(work, "stage-self-release", &[], b"", &stage);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(out.stdout, b"observed\n");
    assert_eq!(out.stderr, b"observer diagnostic\n");
    assert_eq!(fs::read(&stdout).unwrap(), b"probe success\n");
    assert_eq!(fs::read(&stderr).unwrap(), b"probe original\n");
    assert_eq!(
        fs::read(work.join("dist/chrono-host-release-linux-x86_64")).unwrap(),
        fs::read(target.join("release/chrono-host-release")).unwrap()
    );
    assert_eq!(fs::read_dir(work.join("dist")).unwrap().count(), 1);

    let names = [
        "chrono-host-release-macos-aarch64",
        "chrono-host-release-linux-x86_64",
        "chrono-host-release-linux-aarch64",
    ];
    for name in names {
        fs::write(work.join(name), b"fixture").unwrap();
    }
    replies(
        work,
        &[(
            &[
                "release",
                "create",
                "v2",
                "--repo",
                "org/project",
                "--verify-tag",
                "--title",
                "v2",
                "--generate-notes",
                "--prerelease=true",
                names[0],
                names[1],
                names[2],
                "SHA256SUMS",
            ],
            json!({"program":"gh","stdout":"publish output\n","exit":19}),
        )],
    );
    let out = run_cli(work, "publish-self-release", &[], b"", &publish);
    assert_eq!(out.status.code(), Some(19), "{out:?}");
    assert_eq!(out.stdout, b"publish output\n");
    assert!(out.stderr.is_empty());
    assert_eq!(
        fs::read_to_string(&manifest).unwrap(),
        concat!(
            "f16d05ec6b29248d2c61adb1e9263f78e4f7bace1b955014a2d17872cfe4064d  chrono-host-release-macos-aarch64\n",
            "f16d05ec6b29248d2c61adb1e9263f78e4f7bace1b955014a2d17872cfe4064d  chrono-host-release-linux-x86_64\n",
            "f16d05ec6b29248d2c61adb1e9263f78e4f7bace1b955014a2d17872cfe4064d  chrono-host-release-linux-aarch64\n"
        )
    );
    assert_eq!(fs::read(&stdout).unwrap(), b"probe success\n");
    assert_eq!(fs::read(&stderr).unwrap(), b"probe original\n");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publish_assets_cli_keeps_component_and_validated_content_contracts_separate() {
    use std::process::Command;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    mock(root, "gh");
    mock(root, "sha256sum");
    mock(root, "validate-pack");
    let command = |args: &[&str]| {
        let mut cmd = Command::new(std::env::var_os("CHRONO_HOST_RELEASE_TEST_EXE").unwrap());
        cmd.current_dir(root)
            .env_clear()
            .env("TMPDIR", std::env::temp_dir())
            .env("PATH", root)
            .arg("publish-assets")
            .args(args);
        cmd
    };
    let run = |args: &[&str], component_env: bool| {
        let mut cmd = command(args);
        cmd.env("GITHUB_REPOSITORY", "org/component")
            .env("GITHUB_REF_NAME", "v1");
        if component_env {
            cmd.env("PRERELEASE", "false");
        }
        cmd.output().unwrap()
    };
    let asset = root.join("pack.zip");
    fs::write(&asset, b"data").unwrap();
    use sha2::{Digest, Sha256};
    let digest = Sha256::digest(b"data")
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>();
    let release = json!({"id":7,"tag_name":"content-123","draft":false});
    let lookup = json!({
        "query":"query($owner:String!,$repo:String!,$tag:String!){repository(owner:$owner,name:$repo){release(tagName:$tag){databaseId}}}",
        "variables":{"owner":"org","repo":"repo","tag":"content-123"}
    });
    replies(
        root,
        &[
            (
                &["api", "--method", "POST", "graphql", "--input", "<input>"],
                json!({"input":lookup,"stdout":json!({"data":{"repository":{"release":{"databaseId":7}}}}).to_string()}),
            ),
            (
                &["api", "--method", "GET", "repos/org/repo/releases/7"],
                json!({"stdout":release.to_string()}),
            ),
            (
                &[
                    "api",
                    "--method",
                    "GET",
                    "repos/org/repo/releases/tags/content-123",
                ],
                json!({"stdout":release.to_string()}),
            ),
            (
                &[
                    "api",
                    "--method",
                    "GET",
                    "repos/org/repo/releases/7/assets?per_page=100",
                ],
                json!({"stdout":json!([{"id":9,"name":"pack.zip","state":"uploaded","size":4,"digest":format!("sha256:{digest}")}]).to_string()}),
            ),
            (
                &[
                    "api",
                    "repos/org/repo/releases/assets/9",
                    "-H",
                    "Accept: application/octet-stream",
                ],
                json!({"stdout":"data"}),
            ),
            (
                &["chrono-Tool--x_1"],
                json!({"program":"sha256sum","stdout":"manifest\n"}),
            ),
            (
                &[
                    "release",
                    "create",
                    "v1",
                    "--repo",
                    "org/component",
                    "--verify-tag",
                    "--title",
                    "v1",
                    "--generate-notes",
                    "--prerelease=false",
                    "chrono-Tool--x_1",
                    "SHA256SUMS",
                ],
                json!({"program":"gh","stdout":"created\n"}),
            ),
        ],
    );
    let content = [
        "org/repo",
        "content-123",
        "dev",
        "pack.zip",
        "--",
        "validate-pack",
        "accept-download",
        "{dir}",
    ];
    fs::write(root.join("output"), "").unwrap();
    let manifest = root.join("SHA256SUMS");
    fs::write(&manifest, b"previous\n").unwrap();
    let mut verification = vec!["--events", "events", "--branch-target-output", "output"];
    verification.extend(content);
    for (args, component_env) in [(&verification[..], false), (&content[..], true)] {
        fs::write(root.join("validated"), "").unwrap();
        let out = run(args, component_env);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"reused content-123\n");
        assert_eq!(
            fs::read(root.join("validated")).unwrap(),
            b"accept-download"
        );
        assert_eq!(fs::read(&manifest).unwrap(), b"previous\n");
    }
    assert!(root.join("events").is_file());
    let mut rejected = content;
    rejected[6] = "reject-download";
    let out = run(&rejected, true);
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(out.stdout.is_empty());
    assert_eq!(
        fs::read(root.join("validated")).unwrap(),
        b"reject-download"
    );
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("validator rejected"),
        "{out:?}"
    );
    for (bad, code) in [
        (&content[..4], 1),
        (&content[..7], 2),
        (&verification[2..], 2),
        (&["chrono-tool", "--", "validate-pack", "{dir}"], 2),
        (&["--", "chrono-tool"], 2),
        (&["chrono-tool", "--"], 2),
        (&["chrono-tool", "--", "--"], 2),
        (&["../chrono-tool"], 1),
        (&[], 1),
    ] {
        let out = run(bad, true);
        assert_eq!(out.status.code(), Some(code), "{bad:?}: {out:?}");
        assert!(out.stdout.is_empty());
        let error = if code == 1 {
            "expected component asset filenames"
        } else {
            "usage: chrono-host-release publish-assets"
        };
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(error),
            "{bad:?}: {out:?}"
        );
        assert_eq!(fs::read(&manifest).unwrap(), b"previous\n");
    }
    let out = run(&["chrono-Tool--x_1"], true);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"created\n");
    assert!(out.stderr.is_empty());
    assert_eq!(fs::read(&manifest).unwrap(), b"manifest\n");
    // The checksum ran successfully. Only the subsequent gh spawn fails.
    fs::rename(root.join("gh"), root.join("unused-gh")).unwrap();
    for (errno, code) in [(2, 127), (13, 126)] {
        if errno == 13 {
            fs::write(root.join("gh"), b"").unwrap();
        }
        let out = run(&["chrono-Tool--x_1"], true);
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        assert!(out.stdout.is_empty());
        let error = std::io::Error::from_raw_os_error(errno);
        assert_eq!(out.stderr, format!("gh: {error}\n").as_bytes());
        assert_eq!(fs::read(&manifest).unwrap(), b"manifest\n");
    }
    replies(
        root,
        &[(
            &["chrono-tool"],
            json!({"program":"sha256sum","stdout":"partial\n","stderr":"read failed\n","exit":73}),
        )],
    );
    let out = run(&["chrono-tool"], true);
    assert_eq!(out.status.code(), Some(73), "{out:?}");
    assert_eq!(out.stderr, b"read failed\n");
    assert!(out.stdout.is_empty());
    assert_eq!(fs::read(&manifest).unwrap(), b"partial\n");

    let env = [
        ("GITHUB_REPOSITORY", "org/project"),
        ("GITHUB_REF_NAME", "v2"),
        ("PRERELEASE", "true"),
    ];
    let names = ["chrono-a-macos-aarch64", "chrono-a-linux-x86_64"];
    fs::write(&manifest, b"prior\n").unwrap();
    replies(root, &[]);
    for (i, (key, _)) in env.iter().enumerate() {
        for invalid in [false, true] {
            let mut cmd = command(&names);
            cmd.envs(env[..i].iter().copied());
            let reason = if invalid {
                cmd.env(key, OsString::from_vec(vec![0xff]));
                r#"environment variable was not valid unicode: "\xFF""#
            } else {
                "environment variable not found"
            };
            let out = cmd.output().unwrap();
            assert_eq!(out.status.code(), Some(1), "{out:?}");
            assert!(out.stdout.is_empty());
            assert_eq!(out.stderr, format!("{key}: {reason}\n").as_bytes());
            assert_eq!(fs::read(&manifest).unwrap(), b"prior\n");
        }
    }
    let out = command(&names)
        .env("GITHUB_REPOSITORY", "")
        .env("GITHUB_REF_NAME", "")
        .env("PRERELEASE", "")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());
    assert_eq!(out.stderr, b"invalid source job prerelease output\n");
    assert_eq!(fs::read(&manifest).unwrap(), b"prior\n");

    mock(root, "gh");
    replies(
        root,
        &[
            (
                &names,
                json!({"program":"sha256sum","stdout":"ordered\n","stderr":"checked\n"}),
            ),
            (
                &[
                    "release",
                    "create",
                    "v2",
                    "--repo",
                    "org/project",
                    "--verify-tag",
                    "--title",
                    "v2",
                    "--generate-notes",
                    "--prerelease=true",
                    "chrono-a-macos-aarch64",
                    "chrono-a-linux-x86_64",
                    "SHA256SUMS",
                ],
                json!({"program":"gh","stdout":"published\n","exit":19}),
            ),
        ],
    );
    let out = command(&names).envs(env).output().unwrap();
    assert_eq!(out.status.code(), Some(19), "{out:?}");
    assert_eq!(out.stdout, b"published\n");
    assert_eq!(out.stderr, b"checked\n");
    assert_eq!(fs::read(&manifest).unwrap(), b"ordered\n");

    // The substitutes terminate themselves after writing the original streams.
    let interrupted = |calls: &[Value]| {
        fs::write(root.join("mock.json"), serde_json::to_vec(calls).unwrap()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let out = command(&["chrono-tool"])
            .envs(env)
            .env("PRERELEASE", "false")
            .output()
            .unwrap();
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls.len().to_string()
        );
        assert_eq!(out.status.code(), Some(134), "{out:?}");
        out
    };
    let out = interrupted(&[
        json!({"program":"sha256sum","args":["chrono-tool"],"abort":true,
        "stdout":"partial\n","stderr":"checksum interrupted\n"}),
    ]);
    assert!(out.stdout.is_empty());
    assert_eq!(out.stderr, b"checksum interrupted\n");
    assert_eq!(fs::read(&manifest).unwrap(), b"partial\n");
    let out = interrupted(&[
        json!({"program":"sha256sum","args":["chrono-tool"],"stdout":"complete\n"}),
        json!({"program":"gh","args":["release","create","v2","--repo","org/project",
            "--verify-tag","--title","v2","--generate-notes","--prerelease=false",
            "chrono-tool","SHA256SUMS"],"abort":true,
            "stdout":"release output\n","stderr":"release interrupted\n"}),
    ]);
    assert_eq!(out.stdout, b"release output\n");
    assert_eq!(out.stderr, b"release interrupted\n");
    assert_eq!(fs::read(&manifest).unwrap(), b"complete\n");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn component_rejection_never_opens_the_manifest() {
    use chrono_host_release::verified_recipe::template_build::host::publish_assets;
    let dir = tempfile::tempdir().unwrap();
    let manifest = dir.path().join("SHA256SUMS");
    let invalid_mode = "invalid source job prerelease output";
    let invalid_name = "expected component asset filenames";
    for existing in [false, true] {
        if existing {
            fs::write(&manifest, b"previous\0\n").unwrap();
        }
        for (mode, names, expected) in [
            ("TRUE", &["chrono-ok"][..], invalid_mode),
            ("false ", &[], invalid_mode),
            ("true", &[], invalid_name),
            ("false", &["chrono-ok", "chrono-last.zip"], invalid_name),
            ("true", &["chrono-中", "chrono-ok"], invalid_name),
            ("true", &["Chrono-ok"], invalid_name),
        ] {
            let err = publish_assets(
                "org/project",
                "v1",
                mode,
                names,
                dir.path(),
                &mut |_, _| panic!("checksum after rejection"),
                &mut |_, _, _| panic!("release after rejection"),
            )
            .unwrap_err();
            assert_eq!(err, expected);
            if existing {
                assert_eq!(fs::read(&manifest).unwrap(), b"previous\0\n");
            } else {
                assert!(!manifest.try_exists().unwrap());
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn component_release_keeps_partial_checksums_and_forwards_exact_commands() {
    use chrono_host_release::verified_recipe::template_build::host::publish_assets;
    use std::io::Write;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let manifest = root.join("SHA256SUMS");
    let names = [
        "chrono-a-macos-aarch64",
        "chrono-a-linux-x86_64",
        "chrono-b-macos-aarch64",
        "chrono-b-linux-x86_64",
    ];
    for (kind, status) in [
        (std::io::ErrorKind::NotFound, 127),
        (std::io::ErrorKind::PermissionDenied, 126),
    ] {
        let repeated = ["chrono-", "chrono-Tool--x_1", "chrono-"];
        let result = publish_assets(
            "org/project",
            "v1",
            "false",
            &repeated,
            root,
            &mut |args, _| {
                assert_eq!(args, repeated);
                Err(kind.into())
            },
            &mut |_, _, _| panic!("release after checksum launch failure"),
        );
        assert_eq!(result, Ok(status));
        assert_eq!(fs::read(&manifest).unwrap(), b"");
    }
    let open_error = publish_assets(
        "org/project",
        "v1",
        "true",
        &names,
        &manifest,
        &mut |_, _| panic!("checksum after open failure"),
        &mut |_, _, _| panic!("release after open failure"),
    );
    assert!(open_error.unwrap_err().starts_with("SHA256SUMS: "));
    for n in [2, 3, 4] {
        for (mode, checksum, gh) in [("false", 0, 0), ("true", 0, 19), ("true", 1, 0)] {
            fs::write(&manifest, "stale").unwrap();
            let mut sent = 0;
            let code = publish_assets(
                "org/project",
                "v1",
                mode,
                &names[..n],
                root,
                &mut |args, mut output| {
                    assert_eq!(args, &names[..n]);
                    output.write_all(b"partial\n")?;
                    Ok(checksum)
                },
                &mut |program, args, capture| {
                    sent += 1;
                    assert!(!capture);
                    assert_eq!(program, "gh");
                    assert_eq!(
                        &args[..9],
                        &[
                            "release",
                            "create",
                            "v1",
                            "--repo",
                            "org/project",
                            "--verify-tag",
                            "--title",
                            "v1",
                            "--generate-notes"
                        ]
                    );
                    assert_eq!(args[9], format!("--prerelease={mode}"));
                    assert_eq!(&args[10..10 + n], &names[..n]);
                    assert_eq!(&args[10 + n..], &["SHA256SUMS"]);
                    Ok((gh, vec![]))
                },
            )
            .unwrap();
            assert_eq!(code, if checksum == 0 { gh } else { checksum });
            assert_eq!(sent, usize::from(checksum == 0));
            assert_eq!(fs::read(&manifest).unwrap(), b"partial\n");
        }
    }
    for assets in [
        &[][..],
        &["--help"][..],
        &["../outside"][..],
        &["SHA256SUMS"][..],
    ] {
        assert!(
            publish_assets(
                "org/project",
                "v1",
                "true",
                assets,
                root,
                &mut |_, _| panic!(),
                &mut |_, _, _| panic!()
            )
            .is_err()
        );
    }
    assert_eq!(fs::read(&manifest).unwrap(), b"partial\n");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn stable_binary_rechecks_fixed_files_and_the_manifest_on_both_downloads() {
    use chrono_host_release::publication::{Commands, Reply};
    use chrono_host_release::verified_recipe::template_publish::host::{Env, Github, publish};
    use sha2::{Digest, Sha256};
    const SHA: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    const PREVIEW: &str = "v1.2.3-alpha.15";
    const TAG: &str = "v1.2.3";
    const REPO: &str = "org/tool";
    const LINUX: &str = "tool-linux-x86_64";
    const MAC: &str = "tool-macos-aarch64";
    const SUMS: &str = "SHA256SUMS";
    fn hash(b: &[u8]) -> String {
        Sha256::digest(b)
            .iter()
            .map(|v| format!("{v:02x}"))
            .collect()
    }
    fn manifest() -> String {
        format!(
            "{}  {LINUX}\n{}  NOTICE\n{}  {MAC}\n",
            hash(b"linux"),
            hash(b"legal"),
            hash(b"mac")
        )
    }
    fn release(tag: &str, missing: bool) -> Value {
        let asset = |name: &str, bytes: &[u8]| json!({"name":name,"state":"uploaded","digest":format!("sha256:{}",hash(bytes))});
        let mut rows = vec![
            asset("NOTICE", b"legal"),
            asset(MAC, b"mac"),
            asset(LINUX, b"linux"),
        ];
        if !missing {
            rows.push(asset(SUMS, manifest().as_bytes()));
        }
        json!({"tag_name":tag,"draft":false,"prerelease":tag==PREVIEW,"assets":rows,"id":9})
    }
    struct Downloads<'a> {
        dist: &'a Path,
        fault: &'a str,
        step: usize,
    }
    impl Commands for Downloads<'_> {
        fn body(&mut self, _: &Value) -> Result<String, String> {
            panic!("replay must not write")
        }
        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            self.step += 1;
            assert_eq!(program, "gh");
            let ok = |stdout: Vec<u8>| Ok(Reply { exit: 0, stdout });
            let reference = |name: &str| json!({"ref":format!("refs/{name}"),"object":{"type":"commit","sha":SHA}});
            let (path, data) = match self.step {
                1 => {
                    assert_eq!(
                        args,
                        [
                            "api",
                            &format!(
                                "repos/{REPO}/contents/.chrono-harness/release.json?ref={SHA}"
                            )
                        ]
                    );
                    let plan =
                        json!({"kind":"binary","binary":"tool","release_files":["docs/NOTICE"]});
                    return ok(
                        json!({"content":encode_content(plan.to_string().as_bytes())})
                            .to_string()
                            .into_bytes(),
                    );
                }
                2 => (format!("releases/tags/{TAG}"), release(TAG, false)),
                3 => {
                    assert_eq!(
                        args,
                        [
                            "api",
                            "-H",
                            "Accept: application/vnd.github.raw+json",
                            &format!("repos/{REPO}/contents/docs/NOTICE?ref={SHA}")
                        ]
                    );
                    return ok(b"legal".to_vec());
                }
                4 => (
                    format!("git/ref/tags/{PREVIEW}"),
                    reference(&format!("tags/{PREVIEW}")),
                ),
                5 | 8 => {
                    let first = self.step == 5;
                    let path = Path::new(&args[4]);
                    assert_eq!(
                        args,
                        [
                            "release",
                            "download",
                            if first { PREVIEW } else { TAG },
                            "--dir",
                            path.to_str().unwrap(),
                            "--repo",
                            REPO
                        ]
                    );
                    assert_eq!(path == self.dist, first);
                    if first && self.fault == "transfer" {
                        return Ok(Reply {
                            exit: 17,
                            stdout: vec![],
                        });
                    }
                    fs::write(path.join(MAC), b"mac").unwrap();
                    fs::write(path.join(LINUX), b"linux").unwrap();
                    let changed = if first { "preview" } else { "replay" };
                    if self.fault == changed {
                        // Equal length, wrong bytes. A missing manifest must not mask this error.
                        fs::write(path.join("NOTICE"), b"other").unwrap();
                    } else {
                        fs::write(path.join("NOTICE"), b"legal").unwrap();
                        let mut text = manifest();
                        if self.fault == "lines" {
                            text.push_str("unexpected\n");
                        }
                        if !first && self.fault == "bytes" {
                            text.pop();
                        }
                        fs::write(path.join(SUMS), text).unwrap();
                    }
                    return ok(vec![]);
                }
                6 => (
                    format!("releases/tags/{PREVIEW}"),
                    release(PREVIEW, self.fault == "missing"),
                ),
                7 => (
                    format!("git/ref/tags/{TAG}"),
                    reference(&format!("tags/{TAG}")),
                ),
                9 => ("git/ref/heads/main".into(), reference("heads/main")),
                _ => panic!("unexpected command {args:?}"),
            };
            assert_eq!(
                args,
                [
                    "api",
                    "--method",
                    "GET",
                    &format!("repos/{REPO}/{path}"),
                    "--include"
                ]
            );
            ok(format!("HTTP/2 200 OK\r\n\r\n{data}").into_bytes())
        }
    }
    let fixed = "release file differs from fixed source: NOTICE";
    let assets = "release assets differ in names, upload state or checksums";
    for (fault, step, error) in [
        ("transfer", 5, Some("gh release exited 17")),
        ("preview", 5, Some(fixed)),
        ("lines", 5, Some("asset checksums differ from SHA256SUMS")),
        ("missing", 6, Some(assets)),
        ("replay", 8, Some(fixed)),
        ("bytes", 8, Some(assets)),
        ("complete", 9, None),
    ] {
        let dist = tempfile::tempdir().unwrap();
        let env = Env([
            ("MODE", "stable"),
            ("SOURCE_SHA", SHA),
            ("TAG", TAG),
            ("PREVIEW", PREVIEW),
            ("DIST", dist.path().to_str().unwrap()),
        ]
        .into_iter()
        .map(|(k, v)| (k.to_owned(), v.to_owned()))
        .collect());
        let mut api = Downloads {
            dist: dist.path(),
            fault,
            step: 0,
        };
        let result = publish(
            &mut Github {
                commands: &mut api,
                repo: REPO,
            },
            &env,
        );
        assert_eq!(
            result,
            match error {
                Some(message) => Err(message.to_owned()),
                None => Ok(None),
            },
            "{fault}"
        );
        assert_eq!(api.step, step, "{fault}");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn binary_publisher_binds_legal_files_to_the_candidate_source() {
    use chrono_host_release::publication::{Commands, Reply};
    use chrono_host_release::verified_recipe::template_publish::host::{Env, Github, publish};
    use std::collections::BTreeMap;

    let direct = json!({"kind":"checksums","expected":["a","b","c"],"lines":["a","b","c"]});
    assert!(chrono_host_release::template_run::publication(direct.to_string().as_bytes()).is_err());

    const SHA: &str = "1111111111111111111111111111111111111111";
    struct Source {
        plan: Value,
        read: Vec<String>,
    }
    impl Commands for Source {
        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            use base64::{Engine, engine::general_purpose::STANDARD};
            assert_eq!(program, "gh");
            if args
                == [
                    "api",
                    &format!("repos/org/tool/contents/.chrono-harness/release.json?ref={SHA}"),
                ]
            {
                let data = json!({"content":STANDARD.encode(self.plan.to_string())});
                return Ok(Reply {
                    exit: 0,
                    stdout: data.to_string().into_bytes(),
                });
            }
            if args.len() == 4
                && args[..3] == ["api", "-H", "Accept: application/vnd.github.raw+json"]
            {
                self.read.push(args[3].clone());
                let ok = args[3] == format!("repos/org/tool/contents/docs/LICENSE.txt?ref={SHA}");
                return Ok(Reply {
                    exit: i32::from(!ok),
                    stdout: b"license\r\n".to_vec(),
                });
            }
            assert_eq!(args[..3], ["api", "--method", "GET"]);
            let (exit, response) = match args[3].as_str() {
                "repos/org/tool/releases/tags/v1.0.0-alpha.1" => {
                    (1, "HTTP/2 404 Not Found\r\n\r\n{}")
                }
                "repos/org/tool/releases?per_page=100&page=1" => (0, "HTTP/2 200 OK\r\n\r\n[]"),
                other => return Err(format!("unexpected GitHub read {other}")),
            };
            Ok(Reply {
                exit,
                stdout: response.as_bytes().to_vec(),
            })
        }
        fn body(&mut self, _: &Value) -> Result<String, String> {
            panic!("publication must wait for build origins");
        }
    }
    for (paths, error) in [
        (json!(["docs/LICENSE.txt"]), "GITHUB_EVENT_PATH"),
        (json!(["docs/LICENSE.txt"]), "symlink path is not allowed"),
        (json!(["docs/MISSING.txt"]), "cannot read release file"),
        (
            json!(["docs/LICENSE.txt", "other/LICENSE.txt"]),
            "duplicate release asset",
        ),
        (json!(["docs/SHA256SUMS"]), "duplicate release asset"),
        (
            json!(["nested/tool-linux-x86_64"]),
            "invalid or duplicate release asset name",
        ),
        (
            json!(["tool-macos-aarch64"]),
            "invalid or duplicate release asset name",
        ),
        (
            json!(["docs/.LICENSE"]),
            "invalid or duplicate release asset name",
        ),
        (json!(["docs//LICENSE.txt"]), "invalid release file path"),
        (json!(["docs/./LICENSE.txt"]), "invalid release file path"),
        (json!(["docs/"]), "invalid release file path"),
        (json!(["docs/space here"]), "invalid release file path"),
        (
            json!(["docs/MISSING.txt", "../later"]),
            "cannot read release file",
        ),
        (json!([false]), "expected a release file path"),
        (
            Value::Null,
            "release_files must be a list of repository paths",
        ),
        (json!(["../LICENSE.txt"]), "invalid relative path"),
    ] {
        let dist = tempfile::tempdir().unwrap();
        for arch in ["macos-aarch64", "linux-x86_64"] {
            std::fs::write(dist.path().join(format!("tool-{arch}")), b"program").unwrap();
        }
        let license = dist.path().join("LICENSE.txt");
        if error == "symlink path is not allowed" {
            std::os::unix::fs::symlink("missing", &license).unwrap();
        }
        let mut source = Source {
            plan: json!({"kind":"binary","binary":"tool","release_files":paths}),
            read: vec![],
        };
        let env = Env(BTreeMap::from([
            ("MODE".into(), "preview".into()),
            ("TAG".into(), "v1.0.0-alpha.1".into()),
            ("SOURCE_SHA".into(), SHA.into()),
            ("DIST".into(), dist.path().display().to_string()),
        ]));
        let result = publish(
            &mut Github {
                repo: "org/tool",
                commands: &mut source,
            },
            &env,
        )
        .unwrap_err();
        assert!(result.contains(error), "{paths}: {result}");
        if paths != json!(["docs/LICENSE.txt"]) {
            let expected = match paths[0].as_str() {
                Some("docs/LICENSE.txt") => vec![format!(
                    "repos/org/tool/contents/docs/LICENSE.txt?ref={SHA}"
                )],
                Some("docs/MISSING.txt") => vec![format!(
                    "repos/org/tool/contents/docs/MISSING.txt?ref={SHA}"
                )],
                _ => vec![],
            };
            assert_eq!(source.read, expected, "{paths}");
            assert!(!license.try_exists().unwrap());
            assert!(!dist.path().join("SHA256SUMS").try_exists().unwrap());
        }
        if paths == json!(["docs/LICENSE.txt"]) {
            assert_eq!(
                source.read,
                [format!(
                    "repos/org/tool/contents/docs/LICENSE.txt?ref={SHA}"
                )]
            );
            if error == "symlink path is not allowed" {
                assert_eq!(result, format!("{error}: {}", license.display()));
                assert_eq!(fs::read_link(&license).unwrap(), Path::new("missing"));
                assert!(!dist.path().join("missing").try_exists().unwrap());
                assert!(!dist.path().join("SHA256SUMS").try_exists().unwrap());
                continue;
            }
            assert_eq!(
                std::fs::read(dist.path().join("LICENSE.txt")).unwrap(),
                b"license\r\n"
            );
            let manifest = std::fs::read_to_string(dist.path().join("SHA256SUMS")).unwrap();
            assert_eq!(manifest.lines().count(), 3);
            assert!(manifest.lines().any(|line| line
                == format!(
                    "{}  LICENSE.txt",
                    "85d51f02984a306b9ea32270742fb912be24cecb49e91126e8b337bfec30c4da"
                )));
        }
    }
}

#[cfg(not(verus_keep_ghost))]
mod preview_native {
    use super::{Path, Value, cli, fs, json, mock, recipe_files, release_inputs, replies};
    use chrono_host_release::recipe::{CONFIG, NativeFrontend};
    use sha2::{Digest, Sha256};

    const OLD: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const MIDDLE: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    const CURRENT: &str = "cccccccccccccccccccccccccccccccccccccccc";
    const OLD_TREE: &str = "dddddddddddddddddddddddddddddddddddddddd";
    const NEW_TREE: &str = "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee";
    const WORKFLOW: &str = ".github/workflows/release.yml";
    const PROFILE: &str = ".chrono-harness/ci/bootstrap.json";
    const OUTPUT: &str = "./preview.json";

    fn sha(bytes: &[u8]) -> String {
        Sha256::digest(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    }

    fn landing(
        root: &Path,
        name: &str,
        run: u64,
        head: &str,
        base: &str,
        node: &str,
        selection: (&[&str], &str),
    ) {
        let dir = root.join(name);
        fs::create_dir_all(dir.join("collection")).unwrap();
        let original = |file: &str, value: Value| {
            let bytes = serde_json::to_vec(&value).unwrap();
            fs::write(dir.join(file), &bytes).unwrap();
            json!({"path":format!(".chrono-harness/state/{file}"),"sha256":sha(&bytes)})
        };
        let scope = json!({"kind":"collect"});
        let id = format!("push-{run}");
        let stdout = original(
            "stdout",
            json!({
                "protocol":"chrono-ci-judge/v2","status":"passed","request_id":id,
                "evidence":{"base":base,"candidate":head,"global_selected":selection.0,
                    "selection_explanation":{"closure":{
                        "schema":"chrono-ci-reachability/v1","reached":[node]}}}
            }),
        );
        let report = original(
            "report.json",
            json!({
                "request":{"request_id":id,"base":base,"candidate":head,
                    "scope":scope,"initial":false},
                "judge":{"exit_code":0,"stdout_complete":true,
                    "stdout_sha256":stdout["sha256"],"stdout_original":stdout}
            }),
        );
        let reference = json!({"schema":"chrono-check-reference/v1","original":report});
        fs::write(dir.join("check.json"), reference.to_string()).unwrap();
        let context = json!({
            "schema":"chrono-ci-inputs/v1","event":"push","mode":"delta","initial":false,
            "scope":scope,"base":base,"candidate":head,"event_head":head,
            "native_run":{"job":"aggregate","repository":"x/y","run_id":run,"run_attempt":1},
            "detection":{"schema":"chrono-ci-detection/v2","event":"push",
                "repository":"x/y","run_id":run,"run_attempt":1,"initial":false,
                "event_head":head,"candidate":head,"base":base,"selection_sha256":selection.1}
        });
        fs::write(dir.join("collection/context.json"), context.to_string()).unwrap();
    }

    fn inputs(root: &Path, node: &str, bridge_base: &str, bridge_node: &str) -> Value {
        mock(root, "git");
        mock(root, "chrono-judge-registration");
        fs::write(root.join("calls"), "0").unwrap();
        let config = json!({
            "schema":"chrono-release-delivery/v1",
            "publication":{"repository":"x/y","workflow_id":1,"workflow_path":".github/workflows/check.yml",
                "branch":"dev","stable_branch":"main"},
            "packages":{"test":{"directory":"package","platform":"linux-x64"}},
            "frontend":"release","tools":{},"curl":"curl",
            "installation":{"publisher":"publisher","directory":"bin","shell":"sh"},
            "promotion":{"workflow_id":2,"workflow_config":"workflow.json"}
        });
        fs::write(root.join("config"), config.to_string()).unwrap();
        let empty = sha(b"[]");
        landing(root, "head", 33, CURRENT, MIDDLE, node, (&[], &empty));
        landing(
            root,
            "bridge",
            22,
            MIDDLE,
            bridge_base,
            bridge_node,
            (&[], &empty),
        );
        let identity = |commit: &str, tree: &str, run: u64| {
            json!({"channel":"preview","version":format!("v1.0.0-dev.{run}.1.g{commit}"),
                "source_commit":commit,"source_tree":tree,"verified_ci":{"run_id":run,"attempt":1}})
        };
        json!({
            "collection":"head","platform":"test",
            "current":identity(CURRENT, NEW_TREE, 33),"previous":identity(OLD, OLD_TREE, 11),
            "intervening":[{"collection":"bridge","run_id":22,"attempt":1}]
        })
    }

    // Git is keyed by its literal argv. Registration has identical argv on both
    // sides, so use the existing ordered stdin-aware script for those calls.
    fn snapshots(root: &Path, old_platform: &str, old_verify_runner: &str, reverse: bool) {
        let mut git = Vec::new();
        let mut sequence = Vec::new();
        let mut answer = |args: &[&str], stdout: String| {
            let flags = [
                "--no-optional-locks",
                "--no-replace-objects",
                "--literal-pathspecs",
            ];
            let argv: Vec<String> = flags.iter().chain(args).map(|s| s.to_string()).collect();
            git.push((
                argv,
                json!({"program":"git","stdout":stdout,"exit":0,"stderr":""}),
            ));
        };
        for (commit, tree, owner, platform, runner) in [
            (OLD, OLD_TREE, "legacy", old_platform, old_verify_runner),
            (CURRENT, NEW_TREE, "current", "test", "ubuntu-latest"),
        ] {
            let mut loaded = release_inputs();
            loaded.plan.version = "v1.0.0".into();
            loaded.recipe.native_jobs.insert(
                platform.into(),
                [
                    ("build".into(), "compile".into()),
                    ("verify".into(), "verify_job".into()),
                    ("collect".into(), "aggregate".into()),
                ]
                .into(),
            );
            loaded.recipe.native_frontends.insert(
                platform.into(),
                NativeFrontend {
                    job: "producer".into(),
                    directory: "frontend".into(),
                    executable: "release".into(),
                    bootstrap_report: "original.json".into(),
                    bootstrap_profile: PROFILE.into(),
                    cost: "registered".into(),
                },
            );
            if reverse {
                loaded.recipe.units.reverse();
                loaded
                    .recipe
                    .units
                    .push(chrono_host_release::recipe::Unit::Verify {
                        id: "lint".into(),
                        needs: vec![],
                        operation: "lint".into(),
                        rust_toolchain: false,
                        handoff: "lint-out".into(),
                    });
                loaded.recipe.verification_operations.push("lint".into());
                loaded.recipe.collector.needs.push("lint".into());
                loaded
                    .recipe
                    .unit_costs
                    .insert("lint".into(), "registered".into());
                loaded
                    .recipe
                    .native_jobs
                    .get_mut(platform)
                    .unwrap()
                    .insert("lint".into(), "unrelated".into());
            }
            let mut methods = recipe_files(root, loaded);
            if reverse {
                methods["lint"] =
                    json!([{"owner":"script:check","operation":"lint","tool":"check","argv":[]}]);
            }
            methods["check"][0]["owner"] = json!("script:check");
            methods["bootstrap"] = json!([{"owner":"script:frontend","operation":"bootstrap",
                "tool":"check","argv":[]}]);
            let projects = json!({"projects":[{"id":owner,"manifest":"Cargo.toml"}],
                "scripts":[{"id":"check"},{"id":"frontend"}]});
            let targets = json!({"script:check":["test:smoke","test:lint"]});
            for (view, reply) in [
                ("execution-methods", &methods),
                ("test-owners", &targets),
                ("execution-methods", &methods),
            ] {
                sequence.push(json!({"program":"chrono-judge-registration","args":[view],
                    "stdin":projects,"stdout":reply.to_string(),"stderr":"","exit":0}));
            }
            let profile = json!({"tool_bindings_registry":"bindings","projects":"registry",
                "operations":["bootstrap"]});
            let mut workflow = json!({"jobs":{
                "producer":{"runs-on":"ubuntu-latest"},
                "compile":{"needs":["producer"],"runs-on":"ubuntu-latest"},
                "verify_job":{"needs":["compile"],"runs-on":runner},
                "aggregate":{"needs":["compile","verify_job"],"runs-on":"ubuntu-latest"}
            }});
            if reverse {
                workflow["jobs"]["unrelated"] =
                    json!({"needs":["producer"],"runs-on":"ubuntu-latest"});
                workflow["jobs"]["aggregate"]["needs"] =
                    json!(["compile", "verify_job", "unrelated"]);
            }
            answer(
                &["rev-parse", "--verify", &format!("{commit}^{{tree}}")],
                format!("{tree}\n"),
            );
            for (path, bytes) in [
                (CONFIG, fs::read_to_string(root.join(CONFIG)).unwrap()),
                ("plan", fs::read_to_string(root.join("plan")).unwrap()),
                ("host", fs::read_to_string(root.join("host")).unwrap()),
                ("registry", projects.to_string()),
                (
                    "workflow.json",
                    json!({"workflow_path":WORKFLOW,"delivery":{"publisher":"producer"},"jobs":[
                        {"id":"aggregate","artifact_name":"platform"},
                        {"id":"producer","artifact_name":"published"}]})
                    .to_string(),
                ),
                (WORKFLOW, workflow.to_string()),
                (PROFILE, profile.to_string()),
                ("bindings", json!({"check":"unused"}).to_string()),
            ] {
                answer(
                    &["ls-tree", "--format=%(objectmode)", tree, "--", path],
                    "100644\n".into(),
                );
                answer(&["cat-file", "blob", &format!("{tree}:{path}")], bytes);
            }
        }
        let argv: Vec<Vec<&str>> = git
            .iter()
            .map(|(args, _)| args.iter().map(String::as_str).collect())
            .collect();
        let commands: Vec<_> = argv
            .iter()
            .zip(&git)
            .map(|(args, (_, reply))| (args.as_slice(), reply.clone()))
            .collect();
        replies(root, &commands);
        let path = root.join("mock.json");
        let mut script: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        script["sequence"] = Value::Array(sequence);
        fs::write(path, script.to_string()).unwrap();
    }

    fn previous_record(target: &str, draft: bool) -> Value {
        json!({"id":17,"tag_name":format!("v1.0.0-dev.11.1.g{OLD}"),"target_commitish":target,
            "draft":draft,"prerelease":true})
    }

    #[test]
    fn previous_draft_needs_a_matching_source_before_skipping_reuse() {
        select_previous(previous_record(OLD, true), 0, None);
        select_previous(
            previous_record(CURRENT, true),
            0,
            Some("E_RELEASE_PUBLICATION: existing release has another source, tag or channel"),
        );
    }

    #[test]
    fn only_the_public_record_reaches_the_producer_link_reader() {
        let mut release = previous_record(OLD, true);
        release["body"] = json!("Release run: invalid");
        select_previous(release.clone(), 0, None);
        release["draft"] = json!(false);
        select_previous(release, 0, Some("invalid preview producer link"));
    }

    #[test]
    fn previous_preview_distinguishes_absence_from_a_failed_lookup() {
        let missing = json!({"status":"404","message":"Not Found"});
        select_previous(missing.clone(), 1, None);
        select_previous(
            missing,
            2,
            Some(&format!(
                "E_RELEASE_PUBLICATION: original GitHub API exited 2: repos/x/y/releases/tags/v1.0.0-dev.11.1.g{OLD}"
            )),
        );
    }

    #[test]
    fn duplicate_producer_markers_precede_link_validation() {
        let mut release = previous_record(OLD, false);
        let url = "https://github.com/x/y/actions/runs/91/attempts/3";
        for first in ["invalid", url] {
            release["body"] = json!(format!("Release run: {first}\r\nnotes\nRelease run: {url}"));
            select_previous(release.clone(), 0, Some("ambiguous preview producer link"));
        }
    }

    #[test]
    fn producer_marker_and_repository_must_be_exact() {
        let mut release = previous_record(OLD, false);
        release["body"] = json!(17);
        select_previous(release.clone(), 0, None);
        release["body"] = json!(" Release run: bad\nRelease run:bad\nrelease run: bad");
        select_previous(release.clone(), 0, None);
        for link in [
            "https://github.com/x/yz/actions/runs/91/attempts/3",
            "https://github.com/x/y/actions/runs/91",
        ] {
            release["body"] = json!(format!("Release run: {link}"));
            select_previous(release.clone(), 0, Some("invalid preview producer link"));
        }
    }

    #[test]
    fn producer_link_passes_original_fields_to_the_fixed_attempt_reader() {
        let mut release = previous_record(OLD, false);
        let body = |tail: &str| {
            json!(format!(
                "notes\nRelease run: https://github.com/x/y/actions/runs/{tail}\r\n"
            ))
        };
        for tail in [
            "/attempts/3",
            "091/attempts/3",
            "91/attempts/",
            "91/attempts/3/attempts/4",
        ] {
            release["body"] = body(tail);
            select_with_origin(
                release.clone(),
                0,
                Some("E_RELEASE_PROMOTION: explicit positive preview run and attempt required"),
                Some(&[]),
            );
        }
        // A bare CR at EOF is part of the attempt, unlike a CRLF terminator.
        release["body"] = json!("Release run: https://github.com/x/y/actions/runs/91/attempts/3\r");
        select_with_origin(
            release.clone(),
            0,
            Some("E_RELEASE_PROMOTION: explicit positive preview run and attempt required"),
            Some(&[]),
        );
        release["body"] = body("91/attempts/3");
        select_with_origin(
            release,
            0,
            Some(
                "E_RELEASE_PUBLICATION: original GitHub API exited 2: repos/x/y/actions/runs/91/attempts/3",
            ),
            Some(&[json!({"program":"gh","args":["api","--method","GET",
                "repos/x/y/actions/runs/91/attempts/3"],"stdout":"{}","stderr":"","exit":2})]),
        );
    }

    #[test]
    fn preview_numbers_bind_exactly_to_the_unavailable_attempt() {
        let mut release = previous_record(OLD, false);
        let body = |run: &str, attempt: &str| {
            json!(format!(
                "Release run: https://github.com/x/y/actions/runs/{run}/attempts/{attempt}"
            ))
        };
        for (run, attempt) in [
            ("91", "0"),
            ("0", "3"),
            ("18446744073709551616", "3"),
            ("91", "+3"),
        ] {
            release["body"] = body(run, attempt);
            select_with_origin(
                release.clone(),
                0,
                Some("E_RELEASE_PROMOTION: explicit positive preview run and attempt required"),
                Some(&[]),
            );
        }
        // Unavailability is nonfatal only if both numbers match the original response.
        for (run, attempt) in [(u64::MAX, 3), (91, u64::MAX)] {
            release["body"] = body(&run.to_string(), &attempt.to_string());
            let response = json!({"id":run,"run_attempt":attempt,"workflow_id":2,
                "repository":{"full_name":"x/y"},"status":"completed","conclusion":"failure"});
            select_with_origin(
                release.clone(),
                0,
                None,
                Some(&[json!({
                    "program":"gh","args":["api","--method","GET",
                        format!("repos/x/y/actions/runs/{run}/attempts/{attempt}")],
                    "stdout":response.to_string(),"stderr":"","exit":0
                })]),
            );
        }
    }

    #[test]
    fn previous_preview_skips_only_an_absent_or_matching_expired_publication() {
        let mut release = previous_record(OLD, false);
        release["body"] = json!("Release run: https://github.com/x/y/actions/runs/91/attempts/3");
        let run = json!({"id":91,"run_attempt":3,"workflow_id":2,"path":WORKFLOW,
            "repository":{"full_name":"x/y"},"event":"workflow_run","head_sha":OLD,
            "status":"completed","conclusion":"success"});
        let get = |suffix: &str, body: Value| {
            json!({"program":"gh","args":["api","--method",
            "GET",format!("repos/x/y/actions/runs/91/{suffix}")],
            "stdout":body.to_string(),"stderr":"","exit":0})
        };
        let expired = |head: &str| {
            json!({"total_count":1,"artifacts":[{
            "name":"published-91-3","expired":true,"workflow_run":{"id":91,"head_sha":head}}]})
        };
        for (list, failure) in [
            (json!({"total_count":0,"artifacts":[]}), None),
            (expired(OLD), None),
            (
                expired(CURRENT),
                Some(
                    "E_RELEASE_PROMOTION: original artifact identity, expiry or selected producer differs",
                ),
            ),
        ] {
            let requests = [
                get("attempts/3", run.clone()),
                json!({"program":"git","args":["--no-replace-objects","rev-parse","--verify",
                    "--end-of-options",format!("{OLD}:{WORKFLOW}")],
                    "stdout":format!("{OLD_TREE}\n"),"stderr":"","exit":0}),
                get("artifacts?name=published-91-3&per_page=100", list),
            ];
            select_with_origin(release.clone(), 0, failure, Some(&requests));
        }
    }

    fn select_previous(release: Value, exit: i32, failure: Option<&str>) {
        select_with_origin(release, exit, failure, None);
    }

    #[test]
    fn an_expired_landing_stops_reuse_only_for_its_own_workflow_run() {
        let run = json!({"id":22,"run_attempt":1,"workflow_id":1,"path":".github/workflows/check.yml",
            "repository":{"full_name":"x/y"},"event":"push","head_sha":OLD,
            "head_branch":"dev","status":"completed","conclusion":"success"});
        let get = |endpoint: String, body: Value| {
            json!({"program":"gh","args":["api","--method",
            "GET",endpoint],"stdout":body.to_string(),"stderr":"","exit":0})
        };
        for (producer, failure) in [
            (22, None),
            (
                23,
                Some(
                    "E_RELEASE_PROMOTION: original artifact identity, expiry or selected producer differs",
                ),
            ),
        ] {
            select_with_history(failure, |calls, snapshots| {
                calls.push(git_reply(
                    &["--no-replace-objects", "tag", "--points-at", OLD],
                    "",
                ));
                calls.push(get(
                    format!(
                        "repos/x/y/actions/workflows/1/runs?event=push&head_sha={OLD}&per_page=2"
                    ),
                    json!({"total_count":1,"workflow_runs":[run]}),
                ));
                calls.push(get("repos/x/y/actions/runs/22/artifacts?name=chrono-collection-22-1&per_page=100".into(),
                    json!({"total_count":1,"artifacts":[{"expired":true,"name":"chrono-collection-22-1",
                        "workflow_run":{"id":producer,"head_sha":OLD}}]})));
                if producer == 22 {
                    // No usable bridge. Plan just the current snapshot.
                    calls.extend_from_slice(&snapshots[3..]);
                }
            });
        }
    }

    fn git_reply(args: &[&str], stdout: &str) -> Value {
        json!({"program":"git","args":args,"stdout":stdout,"stderr":"","exit":0})
    }

    fn gh_get(endpoint: String, reply: &Value) -> Value {
        json!({"program":"gh","args":["api","--method","GET",endpoint],
            "stdout":reply.to_string(),"stderr":"","exit":0})
    }

    fn fixed_previous(calls: &mut Vec<Value>, snapshots: &[Value]) -> String {
        let tag = format!("v1.0.0-dev.11.1.g{OLD}");
        calls.push(git_reply(
            &["--no-replace-objects", "tag", "--points-at", OLD],
            &tag,
        ));
        calls.push(git_reply(
            &[
                "--no-replace-objects",
                "rev-parse",
                "--verify",
                &format!("{OLD}^{{tree}}"),
            ],
            OLD_TREE,
        ));
        calls.push(snapshots[0].clone());
        tag
    }

    fn select_with_origin(
        release: Value,
        exit: i32,
        failure: Option<&str>,
        origin: Option<&[Value]>,
    ) {
        select_with_history(failure, |calls, snapshots| {
            let tag = fixed_previous(calls, snapshots);
            calls.extend_from_slice(snapshots);
            calls.push(json!({"program":"gh","args":["api","--method","GET",
                format!("repos/x/y/releases/tags/{tag}")],"stdout":release.to_string(),
                "stderr":"","exit":exit}));
            if let Some(requests) = origin {
                calls.push(snapshots[0].clone());
                calls.extend_from_slice(requests);
            }
        });
    }

    fn select_with_history(failure: Option<&str>, history: impl FnOnce(&mut Vec<Value>, &[Value])) {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        select_fixture(&root, OLD);
        assert_selection(&root, failure, history);
        if failure.is_some() {
            assert!(!root.join("selection/skipped.json").exists());
        }
    }

    fn select_fixture(root: &Path, base: &str) {
        inputs(root, "file:notes", OLD, "file:notes");
        snapshots(root, "test", "ubuntu-latest", false);
        prepare_selection_fixture(root, base);
    }

    fn prepare_selection_fixture(root: &Path, base: &str) {
        landing(
            root,
            "direct",
            33,
            CURRENT,
            base,
            "file:notes",
            (&[], &sha(b"[]")),
        );
        mock(root, "gh");
        let mut config = selection_record(root, "config");
        config["tools"] = json!({"git":"git","gh":"gh"});
        fs::write(root.join("config"), config.to_string()).unwrap();
    }

    fn selection_record(root: &Path, name: &str) -> Value {
        serde_json::from_slice(&fs::read(root.join(name)).unwrap()).unwrap()
    }

    fn assert_selection(
        root: &Path,
        failure: Option<&str>,
        history: impl FnOnce(&mut Vec<Value>, &[Value]),
    ) {
        let (out, receipt) = run_selection(root, history);
        if let Some(reason) = failure {
            assert_eq!(out.status.code(), Some(2), "{receipt}");
            assert_eq!(receipt["status"], "failed");
            assert_eq!(receipt["failure"], reason);
        } else {
            assert_eq!(out.status.code(), Some(0), "{receipt}");
            assert_eq!(receipt["status"], "passed");
            assert_eq!(selection_record(root, "selection/skipped.json"), json!([]));
        }
    }

    fn run_selection(
        root: &Path,
        history: impl FnOnce(&mut Vec<Value>, &[Value]),
    ) -> (std::process::Output, Value) {
        let mut script = selection_record(root, "mock.json");
        let snapshots = script["sequence"].take();
        let mut local = snapshots[3].clone();
        local["stdin"] = json!({});
        let mut calls = vec![
            local,
            git_reply(&["rev-parse", "HEAD"], CURRENT),
            git_reply(&["rev-parse", "HEAD^{tree}"], NEW_TREE),
            git_reply(&["status", "--porcelain", "--untracked-files=normal"], ""),
        ];
        history(&mut calls, snapshots.as_array().unwrap());
        script["sequence"] = json!(calls);
        script["units"] = json!(calls);
        fs::write(root.join("mock.json"), script.to_string()).unwrap();

        let out = super::run_cli(
            root,
            ".",
            &["selection", "--select-preview", "config", "direct"],
            b"",
            &[
                ("CHRONO_RELEASE_CHANNEL", "preview"),
                ("CHRONO_RELEASE_SOURCE", CURRENT),
                ("CHRONO_RELEASE_CI_RUN_ID", "33"),
                ("CHRONO_RELEASE_CI_ATTEMPT", "1"),
            ],
        );
        let receipt = selection_record(root, "selection/receipt.json");
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls.len().to_string(),
            "{receipt}"
        );
        (out, receipt)
    }

    #[test]
    fn ambiguous_tags_continue_only_through_a_confirmed_unaffected_bridge() {
        for (ambiguous, node, affected) in
            [(true, "file:notes", false), (false, "project:legacy", true)]
        {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            select_fixture(&root, MIDDLE);
            landing(
                &root,
                "bridge-download",
                22,
                MIDDLE,
                OLD,
                node,
                (&[], &sha(b"[]")),
            );
            let mut context = selection_record(&root, "bridge-download/collection/context.json");
            context["native_run"]["run_attempt"] = json!(3);
            fs::write(
                root.join("bridge-download/collection/context.json"),
                context.to_string(),
            )
            .unwrap();
            let run = json!({"id":22,"run_attempt":3,"workflow_id":1,"path":".github/workflows/check.yml",
                "repository":{"full_name":"x/y"},"event":"push","head_sha":MIDDLE,
                "head_branch":"dev","status":"completed","conclusion":"success"});
            let artifact = json!({"total_count":1,"artifacts":[{"id":94,"expired":false,
                "name":"chrono-collection-22-3","size_in_bytes":19,
                "workflow_run":{"id":22,"head_sha":MIDDLE}}]});
            assert_selection(&root, None, |calls, snapshots| {
                let tags = if ambiguous {
                    format!("v1.0.0-dev.21.1.g{MIDDLE}\nv1.0.0-dev.22.1.g{MIDDLE}\n")
                } else {
                    format!("v1.0.0-dev.99.1.g{OLD}\nv1.0.0\n")
                };
                calls.push(git_reply(
                    &["--no-replace-objects", "tag", "--points-at", MIDDLE],
                    &tags,
                ));
                calls.push(gh_get(
                    format!(
                        "repos/x/y/actions/workflows/1/runs?event=push&head_sha={MIDDLE}&per_page=2"
                    ),
                    &json!({"total_count":1,"workflow_runs":[run]}),
                ));
                let list =
                    "repos/x/y/actions/runs/22/artifacts?name=chrono-collection-22-3&per_page=100";
                calls.push(gh_get(list.into(), &artifact));
                calls.push(
                    json!({"program":"gh","args":["run","download","22","--repo","x/y",
                    "--name","chrono-collection-22-3","--dir",root.join("selection/landing-22-3")],
                    "stdout":"","stderr":"","exit":0,"download_fixture":"bridge-download"}),
                );
                calls.push(gh_get(list.into(), &artifact));
                if affected {
                    calls.extend_from_slice(&snapshots[3..]);
                } else {
                    let tag = fixed_previous(calls, snapshots);
                    calls.extend_from_slice(snapshots);
                    calls.push(gh_get(
                        format!("repos/x/y/releases/tags/{tag}"),
                        &previous_record(OLD, true),
                    ));
                }
            });
            let report = selection_record(&root, "selection/test.json");
            assert!(
                root.join("selection/landing-22-3/collection/context.json")
                    .is_file()
            );
            assert_eq!(report["validated_originals"], json!({}));
            if affected {
                assert!(report["previous"].is_null());
                assert_eq!(
                    report["jobs"],
                    json!({"required":["compile","verify_job"],"needs_original":[]})
                );
            } else {
                assert_eq!(report["previous"]["source_commit"], OLD);
                assert_eq!(report["previous"]["source_tree"], OLD_TREE);
                assert_eq!(
                    report["previous"]["verified_ci"],
                    json!({"run_id":11,"attempt":1})
                );
                assert_eq!(
                    report["jobs"],
                    json!({"required":[],"needs_original":["compile","verify_job"]})
                );
            }
        }
    }

    #[test]
    fn single_malformed_predecessor_tag_fails_before_tree_or_history_reads() {
        select_with_history(
            Some("missing landing identity in preview tag"),
            |calls, _| {
                calls.push(git_reply(
                    &["--no-replace-objects", "tag", "--points-at", OLD],
                    &format!("v1.0.0-dev.11.g{OLD}"),
                ));
            },
        );
    }

    #[test]
    fn predecessor_tag_must_match_the_rebuilt_identity_before_planning() {
        select_with_history(
            Some("previous tag differs from its original release recipe"),
            |calls, snapshots| {
                fixed_previous(calls, snapshots);
                // The run and attempt are valid. The pinned recipe owns the core.
                calls[4]["stdout"] = json!(format!("v7.4.2-dev.11.3.g{OLD}"));
            },
        );
    }

    #[test]
    fn bridge_identity_is_required_only_for_a_completed_successful_row() {
        for (status, conclusion, failure) in [
            ("in_progress", None, None),
            ("completed", Some("failure"), None),
            (
                "completed",
                Some("success"),
                Some("missing landing attempt"),
            ),
        ] {
            select_with_history(failure, |calls, snapshots| {
                calls.push(git_reply(
                    &["--no-replace-objects", "tag", "--points-at", OLD],
                    "",
                ));
                calls.push(gh_get(
                    format!("repos/x/y/actions/workflows/1/runs?event=push&head_sha={OLD}&per_page=2"),
                    &json!({"total_count":1,"workflow_runs":[{"id":22,"status":status,"conclusion":conclusion}]}),
                ));
                if failure.is_none() {
                    calls.extend_from_slice(&snapshots[3..]);
                }
            });
        }
    }

    #[test]
    fn preview_selection_stops_at_the_first_occupied_record() {
        for name in ["test.json", "skipped.json"] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            select_fixture(&root, OLD);
            let message = std::io::Error::from_raw_os_error(17).to_string();
            assert_selection(&root, Some(&message), |calls, snapshots| {
                calls.push(git_reply(
                    &["--no-replace-objects", "tag", "--points-at", OLD],
                    "",
                ));
                calls.push(gh_get(
                    format!(
                        "repos/x/y/actions/workflows/1/runs?event=push&head_sha={OLD}&per_page=2"
                    ),
                    &json!({"total_count":0,"workflow_runs":[]}),
                ));
                calls.extend_from_slice(&snapshots[3..]);
                calls.last_mut().unwrap()["occupied_archive"] = json!(format!("selection/{name}"));
            });
            assert_eq!(
                fs::read(root.join("selection").join(name)).unwrap(),
                b"prior"
            );
            if name == "test.json" {
                assert!(!root.join("selection/skipped.json").exists());
            } else {
                let report = selection_record(&root, "selection/test.json");
                assert_eq!(report["platform"], "test");
                assert_eq!(report["current"]["source_commit"], CURRENT);
                assert_eq!(
                    report["jobs"],
                    json!({"required":["compile","verify_job"],"needs_original":[]})
                );
                assert_eq!(report["validated_originals"], json!({}));
                assert!(report["recovery_started_ns"].as_u64().unwrap() > 0);
            }
        }
    }

    #[test]
    fn preview_selection_keeps_existing_output_and_requires_the_registered_tool_path() {
        for occupied in [false, true] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            select_fixture(&root, OLD);
            let mut script = selection_record(&root, "mock.json");
            let mut local = script["sequence"][3].clone();
            local["stdin"] = json!({});
            script["sequence"] = json!([local]);
            fs::write(root.join("mock.json"), script.to_string()).unwrap();
            let output = root.join("selection");
            if occupied {
                fs::create_dir(&output).unwrap();
                fs::write(output.join("receipt.json"), b"already recorded").unwrap();
            }
            let out = super::run_cli(
                &root,
                ".",
                &["selection", "--select-preview", "config", "direct"],
                b"",
                &[("PATH", ""), ("CHRONO_RELEASE_CHANNEL", "preview")],
            );
            assert_eq!(out.status.code(), Some(2), "{out:?}");
            assert!(out.stdout.is_empty(), "{out:?}");
            assert_eq!(fs::read_to_string(root.join("calls")).unwrap(), "1");
            assert!(!output.join("skipped.json").exists());
            if occupied {
                assert_eq!(
                    fs::read(output.join("receipt.json")).unwrap(),
                    b"already recorded"
                );
                let exists = std::io::Error::from_raw_os_error(17);
                assert_eq!(
                    out.stderr,
                    format!("E_RELEASE_DELIVERY: {exists}\n").as_bytes()
                );
            } else {
                assert_eq!(out.stderr, b"E_RELEASE_DELIVERY: missing PATH\n");
                assert!(!output.join("receipt.json").exists());
            }
        }
    }

    fn invoke(root: &Path, request: &Value) -> std::process::Output {
        fs::write(root.join("request"), request.to_string()).unwrap();
        cli(
            root,
            ".",
            &[OUTPUT, "--plan-preview", "config", "request"],
            b"",
        )
    }

    fn expect_jobs(
        node: &str,
        platform: &str,
        runner: &str,
        reverse: bool,
        required: &[&str],
        originals: &[&str],
    ) {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let request = inputs(&root, node, OLD, "file:notes");
        snapshots(&root, platform, runner, reverse);
        assert_jobs(&root, &request, required, originals);
    }

    fn assert_jobs(root: &Path, request: &Value, required: &[&str], originals: &[&str]) {
        assert_plan_jobs(root, request, required, originals, "6");
    }

    fn assert_plan_jobs(
        root: &Path,
        request: &Value,
        required: &[&str],
        originals: &[&str],
        calls: &str,
    ) {
        let out = invoke(root, request);
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        assert!(out.stdout.is_empty() && out.stderr.is_empty(), "{out:?}");
        assert_eq!(fs::read_to_string(root.join("calls")).unwrap(), calls);
        let report: Value = serde_json::from_slice(&fs::read(root.join(OUTPUT)).unwrap()).unwrap();
        assert_eq!(
            report,
            json!({
                "schema":"chrono-release-preview-plan/v1","platform":request["platform"],
                "current":request["current"],"previous":request["previous"],
                "intervening":request["intervening"],
                "jobs":{"required":required,"needs_original":originals},
                "validated_originals":{}
            }),
            "{request}"
        );
    }

    #[test]
    fn preview_checks_each_snapshot_binding_before_accepting_an_owner_hit() {
        let other = r#"{"script:check":["test:other"]}"#;
        let missing = "{}";
        for (node, old, current, error) in [
            ("file:notes", other, "", false),
            ("file:notes", "", other, false),
            ("file:notes", missing, "", false),
            ("script:check", missing, other, false),
            ("script:check", missing, missing, true),
            ("script:check", "", missing, true),
            ("file:notes", missing, other, true),
            ("script:frontend", missing, missing, false),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let request = inputs(&root, node, OLD, "file:notes");
            landing(
                &root,
                "head",
                33,
                CURRENT,
                MIDDLE,
                node,
                (&["test:lint"], &sha(br#"["test:lint"]"#)),
            );
            snapshots(&root, "test", "ubuntu-latest", false);
            let path = root.join("mock.json");
            let mut script: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
            for (index, replacement) in [(1, old), (4, current)] {
                let reply = &mut script["sequence"][index];
                assert_eq!(reply["args"], json!(["test-owners"]));
                if !replacement.is_empty() {
                    reply["stdout"] = json!(replacement);
                }
            }
            fs::write(path, script.to_string()).unwrap();
            if error {
                rejected(&root, &request, "missing verification test binding", "6");
            } else if node == "script:frontend" {
                assert_jobs(&root, &request, &["compile", "verify_job"], &[]);
            } else {
                assert_jobs(&root, &request, &["verify_job"], &["compile"]);
            }
        }
    }

    #[test]
    fn verifier_before_its_build_does_not_pull_in_unrelated_checks() {
        expect_jobs(
            "project:legacy",
            "test",
            "ubuntu-latest",
            true,
            &["compile", "verify_job"],
            &["unrelated"],
        );
    }

    #[test]
    fn old_manifest_owner_alone_requires_build_and_its_verifier() {
        // No check target, frontend or verifier owner was reached.
        expect_jobs(
            "project:legacy",
            "test",
            "ubuntu-latest",
            false,
            &["compile", "verify_job"],
            &[],
        );
    }

    #[test]
    fn current_manifest_owner_alone_requires_build_and_its_verifier() {
        expect_jobs(
            "project:current",
            "test",
            "ubuntu-latest",
            false,
            &["compile", "verify_job"],
            &[],
        );
    }

    #[test]
    fn unchanged_jobs_need_originals_after_an_unaffected_bridge() {
        expect_jobs(
            "file:notes",
            "test",
            "ubuntu-latest",
            false,
            &[],
            &["compile", "verify_job"],
        );
    }

    #[test]
    fn absence_of_the_requested_previous_platform_forces_both_jobs() {
        expect_jobs(
            "file:notes",
            "other",
            "ubuntu-latest",
            false,
            &["compile", "verify_job"],
            &[],
        );
    }

    #[test]
    fn only_a_changed_verification_job_must_run() {
        expect_jobs(
            "file:notes",
            "test",
            "macos-latest",
            false,
            &["verify_job"],
            &["compile"],
        );
    }

    // Supply the fixed prior package. Change one public or inherited field
    // and check that its error precedes the deliberately bad next input.
    fn previous_package(root: &Path, request: &mut Value, fault: &str) {
        let script_path = root.join("mock.json");
        let mut script: Value = serde_json::from_slice(&fs::read(&script_path).unwrap()).unwrap();
        let calls = script["sequence"].as_array_mut().unwrap();
        let prior = calls[..3].to_vec();
        calls.extend(prior);
        fs::write(script_path, script.to_string()).unwrap();

        let previous = &request["previous"];
        let package = root.join("package");
        fs::create_dir(&package).unwrap();
        let store = |path: &str, data: &[u8]| {
            fs::write(package.join(path), data).unwrap();
            json!({"path":path, "size":data.len(), "sha256":sha(data)})
        };
        let asset = store("tool-linux-x64", b"tool");
        let release = json!({"schema":"chrono-release/v1","version":previous["version"],
            "source_commit":OLD,"source_tree":OLD_TREE,"platforms":{"linux-x64":{"tool":{
                "file":asset["path"],"sha256":asset["sha256"],"size":4}}}});
        let manifest = store("release.json", release.to_string().as_bytes());
        let stream = store("stream", b"");
        let needs = |id: &str| {
            json!({"result":"success",
            "outputs":{"artifact_id":id,"run_id":"29","attempt":"1"}})
        };
        let input = json!({"compile":needs("31"),"verify_job":needs("32"),"producer":needs("33")});
        let dependencies = store("needs", input.to_string().as_bytes());
        let mut receipt = json!({"schema":"chrono-release-unit/v1","status":"passed","failure":null,
            "lineage":{"kind":"github","run_id":"29","attempt":"1","job":"aggregate"},
            "unit":super::release_inputs().recipe.collector,
            "started_ns":3,"finished_ns":4,"platform_started_ns":1,"platform_span_ns":3,
            "context":{"release_identity":previous,"source_commit":OLD,"source_tree":OLD_TREE,
                "system":"Linux","machine":"x64"},
            "package":{"release_sha256":manifest["sha256"],"assets":{"tool":asset}},
            "originals":{"build":{},"verify":{}},"dependency_input":dependencies,
            "processes":[{"exit_code":0,"stdout":stream,"stderr":stream}],"selected":{}});
        let run = json!({"id":29,"run_attempt":2,"workflow_id":2,"path":WORKFLOW,
            "repository":{"full_name":"x/y"},"event":"workflow_run","head_sha":OLD,
            "head_branch":"dev","status":"completed","conclusion":"success"});
        let mut artifact = json!({"id":42,"expired":false,"size_in_bytes":19,
            "workflow_run":{"id":29,"head_sha":OLD},"name":"platform-29-1"});
        let mut public = json!({"draft":false,"prerelease":true,"tag_name":previous["version"],
            "target_commitish":OLD,"assets":[{"name":asset["path"],"state":"uploaded","size":4,
                "digest":format!("sha256:{}",sha(b"tool"))}]});
        let mut job = "aggregate";
        match fault {
            "latest-attempt" => artifact["name"] = json!("platform-29-2"),
            "collector" => job = "different",
            "machine" => receipt["context"]["machine"] = json!("aarch64"),
            "missing" => public["assets"][0]["name"] = json!("other"),
            "state" => public["assets"][0]["state"] = json!("new"),
            "size" => public["assets"][0]["size"] = json!(5),
            "digest" => public["assets"][0]["digest"] = json!(format!("sha256:{}", sha(b"Tool"))),
            "selection" => (),
            "span" => receipt["platform_span_ns"] = json!(2),
            "earlier" | "other-tree" | "other-machine" | "producer" => {
                let mut input = input;
                let source = if fault == "producer" { "29" } else { "18" };
                let build =
                    json!({"job":"compile","run_id":source,"attempt":"1","artifact_id":"31"});
                receipt["selected"] = json!({"build":build,"verify":{"job":"verify_job",
                    "run_id":"29","attempt":"1","artifact_id":"32"}});
                let mut context = receipt["context"].clone();
                if fault != "producer" {
                    input["compile"] = json!({"result":"skipped","outputs":{}});
                    receipt["dependency_input"] = store("needs", input.to_string().as_bytes());
                    let parent_run = if fault == "earlier" { "19" } else { "18" };
                    receipt["retained_origins"] = json!({"compile":{"selection":build,
                        "release":previous,"receipt_sha256":"0".repeat(64),
                        "collector":{"job":"aggregate","run_id":parent_run,"attempt":"1","artifact_id":"21"}}});
                }
                if fault == "other-tree" {
                    context["source_tree"] = json!(NEW_TREE);
                }
                if fault == "other-machine" {
                    context["machine"] = json!("aarch64");
                }
                fs::create_dir_all(package.join("originals/build")).unwrap();
                let original = json!({"context":context,"status":"failed"});
                let mut entry = store(
                    "originals/build/receipt.json",
                    original.to_string().as_bytes(),
                );
                entry["path"] = json!("receipt.json");
                receipt["originals"]["build"]["receipt.json"] = entry;
            }
            _ => unreachable!(),
        }
        store("receipt.json", receipt.to_string().as_bytes());
        for (path, value) in [("run", run), ("artifact", artifact), ("public", public)] {
            fs::write(root.join(path), value.to_string()).unwrap();
        }
        request["previous_package"] = json!({"selection":{"job":job,"artifact_id":"42",
            "run_id":"29","attempt":"1"},"run":"run","artifact":"artifact","release":"public"});
    }

    #[test]
    fn previous_collector_and_public_asset_must_match_before_reusing_jobs() {
        let mismatch = "public asset differs from previous collector: tool-linux-x64";
        for (fault, first) in [
            (
                "span",
                "E_RELEASE_DELIVERY: collector source, identity, lineage or result mismatch",
            ),
            (
                "latest-attempt",
                "previous platform artifact differs from the fixed selection",
            ),
            (
                "collector",
                "previous collector differs from the registered platform",
            ),
            (
                "machine",
                "previous collector execution platform differs from its package",
            ),
            ("missing", "missing public asset: tool-linux-x64"),
            ("state", mismatch),
            ("digest", mismatch),
            (
                "selection",
                "platform collector selection differs from its original needs",
            ),
            ("size", mismatch),
            (
                "earlier",
                "previous collector retained a different original",
            ),
            ("other-tree", "retained producer source or platform differs"),
            (
                "other-machine",
                "retained producer source or platform differs",
            ),
            (
                "producer",
                "E_RELEASE_RECEIPT: incompatible or failed selected receipt",
            ),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let mut request = inputs(&root, "file:notes", OLD, "file:notes");
            snapshots(&root, "test", "ubuntu-latest", false);
            previous_package(&root, &mut request, fault);
            rejected(&root, &request, first, "9");
        }
    }

    #[test]
    fn previous_package_checks_both_asset_records_all_originals_and_each_stream_in_order() {
        let package = "E_RELEASE_DELIVERY: platform package differs from the selected collector";
        let asset = "E_RELEASE_DELIVERY: platform asset differs: tool";
        let processes = "E_RELEASE_DELIVERY: missing collector processes";
        let failed = "E_RELEASE_DELIVERY: failed original collector process";
        for (fault, first) in [
            ("platform", "E_RELEASE_DELIVERY: missing declared platform"),
            ("identity", package),
            ("members", package),
            ("manifest", package),
            ("declared", asset),
            ("observed", asset),
            ("size", asset),
            ("absent", "E_RELEASE_DELIVERY: missing original receipts"),
            (
                "units",
                "E_RELEASE_DELIVERY: collector original membership differs",
            ),
            ("unit", "E_RELEASE_DELIVERY: invalid retained originals"),
            ("files", "E_RELEASE_RECEIPT: missing path"),
            ("no-rows", processes),
            ("empty", processes),
            ("exit", failed),
            ("float", failed),
            ("negative", failed),
            ("second", failed),
            ("stdout", "E_RELEASE_RECEIPT: missing path"),
            ("stderr", "E_RELEASE_RECEIPT: missing original size"),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let mut request = inputs(&root, "file:notes", OLD, "file:notes");
            snapshots(&root, "test", "ubuntu-latest", false);
            previous_package(&root, &mut request, "selection");
            let dir = root.join("package");
            let path = dir.join("receipt.json");
            let mut r: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
            let manifest = dir.join("release.json");
            let mut m: Value = serde_json::from_slice(&fs::read(&manifest).unwrap()).unwrap();
            let bad = json!("0".repeat(64));
            match fault {
                "platform" => {
                    m["version"] = json!("wrong");
                    m["platforms"] = json!({});
                }
                "identity" => m["source_tree"] = json!(NEW_TREE),
                "members" => m["platforms"]["linux-x64"]["other"] = json!({}),
                "manifest" => r["package"]["release_sha256"] = bad,
                "declared" => m["platforms"]["linux-x64"]["tool"]["sha256"] = bad,
                "observed" => r["package"]["assets"]["tool"]["sha256"] = bad,
                "size" => r["package"]["assets"]["tool"]["size"] = json!(3),
                "absent" => r["originals"] = Value::Null,
                "units" => r["originals"] = json!({"build":null,"other":{}}),
                "unit" => r["originals"]["verify"] = Value::Null,
                "files" => {
                    fs::create_dir_all(dir.join("originals/build")).unwrap();
                    fs::write(dir.join("originals/build/a"), b"input").unwrap();
                    r["originals"] = json!({"build":{
                        "a":{"path":"a","size":5,"sha256":sha(b"input")},"b":{}},"verify":null});
                }
                "no-rows" => r["processes"] = Value::Null,
                "empty" => r["processes"] = json!([]),
                "exit" => r["processes"] = json!([{"exit_code":"0"}]),
                "float" => r["processes"] = json!([{"exit_code":0.0}]),
                "negative" => r["processes"] = json!([{"exit_code":-1}]),
                "second" => r["processes"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"exit_code":1})),
                "stdout" | "stderr" => {
                    if fault == "stdout" {
                        r["processes"][0]["stdout"] = json!({});
                    }
                    r["processes"][0]["stderr"] = json!({"path":"stream"});
                    r["processes"]
                        .as_array_mut()
                        .unwrap()
                        .push(json!({"exit_code":1}));
                }
                _ => unreachable!(),
            }
            if fault != "manifest" {
                let bytes = m.to_string();
                fs::write(manifest, &bytes).unwrap();
                r["package"]["release_sha256"] = json!(sha(bytes.as_bytes()));
            }
            fs::write(path, r.to_string()).unwrap();
            rejected(&root, &request, first, "9");
        }
    }

    fn replace_original(root: &Path, report: &mut Value, bytes: &[u8]) {
        fs::write(root.join("package/originals/build/receipt.json"), bytes).unwrap();
        report["originals"]["build"]["receipt.json"] =
            json!({"path":"receipt.json","size":bytes.len(),"sha256":sha(bytes)});
        fs::write(root.join("package/receipt.json"), report.to_string()).unwrap();
    }

    #[test]
    fn previous_unit_checks_the_path_then_collector_before_reading_context() {
        let different = "previous collector retained a different original";
        for (fault, first) in [
            ("collector", different),
            ("channel", different),
            (
                "directory",
                "symlink path is not allowed: ./package/originals/build",
            ),
            ("decode", "EOF while parsing an object at line 1 column 1"),
            (
                "binding",
                "platform collector selection differs from its original needs",
            ),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let mut request = inputs(&root, "file:notes", OLD, "file:notes");
            snapshots(&root, "test", "ubuntu-latest", false);
            previous_package(&root, &mut request, "other-tree");
            let path = root.join("package/receipt.json");
            let mut receipt: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
            let origin = &mut receipt["retained_origins"]["compile"];
            match fault {
                "collector" | "directory" => origin["collector"]["job"] = json!("compile"),
                "channel" => origin["release"]["channel"] = json!("stable"),
                "binding" => receipt["selected"]["build"]["job"] = json!("another"),
                "decode" => (),
                _ => unreachable!(),
            }
            replace_original(&root, &mut receipt, b"{");
            let build = root.join("package/originals/build");
            if fault == "directory" {
                fs::rename(&build, build.with_file_name("saved")).unwrap();
                std::os::unix::fs::symlink("saved", &build).unwrap();
            }
            rejected(&root, &request, first, "9");
        }
    }

    #[test]
    fn previous_unit_loads_only_the_inherited_commit_and_tree_after_binding() {
        let mismatch = "retained producer source or platform differs";
        for (fault, first) in [
            ("identity", mismatch),
            ("commit", mismatch),
            ("system", mismatch),
            ("pinned-tree", "immutable producer tree differs"),
            (
                "passed-context",
                "E_RELEASE_RECEIPT: incompatible or failed selected receipt",
            ),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let mut request = inputs(&root, "file:notes", OLD, "file:notes");
            snapshots(&root, "test", "ubuntu-latest", false);
            previous_package(&root, &mut request, "other-tree");
            let path = root.join("package/receipt.json");
            let mut receipt: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
            let mut context = receipt["context"].clone();
            match fault {
                "identity" => context["release_identity"]["version"] = json!("other"),
                "commit" => context["source_commit"] = json!(CURRENT),
                "system" => context["system"] = json!("Darwin"),
                "pinned-tree" => {
                    let release = &mut receipt["retained_origins"]["compile"]["release"];
                    release["source_tree"] = json!(NEW_TREE);
                    context["release_identity"] = release.clone();
                    context["source_tree"] = json!(NEW_TREE);
                }
                "passed-context" => {
                    // Loading the original recipe issues one registration query.
                    let script = root.join("mock.json");
                    let mut mock: Value =
                        serde_json::from_slice(&fs::read(&script).unwrap()).unwrap();
                    let calls = mock["sequence"].as_array_mut().unwrap();
                    calls.extend_from_within(..1);
                    fs::write(script, mock.to_string()).unwrap();
                }
                _ => unreachable!(),
            }
            let original = json!({"context":context,"status":"failed"});
            replace_original(&root, &mut receipt, original.to_string().as_bytes());
            rejected(
                &root,
                &request,
                first,
                if fault == "passed-context" { "10" } else { "9" },
            );
        }
    }

    // A valid original reaches the checks after read_at. Keep the process
    // observations and frontend query independent of the production reader.
    fn passed_original(
        root: &Path,
        report: &mut Value,
        calls: &mut Vec<Value>,
        build: bool,
        fault: &str,
    ) -> Value {
        use super::installation_original as store;
        let id = if build { "build" } else { "verify" };
        let dir = root.join("package/originals").join(id);
        let front = dir.join("frontend");
        fs::create_dir_all(&front).unwrap();
        let selected = &report["selected"][id];
        let run = selected["run_id"].as_str().unwrap();
        let producer = if fault == "frontend" {
            "another"
        } else {
            "producer"
        };
        let job = |name: &str| json!({"kind":"github","job":name,"run_id":run,"attempt":"1"});
        let mut context = report["context"].clone();
        if run == "18" {
            let release = &report["retained_origins"]["compile"]["release"];
            context["release_identity"] = release.clone();
            context["source_commit"] = release["source_commit"].clone();
            context["source_tree"] = release["source_tree"].clone();
        }
        let commit = context["source_commit"].as_str().unwrap();
        let tree = context["source_tree"].as_str().unwrap();
        let source = json!({"commit":commit,"tree":tree,"dirty":false,"error":null});
        let executable = &context["producer"];
        let manifest = json!({"schema":"chrono-release-frontend/v1","lineage":job(producer),
            "system":"Linux","machine":"x64","source":source,"executable":executable,
            "archive":{"path":"executable.tar"},"bootstrap":store(&front,"original.json",b"{}")});
        let path = ".chrono-harness/bin/chrono-host-release";
        let summary = json!({"destinations":[path],"installed":[{"path":path,"sha256":executable["sha256"]}],"streams":[]});
        if fault != "frontend" {
            calls.push(json!({"program":"chrono-host-bootstrap","args":["original-report-v1"],
                "stdin":{"operation":"retained","profile":PROFILE,"platform":{"system":"Linux","machine":"x64"},
                "source":source,"report":"{}","directory":front,"revision":{"commit":commit,"tree":tree}},
                "stdout":summary.to_string(),"stderr":"failed query\n","exit":if matches!(fault,"query"|"frontend-digest-query") {7} else {0}}));
        }
        let mut needs = json!({(producer):{"result":"success","outputs":{"artifact_id":"33","run_id":run,"attempt":"1"}}});
        let mut record = json!({"schema":"chrono-release-unit/v1","status":"passed","failure":null,
            "context":context,"lineage":job(selected["job"].as_str().unwrap()),
            "unit":release_inputs().recipe.units[if build {0} else {1}].value(),
            "started_ns":1,"finished_ns":2,"selected":{},
            "frontend_selection":{"job":producer,"artifact_id":"33","run_id":run,"attempt":"1"},
            "frontend_input":store(&dir,"frontend/frontend.json",manifest.to_string().as_bytes())});
        let mut tools = json!({});
        for name in if build {
            &["git", "rustup", "cargo", "rustc"][..]
        } else {
            &["git", "check"][..]
        } {
            tools[name] = json!({"path":format!("/{name}"),"sha256":sha(name.as_bytes()),"mode":493,"size":4});
        }
        record["execution_tools"] = tools.clone();
        let mut processes = Vec::new();
        let empty = store(&dir, "empty", b"");
        let mut observe = |phase: &str, args: &[&str], text: &str| {
            let out = store(
                &dir,
                &format!("stream-{}", processes.len()),
                text.as_bytes(),
            );
            processes
                .push(json!({"phase":phase,"argv":args,"exit_code":0,"stdout":out,"stderr":empty}));
        };
        for phase in ["source-identity", "source-final"] {
            observe(phase, &["/git", "rev-parse", "HEAD"], commit);
        }
        for phase in ["source-tree", "tree-final"] {
            observe(phase, &["/git", "rev-parse", "HEAD^{tree}"], tree);
        }
        for phase in ["source-clean", "source-clean-final"] {
            observe(
                phase,
                &["/git", "status", "--porcelain", "--untracked-files=normal"],
                "",
            );
        }
        if build {
            let asset =
                json!({"path":"out/tool","size":4,"sha256":sha(b"tool"),"mode":493,"error":null});
            record["assets"] = json!({"tool":asset});
            observe(
                "toolchain-install",
                &[
                    "/rustup",
                    "toolchain",
                    "install",
                    "1.100.1",
                    "--profile",
                    "minimal",
                ],
                "",
            );
            let mut versions = json!({});
            for name in ["cargo", "rustc"] {
                let version = format!("{name} 1.100.1 (fixture)");
                let exe = format!("/{name}");
                observe(
                    "compiler-executable",
                    &["/rustup", "which", "--toolchain", "1.100.1", name],
                    &exe,
                );
                observe("compiler-version", &[&exe, "--version"], &version);
                versions[name] = json!(version);
            }
            record["toolchain"] = json!({"tools":tools,"versions":versions,
                "active_compilers":{"cargo":tools["cargo"],"rustc":tools["rustc"]}});
            observe(
                "build",
                &[
                    "/cargo",
                    "build",
                    "--release",
                    "--locked",
                    "--manifest-path",
                    "Cargo.toml",
                ],
                "",
            );
        } else {
            needs["compile"] = json!({"result":"success","outputs":{"artifact_id":"31","run_id":"29","attempt":"1"}});
            record["selected"]["build"] = report["selected"]["build"].clone();
            record["assets"] = report["assets"].clone();
            record["action_tool"] = json!("check");
            let source = &report["assets"]["tool"]["identity"];
            let mut destination = source.clone();
            destination["path"] = json!("bin/tool");
            let rows = ["staged","before-verification","after-verification"].map(|phase|
                json!({"phase":phase,"matches":true,"operation":if phase=="staged" {None} else {Some("check")},
                    "files":[source,destination]}));
            record["consumer_staging"]["observations"] = json!(rows);
            if fault == "duplicate-staged-file" {
                record["consumer_staging"]["observations"][2]["files"]
                    .as_array_mut()
                    .unwrap()
                    .push(source.clone());
            } else if fault == "consumer" {
                record["consumer_staging"]["observations"][2]["matches"] = json!(false);
            } else if fault == "usage-and-staging" {
                record["assets"]["tool"]["receipt_sha256"] = Value::Null;
                record["consumer_staging"] = Value::Null;
            }
            observe("verification", &["/check"], "");
            processes.last_mut().unwrap()["operation"] = json!("check");
        }
        match (build, fault) {
            (true, "frontend-alias") => {
                // Leave the canonical manifest intact. The other file has
                // identical bytes, size and digest but is not the reference.
                record["frontend_input"] =
                    store(&dir, "other.json", manifest.to_string().as_bytes());
            }
            (true, "frontend-digest" | "frontend-digest-query") => {
                record["frontend_input"]["sha256"] = json!("0".repeat(64));
            }
            (false, "frontend-mode" | "frontend-mode-tools") => {
                // Both files remain executable. Only one read bit differs.
                let mut changed = manifest;
                let mode = changed["executable"]["mode"].as_u64().unwrap();
                changed["executable"]["mode"] = json!(mode ^ 0o004);
                record["frontend_input"] = store(
                    &dir,
                    "frontend/frontend.json",
                    changed.to_string().as_bytes(),
                );
                if fault == "frontend-mode-tools" {
                    record["execution_tools"] = Value::Null;
                }
            }
            (true, "extra-tool") => {
                record["execution_tools"]["extra"] = tools["git"].clone();
                record["toolchain"]["tools"]["extra"] = tools["git"].clone();
            }
            (true, "different-tools") => {
                let mode = record["execution_tools"]["cargo"]["mode"].as_u64().unwrap();
                record["execution_tools"]["cargo"]["mode"] = json!(mode ^ 0o004);
            }
            (true, "duplicate-install") => {
                let install = processes
                    .iter()
                    .find(|p| p["phase"] == "toolchain-install")
                    .unwrap()
                    .clone();
                processes.push(install);
            }
            (false, "extra-check-tool") => {
                record["execution_tools"]["extra"] = tools["git"].clone()
            }
            (false, "wrong-tool") => {
                record["action_tool"] = json!("git");
                record["toolchain"] = Value::Null;
            }
            (false, "null-toolchain") => {
                record["toolchain"] = Value::Null;
                record["execution_tools"] = Value::Null;
            }
            (false, "toolchain-install" | "compiler-version" | "compiler-executable") => {
                let mut extra = processes.last().unwrap().clone();
                extra["phase"] = json!(fault);
                processes.push(extra);
            }
            (false, "missing-check-tool") => {
                record["execution_tools"]
                    .as_object_mut()
                    .unwrap()
                    .remove("check");
            }
            (true, "duplicate-source") => {
                let row = processes
                    .iter()
                    .find(|p| p["phase"] == "source-final")
                    .unwrap()
                    .clone();
                processes.push(row);
            }
            (true, "duplicate-build") => {
                let row = processes
                    .iter()
                    .find(|p| p["phase"] == "build")
                    .unwrap()
                    .clone();
                processes.push(row);
            }
            (true, "extended-build") => {
                let row = processes
                    .iter_mut()
                    .find(|p| p["phase"] == "build")
                    .unwrap();
                row["argv"].as_array_mut().unwrap().push(json!("--extra"));
            }
            (true, "truncated-source") => {
                let row = processes
                    .iter_mut()
                    .find(|p| p["phase"] == "source-tree")
                    .unwrap();
                row["argv"] = json!(["/git", "rev-parse"]);
            }
            (true, "dirty-status") => {
                let row = processes
                    .iter_mut()
                    .find(|p| p["phase"] == "source-clean")
                    .unwrap();
                row["stdout"] = store(&dir, "dirty", b"\n");
            }
            (false, "non-array") => processes.last_mut().unwrap()["argv"] = json!("/check"),
            (false, "wrong-operation") => {
                let row = processes.last_mut().unwrap();
                row["operation"] = Value::Null;
                row["argv"] = Value::Null;
            }
            (false, "source-padding") => {
                let row = processes
                    .iter_mut()
                    .find(|p| p["phase"] == "source-identity")
                    .unwrap();
                row["stdout"] = store(&dir, "padded", format!(" \t{commit}\r\n").as_bytes());
            }
            _ => (),
        }
        record["processes"] = json!(processes);
        record["dependency_input"] = store(&dir, "dependencies", needs.to_string().as_bytes());
        let declared = store(&dir, "receipt.json", record.to_string().as_bytes());
        let lineage = json!({"identity":record["assets"]["tool"],"selection":selected,
            "receipt_sha256":declared["sha256"]});
        report["originals"][id]["receipt.json"] = declared;
        lineage
    }

    fn prior_receipts(root: &Path, fault: &str) -> (Value, Value) {
        let mut request = inputs(root, "file:notes", OLD, "file:notes");
        mock(root, "chrono-host-bootstrap");
        let inherited = matches!(fault, "frontend" | "pin");
        snapshots(
            root,
            "test",
            if inherited {
                "macos-latest"
            } else {
                "ubuntu-latest"
            },
            false,
        );
        previous_package(
            root,
            &mut request,
            if inherited { "other-tree" } else { "producer" },
        );
        let path = root.join("package/receipt.json");
        let mut report: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        report["context"]["producer"] =
            json!({"path":"release","size":4,"mode":493,"sha256":sha(b"exec")});
        let mock_path = root.join("mock.json");
        let mut script: Value = serde_json::from_slice(&fs::read(&mock_path).unwrap()).unwrap();
        if fault == "frontend" {
            // The older producer was built with a different registered frontend.
            let tree = "f".repeat(40);
            let release = &mut report["retained_origins"]["compile"]["release"];
            release["source_commit"] = json!(MIDDLE);
            release["source_tree"] = json!(tree);
            for (key, mut reply) in script.as_object().unwrap().clone() {
                if key.contains(OLD_TREE) {
                    if key.contains(&format!("{OLD_TREE}:{CONFIG}")) {
                        let mut recipe: Value =
                            serde_json::from_str(reply["stdout"].as_str().unwrap()).unwrap();
                        recipe["native_frontends"]["test"]["job"] = json!("another");
                        reply["stdout"] = json!(recipe.to_string());
                    }
                    script[key.replace(OLD_TREE, &tree)] = reply;
                } else if key.contains(&format!("{OLD}^{{tree}}")) {
                    reply["stdout"] = json!(format!("{tree}\n"));
                    script[key.replace(OLD, MIDDLE)] = reply;
                }
            }
        }
        let calls = script["sequence"].as_array_mut().unwrap();
        if inherited {
            calls.extend_from_within(..1);
        }
        let lineage = passed_original(root, &mut report, calls, true, fault);
        report["assets"]["tool"] = lineage;
        // Compound failures distinguish the frontend, receipt and member priorities.
        report["package"]["assets"]["tool"]["mode"] = json!(if matches!(
            fault,
            "mode" | "frontend" | "query" | "pin" | "declared"
        ) {
            420
        } else {
            493
        });
        if !inherited {
            passed_original(root, &mut report, calls, false, fault);
        }
        match fault {
            "frontend" | "query" | "pin" | "declared" => report["originals"]["build"] = json!({}),
            "identity" => report["assets"]["tool"]["identity"]["path"] = json!("other"),
            "digest" => report["assets"]["tool"]["receipt_sha256"] = json!(null),
            "selection" => report["assets"]["tool"]["selection"]["artifact_id"] = json!("99"),
            _ => (),
        }
        fs::write(mock_path, script.to_string()).unwrap();
        fs::write(path, report.to_string()).unwrap();
        (request, report)
    }

    const RECOVERED_PACKAGE: &str = "selection/origin/platforms/test";

    struct PreviewPackageFixture {
        directory: &'static str,
        native: &'static str,
        platform: &'static str,
        collector: &'static str,
        artifact: u64,
        prefix: &'static str,
        attempt: u64,
    }

    const RETAINED_PACKAGE: PreviewPackageFixture = PreviewPackageFixture {
        directory: "package",
        native: "test",
        platform: "linux-x64",
        collector: "aggregate",
        artifact: 42,
        prefix: "platform",
        attempt: 1,
    };

    const REBUILT_PACKAGE: PreviewPackageFixture = PreviewPackageFixture {
        directory: "earlier-package",
        native: "aa",
        platform: "macos-arm64",
        collector: "early_aggregate",
        artifact: 142,
        prefix: "early-platform",
        attempt: 2,
    };

    fn archive_download(
        calls: &mut Vec<Value>,
        root: &Path,
        row: &Value,
        fixture: &str,
        path: &str,
    ) {
        let name = row["name"].as_str().unwrap();
        let endpoint = format!("repos/x/y/actions/runs/29/artifacts?name={name}&per_page=100");
        let list = json!({"total_count":1,"artifacts":[row]});
        calls.push(gh_get(endpoint.clone(), &list));
        calls.push(
            json!({"program":"gh","args":["run","download","29","--repo","x/y","--name",name,
            "--dir",root.join(path)],"stdout":"","stderr":"","exit":0,"download_fixture":fixture}),
        );
        calls.push(gh_get(endpoint, &list));
    }

    fn append_released_preview(
        root: &Path,
        calls: &mut Vec<Value>,
        snapshots: &[Value],
        previous: &Value,
        fault: &str,
    ) {
        let tag = fixed_previous(calls, snapshots);
        assert_eq!(previous["version"], tag);
        calls.extend_from_slice(&snapshots[..6]);
        append_preview_downloads(
            root,
            calls,
            Some(&snapshots[0]),
            previous,
            &[RETAINED_PACKAGE],
            "selection",
            fault,
        );
        if !matches!(
            fault,
            "producer attempt" | "collector attempt" | "platform" | "occupied record"
        ) {
            calls.extend_from_slice(&snapshots[6..]);
        }
    }

    fn append_preview_downloads(
        root: &Path,
        calls: &mut Vec<Value>,
        registration: Option<&Value>,
        previous: &Value,
        packages: &[PreviewPackageFixture],
        output: &str,
        fault: &str,
    ) {
        use super::installation_original as store;
        let tag = previous["version"].as_str().unwrap();
        let run = json!({"id":29,"run_attempt":2,"workflow_id":2,"path":WORKFLOW,
            "repository":{"full_name":"x/y"},"event":"workflow_run","head_sha":OLD,
            "head_branch":"dev","status":"completed","conclusion":"success"});
        let receipt = root.join("publication-fixture");
        let assets = receipt.join("release");
        fs::create_dir_all(&assets).unwrap();
        let mut platforms = serde_json::Map::new();
        let mut binaries = Vec::new();
        let mut dependencies = serde_json::Map::new();
        for package in packages {
            let directory = root.join(package.directory);
            let manifest = selection_record(&directory, "release.json");
            let member = manifest["platforms"][package.platform].clone();
            let name = member["tool"]["file"].as_str().unwrap().to_owned();
            binaries.push((name.clone(), fs::read(directory.join(name)).unwrap()));
            platforms.insert(package.platform.into(), member);
            let attempt = if fault == "collector attempt" {
                3
            } else {
                package.attempt
            };
            dependencies.insert(package.collector.into(), json!({"result":"success","outputs":{
                "artifact_id":package.artifact.to_string(),"run_id":"29","attempt":attempt.to_string()
            }}));
        }
        let manifest = json!({"schema":"chrono-release/v1","version":tag,
            "source_commit":OLD,"source_tree":OLD_TREE,"platforms":platforms});
        let mut files = vec![
            ("install.sh".to_owned(), b"fixture installer\n".to_vec()),
            (
                "release.json".to_owned(),
                serde_json::to_vec(&manifest).unwrap(),
            ),
        ];
        files.extend(binaries);
        let mut inventory = json!({});
        let mut public_assets = Vec::new();
        for (name, bytes) in files {
            let file = store(&assets, &name, &bytes);
            inventory[&name] = json!({"size":file["size"],"sha256":file["sha256"]});
            public_assets.push(json!({"name":name,"state":"uploaded","size":file["size"],
                "digest":format!("sha256:{}",file["sha256"].as_str().unwrap())}));
        }
        let release = json!({"id":41,"draft":false,"prerelease":true,"tag_name":tag,
            "target_commitish":OLD,"assets":public_assets,
            "body":"Release run: https://github.com/x/y/actions/runs/29/attempts/2"});
        let release_endpoint = format!("repos/x/y/releases/tags/{tag}");
        if let Some(registration) = registration {
            calls.push(gh_get(release_endpoint.clone(), &release));
            calls.push(registration.clone());
        }
        let mut observed = run;
        if fault == "producer attempt" {
            observed["run_attempt"] = json!(1);
        }
        calls.push(gh_get(
            "repos/x/y/actions/runs/29/attempts/2".into(),
            &observed,
        ));
        if fault == "producer attempt" {
            return;
        }
        calls.push(git_reply(
            &[
                "--no-replace-objects",
                "rev-parse",
                "--verify",
                "--end-of-options",
                &format!("{OLD}:{WORKFLOW}"),
            ],
            &format!("{OLD_TREE}\n"),
        ));
        let published = json!({
            "schema":"chrono-release-publication/v1","status":"passed","identity":previous,
            "lineage":{"kind":"github","run_id":"29","attempt":"2","job":"producer"},
            "dependencies":dependencies,
            "result":{"release":release,"assets":inventory},
            "processes":[{"stdout":store(&receipt,"stdout",b"published"),"stderr":store(&receipt,"stderr",b""),
                "exit_code":0,"observation":{"failure":null,"exit_signal":null,"engine_exit_code":0}}]
        });
        fs::write(receipt.join("receipt.json"), published.to_string()).unwrap();
        let artifact = |id, name: String| {
            json!({"id":id,"name":name,"expired":false,"size_in_bytes":19,
            "workflow_run":{"id":29,"head_sha":OLD}})
        };
        archive_download(
            calls,
            root,
            &artifact(51, "published-29-2".into()),
            "publication-fixture",
            &format!("{output}/origin/publication"),
        );
        if fault == "collector attempt" {
            return;
        }
        if fault == "platform" {
            let mut wrong = selection_record(root, "package/release.json");
            let platform = wrong["platforms"]
                .as_object_mut()
                .unwrap()
                .remove("linux-x64")
                .unwrap();
            wrong["platforms"]["macos-arm64"] = platform;
            fs::write(root.join("package/release.json"), wrong.to_string()).unwrap();
        }
        for package in packages {
            let name = format!("{}-29-{}", package.prefix, package.attempt);
            archive_download(
                calls,
                root,
                &artifact(package.artifact, name),
                package.directory,
                &format!("{output}/origin/platforms/{}", package.native),
            );
        }
        if fault == "platform" {
            return;
        }
        calls.push(gh_get(
            "repos/x/y/actions/runs/11/attempts/1".into(),
            &json!({"id":11,"run_attempt":1,"workflow_id":1,"path":".github/workflows/check.yml",
                "repository":{"full_name":"x/y"},"head_branch":"dev","event":"push",
                "head_sha":OLD,"status":"completed","conclusion":"success"}),
        ));
        calls.push(gh_get(release_endpoint, &release));
        calls.push(gh_get(
            "repos/x/y/releases/41/assets?per_page=100".into(),
            &release["assets"],
        ));
        let mut tag_ref = gh_get(
            format!("repos/x/y/git/ref/tags/{tag}"),
            &json!({"object":{"type":"commit","sha":OLD}}),
        );
        if fault == "occupied record" {
            tag_ref["occupied_archive"] = json!(format!("{output}/test-public.json"));
        }
        calls.push(tag_ref);
    }

    fn delivery_frontend(root: &Path, run: &str) -> (std::path::PathBuf, [Value; 2]) {
        use chrono_host_release::transport;

        let frontend = root.join("frontend");
        fs::create_dir(&frontend).unwrap();
        let executable = frontend.join("release");
        fs::hard_link(
            std::env::var_os("CHRONO_HOST_RELEASE_TEST_EXE").unwrap(),
            &executable,
        )
        .unwrap();
        let packed =
            transport::pack(&frontend, "release", &frontend.join("executable.tar")).unwrap();
        let bootstrap = super::installation_original(&frontend, "original.json", b"{}");
        let source = json!({"commit":OLD,"tree":OLD_TREE,"dirty":false,"error":null});
        let platform = json!({"system":"Linux","machine":"x64"});
        fs::write(frontend.join("frontend.json"), json!({
            "schema":"chrono-release-frontend/v1","source":source,"system":"Linux","machine":"x64",
            "lineage":{"kind":"github","job":"producer","run_id":run,"attempt":"1"},
            "executable":packed.executable.receipt("release"),"archive":packed.archive.receipt(),"bootstrap":bootstrap,
        }).to_string()).unwrap();
        let installed = ".chrono-harness/bin/chrono-host-release";
        let summary = json!({"destinations":[installed],"installed":[{"path":installed,"sha256":packed.executable.sha256}],"streams":[]});
        let report = |stdin: Value, reply: &Value| {
            json!({"program":"chrono-host-bootstrap","args":["original-report-v1"],
            "stdin":stdin,"stdout":reply.to_string(),"stderr":"","exit":0})
        };
        let calls = [
            report(json!({"operation":"platform"}), &platform),
            report(
                json!({"operation":"retained","profile":PROFILE,"platform":platform,
                    "source":source,"report":"{}","directory":frontend,"revision":null}),
                &summary,
            ),
        ];
        (executable, calls)
    }

    fn delivery_source_calls() -> [Value; 3] {
        [
            git_reply(&["rev-parse", "HEAD"], OLD),
            git_reply(&["rev-parse", "HEAD^{tree}"], OLD_TREE),
            git_reply(&["status", "--porcelain", "--untracked-files=normal"], ""),
        ]
    }

    fn pending_release_lookup(tag: &str) -> String {
        json!({
            "query":"query($owner:String!,$repo:String!,$tag:String!){repository(owner:$owner,name:$repo){release(tagName:$tag){databaseId}}}",
            "variables":{"owner":"x","repo":"y","tag":tag},
        }).to_string()
    }

    #[test]
    fn delivery_hands_off_only_a_written_publication_request() {
        use std::process::Command;

        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let (request, _) = prior_receipts(&root, "ok");
        let version = request["previous"]["version"].as_str().unwrap();
        mock(&root, "gh");
        let mut config = selection_record(&root, "config");
        config["frontend"] = json!("test");
        config["tools"] = json!({"git":"git","gh":"gh"});
        fs::write(root.join("config"), config.to_string()).unwrap();
        let (executable, frontend) = delivery_frontend(&root, "29");
        let mut script = selection_record(&root, "mock.json");
        let mut registration = script["sequence"][3].clone();
        registration["stdin"] = json!({});
        script["sequence"] = json!([registration.clone()]);
        let needs = json!({
            "producer":{"result":"success","outputs":{"artifact_id":"33","run_id":"29","attempt":"1"}},
            "aggregate":{"result":"success","outputs":{"artifact_id":"42","run_id":"29","attempt":"1"}},
        });
        let expected_body = pending_release_lookup(version);

        for (dir, blocked) in [("delivery", false), ("blocked-request", true)] {
            let output = root.join(dir);
            let path = output.join("request-0.json");
            fs::create_dir(root.join("assembled-fixture")).unwrap();
            for name in ["release.json", "tool-linux-x64"] {
                fs::copy(
                    root.join("package").join(name),
                    root.join("assembled-fixture").join(name),
                )
                .unwrap();
            }
            fs::write(root.join("assembled-fixture/install.sh"), b"installer\n").unwrap();

            let mut calls = vec![registration.clone()];
            calls.extend(delivery_source_calls());
            calls.extend(frontend.clone());
            calls.push(json!({"program":"package/tool-linux-x64","args":["assemble","--input",root.join("package"),
                "--output",output.join("release"),"--base-url",format!("https://github.com/x/y/releases/download/{version}"),
                "--curl","curl"],"stdout":"","stderr":"","exit":0,"assemble_fixture":"assembled-fixture"}));
            calls.extend(delivery_source_calls());
            let mut ci = gh_get(
                "repos/x/y/actions/runs/11/attempts/1".into(),
                &json!({"id":11,"run_attempt":1,"workflow_id":1,"path":".github/workflows/check.yml",
                   "repository":{"full_name":"x/y"},"event":"push","head_branch":"dev","head_sha":OLD,
                   "status":"completed","conclusion":"success"}),
            );
            if blocked {
                ci["block_receipt"] = json!(path);
            }
            calls.push(ci);
            if !blocked {
                calls.push(
                    json!({"program":"gh","args":["api","--method","POST","graphql","--input",path],
                    "input_bytes":expected_body,"stdout":"{}","stderr":"","exit":17}),
                );
            }
            script["job"] = json!("deliver");
            script["units"] = json!(calls);
            fs::write(root.join("mock.json"), script.to_string()).unwrap();
            fs::write(root.join("calls"), "0").unwrap();
            let result = Command::new(&executable)
                .env_clear()
                .env("TMPDIR", std::env::temp_dir())
                .env("PATH", &root)
                .env("CHRONO_RELEASE_RUN", "29")
                .env("CHRONO_RELEASE_ATTEMPT", "2")
                .env("CHRONO_RELEASE_JOB", "deliver")
                .env("CHRONO_RELEASE_CHANNEL", "preview")
                .env("CHRONO_RELEASE_SOURCE", OLD)
                .env("CHRONO_RELEASE_CI_RUN_ID", "11")
                .env("CHRONO_RELEASE_CI_ATTEMPT", "1")
                .env("CHRONO_RELEASE_DEPENDENCIES", needs.to_string())
                .current_dir(&root)
                .args([".", dir, "--deliver", "config"])
                .output()
                .unwrap();
            assert_eq!(result.status.code(), Some(2), "{result:?}");
            assert_eq!(
                fs::read_to_string(root.join("calls")).unwrap(),
                if blocked { "11" } else { "12" },
                "{result:?}"
            );
            let expected = if blocked {
                assert!(path.is_dir());
                format!("E_RELEASE_DELIVERY: {}", fs::write(&path, []).unwrap_err())
            } else {
                assert_eq!(fs::read(&path).unwrap(), expected_body.as_bytes());
                "E_RELEASE_PUBLICATION: original GitHub API exited 17: graphql".to_owned()
            };
            assert_eq!(result.stderr, format!("{expected}\n").as_bytes());
            let receipt = selection_record(&output, "receipt.json");
            assert_eq!(receipt["failure"], expected);
            assert!(!output.join("request-1.json").exists());
        }
    }

    fn stable_publication(
        root: &Path,
        calls: &mut Vec<Value>,
        output: &Path,
        origin: &Value,
    ) -> Value {
        let tag = "v1.0.0";
        let combined = root.join("assembled-fixture");
        fs::create_dir(&combined).unwrap();
        let mut manifest = origin.clone();
        manifest["version"] = json!(tag);
        let mut assets = Vec::new();
        for (name, bytes) in [
            ("release.json", serde_json::to_vec(&manifest).unwrap()),
            ("install.sh", b"stable installer\n".to_vec()),
            (
                "tool-linux-x64",
                fs::read(root.join("package/tool-linux-x64")).unwrap(),
            ),
            (
                "tool-macos-arm64",
                fs::read(root.join("earlier-package/tool-macos-arm64")).unwrap(),
            ),
        ] {
            fs::write(combined.join(name), &bytes).unwrap();
            assets.push(json!({"name":name,"state":"uploaded","size":bytes.len(),
                "digest":format!("sha256:{}",sha(&bytes))}));
        }
        calls.push(json!({"program":"delivery/origin/platforms/test/tool-linux-x64",
            "args":["assemble","--from-version",origin["version"],"--version",tag,
                "--input",output.join("origin/platforms/aa"),"--input",output.join("origin/platforms/test"),
                "--output",output.join("release"),"--base-url","https://github.com/x/y/releases/download/v1.0.0",
                "--curl","curl"],"stdout":"","stderr":"","exit":0,"assemble_fixture":"assembled-fixture"}));
        calls.extend(delivery_source_calls());
        calls.push(gh_get(
            "repos/x/y/actions/runs/11/attempts/1".into(),
            &json!({"id":11,"run_attempt":1,"workflow_id":1,"path":".github/workflows/check.yml",
                "repository":{"full_name":"x/y"},"head_branch":"dev","event":"push",
                "head_sha":OLD,"status":"completed","conclusion":"success"}),
        ));
        calls.push(gh_get(
            "repos/x/y/git/ref/heads/main".into(),
            &json!({"ref":"refs/heads/main","object":{"type":"commit","sha":OLD}}),
        ));
        calls.push(json!({"program":"gh",
            "args":["api","--method","POST","graphql","--input",output.join("request-0.json")],
            "input_bytes":pending_release_lookup(tag),
            "stdout":json!({"data":{"repository":{"release":{"databaseId":63}}}}).to_string(),
            "stderr":"","exit":0}));
        let draft = json!({"id":63,"draft":true,"prerelease":false,"tag_name":tag,
            "target_commitish":OLD});
        calls.push(gh_get("repos/x/y/releases/63".into(), &draft));
        let tag_ref = gh_get(
            "repos/x/y/git/ref/tags/v1.0.0".into(),
            &json!({"object":{"type":"commit","sha":OLD}}),
        );
        let inventory = gh_get(
            "repos/x/y/releases/63/assets?per_page=100".into(),
            &json!(assets),
        );
        calls.extend([
            tag_ref.clone(),
            inventory.clone(),
            inventory.clone(),
            tag_ref.clone(),
        ]);
        let note = format!(
            "Source: {OLD}\nLanding CI: 11 attempt 1\nRelease run: https://github.com/x/y/actions/runs/30/attempts/3"
        );
        let patch = json!({"draft":false,"body":note,"make_latest":"true"});
        let mut published = draft;
        published["draft"] = json!(false);
        published["body"] = json!(note);
        calls.push(json!({"program":"gh",
            "args":["api","--method","PATCH","repos/x/y/releases/63","--input",output.join("request-1.json")],
            "input_bytes":patch.to_string(),"stdout":published.to_string(),"stderr":"","exit":0}));
        calls.push(gh_get("repos/x/y/releases/tags/v1.0.0".into(), &published));
        calls.extend([inventory, tag_ref]);
        published
    }

    #[test]
    fn stable_delivery_promotes_the_exact_preview_attempt_and_records_the_result() {
        use std::process::Command;

        for (fault, expected) in [
            ("ok", None),
            (
                "producer attempt",
                Some(
                    "E_RELEASE_PROMOTION: original preview workflow attempt is not successful or has another identity",
                ),
            ),
            (
                "same run",
                Some("E_RELEASE_PROMOTION: preview must be a completed earlier run"),
            ),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let (request, late) = prior_receipts(&root, "ok");
            let previous = &request["previous"];
            earlier_preview_package(&root, &late, previous);
            mock(&root, "gh");
            let mut config = selection_record(&root, "config");
            config["frontend"] = json!("test");
            config["tools"] = json!({"git":"git","gh":"gh"});
            config["packages"]["aa"] =
                json!({"directory":"earlier-package","platform":"macos-arm64"});
            fs::write(root.join("config"), config.to_string()).unwrap();

            let mut script = mixed_preview_snapshots(&root, false);
            for path in [CONFIG, "workflow.json"] {
                let key = json!([
                    "--no-optional-locks",
                    "--no-replace-objects",
                    "--literal-pathspecs",
                    "cat-file",
                    "blob",
                    format!("{OLD_TREE}:{path}")
                ])
                .to_string();
                fs::write(root.join(path), script[&key]["stdout"].as_str().unwrap()).unwrap();
            }
            let (exe, frontend) = delivery_frontend(&root, "30");
            let mut registration = script["sequence"][0].clone();
            registration["stdin"] = json!({});
            let mut calls = vec![registration.clone()];
            calls.extend(delivery_source_calls());
            calls.extend(frontend);
            let output = root.join("delivery");
            let mut published = Value::Null;
            if fault != "same run" {
                append_preview_downloads(
                    &root,
                    &mut calls,
                    None,
                    previous,
                    &[REBUILT_PACKAGE, RETAINED_PACKAGE],
                    "delivery",
                    fault,
                );
                if expected.is_none() {
                    published = stable_publication(
                        &root,
                        &mut calls,
                        &output,
                        &selection_record(&root, "publication-fixture/release/release.json"),
                    );
                }
            }
            script["sequence"] = json!([registration]);
            script["units"] = json!(calls);
            script["job"] = json!("deliver");
            fs::write(root.join("mock.json"), script.to_string()).unwrap();
            let dependencies = json!({"producer":{"result":"success","outputs":{
                "artifact_id":"33","run_id":"30","attempt":"1"}}});
            let out = Command::new(exe)
                .env_clear()
                .env("TMPDIR", std::env::temp_dir())
                .env("PATH", &root)
                .env("CHRONO_RELEASE_RUN", "30")
                .env("CHRONO_RELEASE_ATTEMPT", "3")
                .env("CHRONO_RELEASE_JOB", "deliver")
                .env(
                    "CHRONO_RELEASE_PREVIEW_RUN",
                    if fault == "same run" { "30" } else { "29" },
                )
                .env("CHRONO_RELEASE_PREVIEW_ATTEMPT", "2")
                .env("CHRONO_RELEASE_CHANNEL", "stable")
                .env("CHRONO_RELEASE_VERSION", "v1.0.0")
                .env("CHRONO_RELEASE_SOURCE", OLD)
                .env("CHRONO_RELEASE_CI_RUN_ID", "11")
                .env("CHRONO_RELEASE_CI_ATTEMPT", "1")
                .env("CHRONO_RELEASE_DEPENDENCIES", dependencies.to_string())
                .current_dir(&root)
                .args([".", "delivery", "--deliver", "config"])
                .output()
                .unwrap();
            assert_eq!(
                fs::read_to_string(root.join("calls")).unwrap(),
                calls.len().to_string(),
                "{fault}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let receipt = selection_record(&output, "receipt.json");
            assert_eq!(
                receipt["lineage"],
                json!({
                    "kind":"github","run_id":"30","attempt":"3","job":"deliver"
                })
            );
            assert_eq!(
                receipt["identity"],
                json!({"channel":"stable","version":"v1.0.0",
                "source_commit":OLD,"source_tree":OLD_TREE,"verified_ci":{"run_id":11,"attempt":1}})
            );
            if let Some(error) = expected {
                assert_eq!(out.status.code(), Some(2), "{fault}: {out:?}");
                assert_eq!(out.stderr, format!("{error}\n").as_bytes());
                assert_eq!(receipt["status"], "failed");
                assert_eq!(receipt["failure"], error);
                assert!(receipt.get("result").is_none());
                for absent in ["origin", "release", "request-0.json"] {
                    assert!(!output.join(absent).exists(), "{fault}: {absent}");
                }
                continue;
            }
            assert_eq!(out.status.code(), Some(0), "{out:?}");
            assert!(out.stderr.is_empty());
            assert_eq!(receipt["status"], "passed");
            assert!(receipt.get("failure").is_none());
            assert_eq!(receipt["promotion"]["identity"], *previous);
            assert_eq!(receipt["promotion"]["run"]["run_attempt"], 2);
            assert_eq!(receipt["promotion"]["package_artifacts"]["aa"]["id"], 142);
            assert_eq!(receipt["promotion"]["package_artifacts"]["test"]["id"], 42);
            assert_eq!(receipt["selected"]["aa"]["lineage"]["attempt"], "2");
            assert_eq!(receipt["selected"]["test"]["lineage"]["attempt"], "1");
            assert_eq!(receipt["result"]["release"], published);
            assert_eq!(receipt["result"]["verified_ci"]["id"], 11);
            assert_eq!(receipt["result"]["release_branch"]["object"]["sha"], OLD);
            for name in [
                "install.sh",
                "release.json",
                "tool-linux-x64",
                "tool-macos-arm64",
            ] {
                let path = output.join("release").join(name);
                let bytes = fs::read(&path).unwrap();
                assert_eq!(
                    receipt["result"]["assets"][name],
                    json!({"path":path,"size":bytes.len(),"sha256":sha(&bytes)})
                );
            }
            assert!(!output.join("request-2.json").exists());
        }
    }

    #[test]
    fn automatic_preview_and_manual_plan_consume_the_same_downloaded_originals() {
        for (fault, diagnostic) in [
            ("ok", None),
            (
                "producer attempt",
                Some(
                    "E_RELEASE_PROMOTION: original preview workflow attempt is not successful or has another identity",
                ),
            ),
            (
                "collector attempt",
                Some("E_RELEASE_DELIVERY: current dependency cannot select aggregate"),
            ),
            (
                "platform",
                Some(
                    "E_RELEASE_PROMOTION: original package differs from the public preview binaries",
                ),
            ),
            ("occupied record", None),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let (mut request, report) = prior_receipts(&root, "ok");
            prepare_selection_fixture(&root, OLD);
            let script_path = root.join("mock.json");
            let mut script = selection_record(&root, "mock.json");
            let calls = script["sequence"].as_array_mut().unwrap();
            assert_eq!(calls.len(), 11);
            for (row, unit) in calls[9..].iter_mut().zip(["build", "verify"]) {
                row["stdin"]["directory"] = json!(
                    root.join(RECOVERED_PACKAGE)
                        .join("originals")
                        .join(unit)
                        .join("frontend")
                );
            }
            fs::write(&script_path, script.to_string()).unwrap();
            let (out, receipt) = run_selection(&root, |calls, snapshots| {
                append_released_preview(&root, calls, snapshots, &request["previous"], fault);
            });
            assert!(!root.join("selection/request-0.json").exists());
            if fault != "ok" {
                let exists = std::io::Error::from_raw_os_error(17).to_string();
                assert_eq!(out.status.code(), Some(2), "{fault}: {receipt}");
                assert_eq!(receipt["status"], "failed", "{receipt}");
                assert_eq!(
                    receipt["failure"],
                    diagnostic.unwrap_or(&exists),
                    "{receipt}"
                );
                assert!(!root.join("selection/test.json").exists());
                assert!(!root.join("selection/skipped.json").exists());
                assert!(!root.join(RECOVERED_PACKAGE).join("preview.json").exists());
                assert!(!root.join("selection/test-artifact.json").exists());
                if fault == "occupied record" {
                    assert_eq!(
                        selection_record(&root, "selection/test-run.json")["run_attempt"],
                        2
                    );
                    assert_eq!(
                        fs::read(root.join("selection/test-public.json")).unwrap(),
                        b"prior"
                    );
                } else {
                    assert!(!root.join("selection/test-run.json").exists());
                    assert!(!root.join("selection/test-public.json").exists());
                }
                continue;
            }
            assert_eq!(out.status.code(), Some(0), "{receipt}");
            assert_eq!(receipt["status"], "passed");
            assert!(out.stderr.is_empty(), "{out:?}");
            let automatic = selection_record(&root, "selection/test.json");
            let downloaded = root.join(RECOVERED_PACKAGE);
            assert_eq!(
                fs::read(root.join("selection/test.json")).unwrap(),
                fs::read(downloaded.join("preview.json")).unwrap()
            );
            assert_eq!(
                automatic["jobs"],
                json!({"required":[],"needs_original":["compile","verify_job"]})
            );
            assert!(automatic["recovery_started_ns"].as_u64().unwrap() > 0);
            assert_eq!(
                selection_record(&root, "selection/skipped.json"),
                json!(["compile", "verify_job"])
            );
            assert_eq!(
                selection_record(&root, "selection/test-run.json")["run_attempt"],
                2
            );
            assert_eq!(
                selection_record(&root, "selection/test-artifact.json")["name"],
                "platform-29-1"
            );
            assert_eq!(
                selection_record(&root, "selection/test-public.json")["id"],
                41
            );
            for (unit, job) in [("build", "compile"), ("verify", "verify_job")] {
                let bytes =
                    fs::read(downloaded.join("originals").join(unit).join("receipt.json")).unwrap();
                assert_eq!(
                    automatic["validated_originals"][job],
                    json!({
                        "selection":report["selected"][unit],"receipt_sha256":sha(&bytes),
                        "release":request["previous"],"collector":request["previous_package"]["selection"]
                    })
                );
            }

            let mut config = selection_record(&root, "config");
            config["packages"]["test"]["directory"] = json!(RECOVERED_PACKAGE);
            fs::write(root.join("config"), config.to_string()).unwrap();
            request["collection"] = json!("direct");
            request["intervening"] = json!([]);
            for (key, name) in [
                ("run", "run"),
                ("artifact", "artifact"),
                ("release", "public"),
            ] {
                request["previous_package"][key] = json!(format!("selection/test-{name}.json"));
            }
            fs::write(&script_path, script.to_string()).unwrap();
            fs::write(root.join("calls"), "0").unwrap();
            let plan = invoke(&root, &request);
            assert_eq!(plan.status.code(), Some(0), "{plan:?}");
            assert!(plan.stdout.is_empty() && plan.stderr.is_empty(), "{plan:?}");
            assert_eq!(fs::read_to_string(root.join("calls")).unwrap(), "11");
            let manual = selection_record(&root, OUTPUT);
            for key in [
                "schema",
                "current",
                "previous",
                "platform",
                "jobs",
                "validated_originals",
            ] {
                assert_eq!(manual[key], automatic[key], "{key}");
            }
            let original = fs::read(root.join(OUTPUT)).unwrap();
            fs::write(root.join("calls"), "0").unwrap();
            let repeated = invoke(&root, &request);
            assert_eq!(repeated.status.code(), Some(2), "{repeated:?}");
            assert!(repeated.stdout.is_empty(), "{repeated:?}");
            assert!(
                String::from_utf8_lossy(&repeated.stderr).contains("File exists"),
                "{repeated:?}"
            );
            assert_eq!(fs::read_to_string(root.join("calls")).unwrap(), "11");
            assert_eq!(fs::read(root.join(OUTPUT)).unwrap(), original);
        }
    }

    fn mixed_preview_snapshots(root: &Path, owner_only: bool) -> Value {
        const EARLY_PROFILE: &str = ".chrono-harness/ci/early-profile.json";
        let early_script = json!({"id":"early-frontend"});
        let mut script = selection_record(root, "mock.json");
        let blob = |tree, path| {
            json!([
                "--no-optional-locks",
                "--no-replace-objects",
                "--literal-pathspecs",
                "cat-file",
                "blob",
                format!("{tree}:{path}")
            ])
            .to_string()
        };
        let read = |script: &Value, tree, path| -> Value {
            serde_json::from_str(script[&blob(tree, path)]["stdout"].as_str().unwrap()).unwrap()
        };
        for tree in [OLD_TREE, NEW_TREE] {
            let mut recipe = read(&script, tree, CONFIG);
            let mut early_frontend = recipe["native_frontends"]["test"].clone();
            early_frontend["job"] = json!("early_producer");
            early_frontend["bootstrap_profile"] = json!(EARLY_PROFILE);
            recipe["native_frontends"]["aa"] = early_frontend;
            recipe["native_jobs"]["aa"] = json!({
                "build":"early_compile","verify":"early_verify","collect":"early_aggregate"
            });

            let mut workflow = read(&script, tree, WORKFLOW);
            workflow["env"] = json!({"RELEASE_SCOPE":"preview"});
            workflow["jobs"]["early_producer"] = json!({"runs-on":"macos-latest"});
            workflow["jobs"]["early_compile"] =
                json!({"needs":["early_producer"],"runs-on":"macos-latest"});
            workflow["jobs"]["early_verify"] =
                json!({"needs":["early_compile"],"runs-on":"macos-latest"});
            workflow["jobs"]["early_aggregate"] =
                json!({"needs":["early_compile","early_verify"],"runs-on":"macos-latest"});
            let mut publication = read(&script, tree, "workflow.json");
            publication["jobs"]
                .as_array_mut()
                .unwrap()
                .push(json!({"id":"early_aggregate","artifact_name":"early-platform"}));
            let mut projects = read(&script, tree, "registry");
            projects["scripts"]
                .as_array_mut()
                .unwrap()
                .push(early_script.clone());
            let binding = if tree == NEW_TREE && !owner_only {
                "early-new"
            } else {
                "early-old"
            };
            for (path, value) in [
                (CONFIG, recipe),
                (WORKFLOW, workflow),
                ("workflow.json", publication),
                ("registry", projects),
                (
                    EARLY_PROFILE,
                    json!({"tool_bindings_registry":"early-bindings",
                    "projects":"registry","operations":["bootstrap-early"]}),
                ),
                ("early-bindings", json!({"check":binding})),
            ] {
                let mode = json!([
                    "--no-optional-locks",
                    "--no-replace-objects",
                    "--literal-pathspecs",
                    "ls-tree",
                    "--format=%(objectmode)",
                    tree,
                    "--",
                    path
                ])
                .to_string();
                script[&mode] = json!({"program":"git","stdout":"100644\n","exit":0,"stderr":""});
                script[&blob(tree, path)] = git_reply(&[], &value.to_string());
            }
        }
        for row in script["sequence"].as_array_mut().unwrap() {
            if let Some(scripts) = row
                .get_mut("stdin")
                .and_then(|input| input.get_mut("scripts"))
                .and_then(Value::as_array_mut)
            {
                scripts.push(early_script.clone());
            }
            if row["args"] == json!(["execution-methods"]) {
                let mut methods: Value =
                    serde_json::from_str(row["stdout"].as_str().unwrap()).unwrap();
                methods["bootstrap-early"] = json!([{"owner":"script:early-frontend",
                    "operation":"bootstrap-early","tool":"check","argv":[]}]);
                row["stdout"] = json!(methods.to_string());
            }
        }
        script
    }

    fn earlier_preview_package(root: &Path, late: &Value, previous: &Value) {
        use super::installation_original as store;

        let dir = root.join(REBUILT_PACKAGE.directory);
        fs::create_dir(&dir).unwrap();
        let binary = store(&dir, "tool-macos-arm64", b"early platform binary");
        let manifest = json!({"schema":"chrono-release/v1","version":previous["version"],
            "source_commit":OLD,"source_tree":OLD_TREE,"platforms":{"macos-arm64":{"tool":{
                "file":binary["path"],"size":binary["size"],"sha256":binary["sha256"]}}}});
        let manifest = store(
            &dir,
            "release.json",
            &serde_json::to_vec(&manifest).unwrap(),
        );
        let stream = store(&dir, "stream", b"");
        let mut collector = late.clone();
        collector["lineage"]["job"] = json!(REBUILT_PACKAGE.collector);
        collector["lineage"]["attempt"] = json!("2");
        collector["context"]["system"] = json!("Darwin");
        collector["context"]["machine"] = json!("arm64");
        collector["package"] =
            json!({"release_sha256":manifest["sha256"],"assets":{"tool":binary}});
        collector["processes"] = json!([{"exit_code":0,"stdout":stream,"stderr":stream}]);
        // This platform's old package is valid, with no per-unit files to reuse.
        collector["originals"] = json!({"build":{},"verify":{}});
        collector["assets"] = json!({});
        collector["selected"] = json!({
            "build":{"job":"early_compile","artifact_id":"131","run_id":"29","attempt":"2"},
            "verify":{"job":"early_verify","artifact_id":"132","run_id":"29","attempt":"2"}
        });
        let needs = |id| json!({"result":"success","outputs":{"artifact_id":id,"run_id":"29","attempt":"2"}});
        let input = json!({"early_compile":needs("131"),"early_verify":needs("132"),"early_producer":needs("133")});
        collector["dependency_input"] = store(&dir, "needs", &serde_json::to_vec(&input).unwrap());
        fs::write(dir.join("receipt.json"), collector.to_string()).unwrap();
    }

    #[test]
    fn mixed_preview_reuses_the_later_package_in_both_entrypoints() {
        for (owner_only, blocked) in [(false, false), (true, false), (false, true)] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let (mut request, report) = prior_receipts(&root, "ok");
            earlier_preview_package(&root, &report, &request["previous"]);
            prepare_selection_fixture(&root, OLD);
            if owner_only {
                landing(
                    &root,
                    "direct",
                    33,
                    CURRENT,
                    OLD,
                    "script:early-frontend",
                    (&[], &sha(b"[]")),
                );
            }
            let mut config = selection_record(&root, "config");
            config["packages"]["aa"] =
                json!({"directory":"earlier-package","platform":"macos-arm64"});
            fs::write(root.join("config"), config.to_string()).unwrap();

            let path = root.join("mock.json");
            let mut script = mixed_preview_snapshots(&root, owner_only);
            let rows = script["sequence"].as_array_mut().unwrap();
            assert_eq!(rows.len(), 11);
            for (row, unit) in rows[9..].iter_mut().zip(["build", "verify"]) {
                row["stdin"]["directory"] = json!(
                    root.join(RECOVERED_PACKAGE)
                        .join("originals")
                        .join(unit)
                        .join("frontend")
                );
            }
            let before = [&rows[0], &rows[1], &rows[2], &rows[2]].map(Value::clone);
            let after = [&rows[3], &rows[4], &rows[5], &rows[5]].map(Value::clone);
            let retained_reads = rows[9..].to_vec();
            fs::write(&path, script.to_string()).unwrap();
            let (out, receipt) = run_selection(&root, |calls, snapshots| {
                fixed_previous(calls, snapshots);
                for _ in 0..2 {
                    calls.extend_from_slice(&before);
                    calls.extend_from_slice(&after);
                }
                append_preview_downloads(
                    &root,
                    calls,
                    Some(&before[0]),
                    &request["previous"],
                    &[REBUILT_PACKAGE, RETAINED_PACKAGE],
                    "selection",
                    "ok",
                );
                if blocked {
                    calls.last_mut().unwrap()["occupied_archive"] =
                        json!("selection/test-public.json");
                }
                calls.extend_from_slice(&before);
                if !blocked {
                    calls.extend_from_slice(&before);
                    calls.extend_from_slice(&retained_reads);
                }
            });
            assert!(!root.join("selection/request-0.json").exists());
            let early = selection_record(&root, "selection/aa.json");
            assert_eq!(early["platform"], "aa");
            assert_eq!(
                early["jobs"],
                json!({"required":["early_compile","early_verify"],"needs_original":[]})
            );
            assert_eq!(early["validated_originals"], json!({}));
            let recovered_early = "selection/origin/platforms/aa";
            assert!(!root.join(recovered_early).join("preview.json").exists());
            assert_eq!(
                selection_record(&root, "selection/aa-artifact.json")["id"],
                142
            );
            assert_eq!(
                selection_record(&root, "selection/aa-artifact.json")["name"],
                "early-platform-29-2"
            );
            assert_eq!(
                selection_record(&root, "selection/aa-public.json")["id"],
                41
            );
            assert_eq!(
                selection_record(&root, "selection/aa-run.json")["run_attempt"],
                2
            );
            assert_eq!(
                selection_record(&root, "selection/test-run.json")["run_attempt"],
                2
            );
            let downloaded = root.join(RECOVERED_PACKAGE);
            if blocked {
                let exists = std::io::Error::from_raw_os_error(17).to_string();
                assert_eq!(out.status.code(), Some(2), "{receipt}");
                assert_eq!(out.stderr, format!("{exists}\n").as_bytes());
                assert_eq!(receipt["status"], "failed");
                assert_eq!(receipt["failure"], exists);
                assert_eq!(
                    fs::read(root.join("selection/test-public.json")).unwrap(),
                    b"prior"
                );
                for absent in [
                    "selection/test-artifact.json",
                    "selection/test.json",
                    "selection/skipped.json",
                ] {
                    assert!(!root.join(absent).exists(), "{absent}");
                }
                assert!(downloaded.join("receipt.json").exists());
                assert!(!downloaded.join("preview.json").exists());
                continue;
            }
            assert_eq!(out.status.code(), Some(0), "{receipt}");
            assert!(out.stderr.is_empty(), "{out:?}");
            assert_eq!(receipt["status"], "passed");
            let late = selection_record(&root, "selection/test.json");
            assert!(receipt.get("result").is_none());
            assert!(receipt.get("failure").is_none());
            assert_eq!(late["current"], request["current"]);
            assert_eq!(late["platform"], "test");
            assert_eq!(
                late["jobs"],
                json!({"required":[],"needs_original":["compile","verify_job"]})
            );
            assert_eq!(early["recovery_started_ns"], late["recovery_started_ns"]);
            assert!(late["recovery_started_ns"].as_u64().unwrap() > 0);
            assert_eq!(
                fs::read(downloaded.join("preview.json")).unwrap(),
                fs::read(root.join("selection/test.json")).unwrap()
            );
            assert_eq!(
                selection_record(&root, "selection/skipped.json"),
                json!(["compile", "verify_job"])
            );
            assert_eq!(
                selection_record(&root, "selection/test-artifact.json")["id"],
                42
            );
            assert_eq!(
                selection_record(&root, "selection/test-artifact.json")["name"],
                "platform-29-1"
            );
            assert_eq!(
                selection_record(&root, "selection/test-public.json")["id"],
                41
            );
            for (unit, job) in [("build", "compile"), ("verify", "verify_job")] {
                let original =
                    fs::read(downloaded.join("originals").join(unit).join("receipt.json")).unwrap();
                assert_eq!(
                    late["validated_originals"][job],
                    json!({
                        "selection":report["selected"][unit],"receipt_sha256":sha(&original),
                        "release":request["previous"],"collector":request["previous_package"]["selection"]
                    })
                );
            }
            assert_eq!(late["validated_originals"].as_object().unwrap().len(), 2);

            config["packages"]["aa"]["directory"] = json!(recovered_early);
            config["packages"]["test"]["directory"] = json!(RECOVERED_PACKAGE);
            fs::write(root.join("config"), config.to_string()).unwrap();
            request["collection"] = json!("direct");
            request["intervening"] = json!([]);
            let manual = |request: &Value, name: &str, prefix: &str, failure: Option<&str>| {
                fs::write(root.join("request"), request.to_string()).unwrap();
                fs::write(root.join("calls"), "0").unwrap();
                let out = cli(
                    &root,
                    ".",
                    &[name, "--plan-preview", "config", "request"],
                    b"",
                );
                assert!(out.stdout.is_empty(), "{out:?}");
                assert_eq!(
                    fs::read_to_string(root.join("calls")).unwrap(),
                    prefix,
                    "{out:?}"
                );
                if let Some(error) = failure {
                    assert_eq!(out.status.code(), Some(2), "{out:?}");
                    assert_eq!(out.stderr, format!("{error}\n").as_bytes());
                    assert!(!root.join(name).exists());
                } else {
                    assert_eq!(out.status.code(), Some(0), "{out:?}");
                    assert!(out.stderr.is_empty(), "{out:?}");
                }
            };
            let mut calls = before.to_vec();
            calls.extend_from_slice(&after);
            calls.extend_from_slice(&before);
            calls.extend(retained_reads);
            script["sequence"] = json!(calls);
            fs::write(&path, script.to_string()).unwrap();
            for (platform, automatic, prefix) in [("aa", &early, "8"), ("test", &late, "14")] {
                let mut plan = request.clone();
                plan["platform"] = json!(platform);
                if platform == "aa" {
                    plan["previous_package"]["selection"] = json!({"job":"early_aggregate","artifact_id":"142","run_id":"29","attempt":"2"});
                }
                for (field, suffix) in [
                    ("run", "run"),
                    ("artifact", "artifact"),
                    ("release", "public"),
                ] {
                    plan["previous_package"][field] =
                        json!(format!("selection/{platform}-{suffix}.json"));
                }
                let output = format!("manual-{platform}.json");
                manual(&plan, &output, prefix, None);
                let written = selection_record(&root, &output);
                for key in [
                    "schema",
                    "current",
                    "previous",
                    "platform",
                    "jobs",
                    "validated_originals",
                ] {
                    assert_eq!(written[key], automatic[key], "{platform} {key}");
                }
                if platform == "test" {
                    plan["previous_package"]["artifact"] = json!("selection/aa-artifact.json");
                    manual(
                        &plan,
                        "wrong-platform.json",
                        "12",
                        Some("previous platform artifact differs from the fixed selection"),
                    );
                }
            }
        }
    }

    #[test]
    fn previous_build_checks_each_member_before_consumption() {
        for fault in ["selection", "identity", "digest", "mode"] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let (request, _) = prior_receipts(&root, fault);
            rejected(
                &root,
                &request,
                "previous platform member differs from its producer: tool",
                "10",
            );
        }
    }

    #[test]
    fn previous_frontend_and_receipt_fail_before_asset_checks() {
        for (fault, first, calls) in [
            (
                "frontend",
                "previous unit consumed another platform frontend",
                "10",
            ),
            (
                "query",
                "bootstrap original report exited 7: failed query",
                "10",
            ),
            (
                "pin",
                "retained receipt differs from its original collector",
                "11",
            ),
            (
                "declared",
                "original receipt disagrees with previous collector: compile",
                "10",
            ),
            (
                "consumer",
                "E_RELEASE_RECEIPT: verification staging phase, file membership or identity differs",
                "11",
            ),
            (
                "duplicate-staged-file",
                "E_RELEASE_RECEIPT: verification staging phase, file membership or identity differs",
                "11",
            ),
            (
                "usage-and-staging",
                "E_RELEASE_RECEIPT: selected binary or producer lineage changed after verification",
                "11",
            ),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let (request, _) = prior_receipts(&root, fault);
            rejected(&root, &request, first, calls);
        }
    }

    #[test]
    fn previous_frontend_requires_its_original_before_query_and_its_producer_before_tools() {
        let changed = "original process/input bytes changed";
        let different = "original unit producer differs from selected frontend";
        for (fault, first, calls) in [
            (
                "frontend-alias",
                "missing original frontend metadata reference",
                "9",
            ),
            ("frontend-digest", changed, "9"),
            ("frontend-digest-query", changed, "9"),
            ("frontend-mode", different, "11"),
            ("frontend-mode-tools", different, "11"),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let (request, _) = prior_receipts(&root, fault);
            rejected(
                &root,
                &request,
                &format!("E_RELEASE_RECEIPT: {first}"),
                calls,
            );
        }
    }
    #[test]
    fn previous_units_require_exact_tools_and_only_declared_compilers() {
        for (fault, first, calls) in [
            ("extra-tool", "selected executable membership differs", "10"),
            (
                "different-tools",
                "execution/toolchain tool observations differ",
                "10",
            ),
            (
                "duplicate-install",
                "missing or repeated original toolchain-install invocation",
                "10",
            ),
            (
                "extra-check-tool",
                "selected executable membership differs",
                "11",
            ),
            (
                "missing-check-tool",
                "selected executable membership differs",
                "11",
            ),
            (
                "wrong-tool",
                "selected verification action tool differs",
                "11",
            ),
            (
                "null-toolchain",
                "undeclared Rust toolchain execution",
                "11",
            ),
            (
                "toolchain-install",
                "undeclared Rust toolchain execution",
                "11",
            ),
            (
                "compiler-version",
                "undeclared Rust toolchain execution",
                "11",
            ),
            (
                "compiler-executable",
                "undeclared Rust toolchain execution",
                "11",
            ),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let (request, _) = prior_receipts(&root, fault);
            rejected(
                &root,
                &request,
                &format!("E_RELEASE_RECEIPT: {first}"),
                calls,
            );
        }
    }
    #[test]
    fn previous_units_require_unique_phases_exact_arguments_and_raw_clean_output() {
        for (fault, first, calls) in [
            (
                "duplicate-source",
                "missing or repeated original source-final invocation",
                "10",
            ),
            (
                "duplicate-build",
                "missing or repeated original build invocation",
                "10",
            ),
            (
                "extended-build",
                "original registered invocation differs",
                "10",
            ),
            (
                "truncated-source",
                "original registered invocation differs",
                "10",
            ),
            (
                "dirty-status",
                "selected source has no original clean observation",
                "10",
            ),
            ("non-array", "original registered invocation differs", "11"),
            (
                "wrong-operation",
                "original verification operation differs",
                "11",
            ),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let (request, _) = prior_receipts(&root, fault);
            rejected(
                &root,
                &request,
                &format!("E_RELEASE_RECEIPT: {first}"),
                calls,
            );
        }
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let (request, _) = prior_receipts(&root, "source-padding");
        let out = invoke(&root, &request);
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        assert!(out.stdout.is_empty() && out.stderr.is_empty());
        assert_eq!(fs::read_to_string(root.join("calls")).unwrap(), "11");
        assert!(root.join(OUTPUT).is_file());
    }

    #[test]
    fn previous_verified_units_deliver_both_original_receipts() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let (request, report) = prior_receipts(&root, "ok");
        let out = invoke(&root, &request);
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        assert!(out.stdout.is_empty() && out.stderr.is_empty());
        assert_eq!(fs::read_to_string(root.join("calls")).unwrap(), "11");
        let plan: Value = serde_json::from_slice(&fs::read(root.join(OUTPUT)).unwrap()).unwrap();
        let mut wanted = json!({});
        for (unit, job) in [("build", "compile"), ("verify", "verify_job")] {
            let bytes = fs::read(
                root.join("package/originals")
                    .join(unit)
                    .join("receipt.json"),
            )
            .unwrap();
            wanted[job] = json!({"selection":report["selected"][unit],"receipt_sha256":sha(&bytes),
                "release":request["previous"],"collector":request["previous_package"]["selection"]});
        }
        assert_eq!(plan["validated_originals"], wanted);
    }

    #[test]
    fn retained_package_gates_validation_on_its_own_old_snapshot() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let (mut request, _) = prior_receipts(&root, "ok");
        request["previous_package"]["run"] = json!("unavailable-run");
        let path = root.join("mock.json");
        let mut script: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        let query = &mut script["sequence"][7];
        assert_eq!(query["args"], json!(["test-owners"]));
        assert_eq!(query["stdin"]["projects"][0]["id"], "legacy");
        query["exit"] = json!(7);
        query["stdout"] = json!("");
        query["stderr"] = json!("retained test-owners failed\n");
        fs::write(path, script.to_string()).unwrap();
        rejected(&root, &request, "retained test-owners failed", "8");
    }

    // Deliver the selected plan through native needs. The production CLI
    // runs from its selected frontend, with Rust doubles for all commands.
    fn recover_unit(fault: &str, collection: bool, error: Option<&str>) {
        use std::{os::unix::fs::PermissionsExt, process::Command};
        let rejected_plan = fault.starts_with("plan-");
        let mixed = matches!(fault, "mixed" | "overdue");
        let metadata_fault = fault.starts_with("metadata-");
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().canonicalize().unwrap();
        let (request, report) = prior_receipts(&root, "ok");
        fs::copy(
            root.join("config"),
            root.join(".chrono-harness/release/delivery.json"),
        )
        .unwrap();
        let mut recipe: Value =
            serde_json::from_slice(&fs::read(root.join(CONFIG)).unwrap()).unwrap();
        recipe["tools"]["git"] = json!("git");
        recipe["verification_consumers"]["verify"] =
            json!({"need":"check selected tool","release_assets":["tool"]});
        fs::write(root.join(CONFIG), recipe.to_string()).unwrap();
        fs::write(root.join("Cargo.toml"), "").unwrap();
        fs::write(root.join("unused"), "check").unwrap();
        fs::set_permissions(root.join("unused"), fs::Permissions::from_mode(0o755)).unwrap();

        let front = root.join("frontend");
        fs::create_dir_all(&front).unwrap();
        let exe = front.join("release");
        fs::copy(
            std::env::var_os("CHRONO_HOST_RELEASE_TEST_EXE").unwrap(),
            &exe,
        )
        .unwrap();
        let packed =
            chrono_host_release::transport::pack(&front, "release", &front.join("executable.tar"))
                .unwrap();
        let source = json!({"commit":CURRENT,"tree":NEW_TREE,"dirty":false,"error":null});
        let platform = json!({"system":"Linux","machine":"x64"});
        let raw = if metadata_fault { "{\n }\n" } else { "{}" };
        let manifest = json!({"schema":"chrono-release-frontend/v1",
            "lineage":{"kind":"github","job":"producer","run_id":"42","attempt":"1"},
            "system":"Linux","machine":"x64","source":source,
            "executable":packed.executable.receipt("release"),"archive":packed.archive.receipt(),
            "bootstrap":super::installation_original(&front,"original.json",raw.as_bytes())});
        fs::write(front.join("frontend.json"), manifest.to_string()).unwrap();
        let path = ".chrono-harness/bin/chrono-host-release";
        let summary = json!({"destinations":[path],"installed":[{"path":path,"sha256":packed.executable.sha256}],"streams":[]});
        let bootstrap = |input: Value, output: Value| {
            json!({"program":"chrono-host-bootstrap","args":["original-report-v1"],
            "stdin":input,"stdout":output.to_string(),"stderr":"","exit":0})
        };
        let frames = [
            ("a-stream", &b"original\0stdout\n"[..]),
            ("z-stream", &b"original stderr\n"[..]),
        ];
        let mut streams = if metadata_fault || mixed {
            frames
                .map(|(path, bytes)| super::installation_original(&front, path, bytes))
                .to_vec()
        } else {
            Vec::new()
        };
        match fault {
            "metadata-missing" => {
                streams[0]["path"] = json!(17);
                streams[0]["other"] = json!("a-stream");
            }
            "metadata-duplicate" => streams[0] = manifest["bootstrap"].clone(),
            "metadata-original" => {
                streams[0] = manifest["bootstrap"].clone();
                streams[0]["sha256"] = json!("0".repeat(64));
            }
            "metadata-changed" => streams[0]["extra"] = json!("not emitted by retention"),
            _ => {}
        }
        let mut stream_reply =
            bootstrap(json!({"operation":"streams","report":raw}), json!(streams));
        if fault == "metadata-occupied" {
            stream_reply["block_receipt"] = json!("../result/frontend");
        }
        fs::copy(
            root.join("chrono-host-bootstrap"),
            front.join("chrono-host-bootstrap"),
        )
        .unwrap();
        fs::write(
            front.join("mock.json"),
            json!({"sequence":[stream_reply]}).to_string(),
        )
        .unwrap();
        fs::write(front.join("calls"), "0").unwrap();
        let job = if fault == "plan-job" {
            "other"
        } else if collection {
            "aggregate"
        } else {
            "verify_job"
        };
        let git = |args: &[&str], out: &str| json!({"program":"git","args":args,"stdout":out,"stderr":"","exit":0});
        let head = git(&["rev-parse", "HEAD"], CURRENT);
        let tree = git(&["rev-parse", "HEAD^{tree}"], NEW_TREE);
        let clean = git(&["status", "--porcelain", "--untracked-files=normal"], "");
        let mut calls = vec![
            head.clone(),
            tree.clone(),
            clean.clone(),
            bootstrap(json!({"operation":"platform"}), platform.clone()),
            bootstrap(
                json!({"operation":"retained","profile":PROFILE,"platform":platform,"source":source,
                "report":raw,"directory":front,"revision":null}),
                summary,
            ),
        ];
        if !metadata_fault && (collection || error.is_none()) {
            calls.push(git(
                &["--literal-pathspecs", "ls-files", "-z", "--", "bin/tool"],
                "",
            ));
        }
        if error.is_none() || mixed {
            calls.extend([
                json!({"program":"unused","args":[],"stdout":"verified","stderr":"","exit":0}),
                clean,
                head,
                tree,
            ]);
        }
        if rejected_plan {
            // Only the source observations precede recovery selection.
            calls.truncate(3);
        }
        let script_streams = |dir: &Path| {
            fs::copy(
                front.join("chrono-host-bootstrap"),
                dir.join("chrono-host-bootstrap"),
            )
            .unwrap();
            let reply = if dir == root.join("verify-out/frontend") {
                stream_reply.clone()
            } else {
                bootstrap(json!({"operation":"streams","report":"{}"}), json!([]))
            };
            fs::write(
                dir.join("mock.json"),
                json!({"sequence":[reply]}).to_string(),
            )
            .unwrap();
            fs::write(dir.join("calls"), "0").unwrap();
        };
        if fault == "clock" || fault == "late-copy" || mixed {
            script_streams(&root.join("package/originals/build/frontend"));
            if !mixed {
                calls.last_mut().unwrap()["block_receipt"] = json!("result/release-plan.json");
                script_streams(&root.join("package/originals/verify/frontend"));
            }
        }
        let mut script = json!({"job":job,"units":calls});
        let methods =
            json!({"check":[{"owner":"owner","operation":"check","tool":"check","argv":[]}]});
        script[json!(["execution-methods"]).to_string()] =
            json!({"stdin":{},"stdout":methods.to_string(),"stderr":"","exit":0});
        fs::write(root.join("mock.json"), script.to_string()).unwrap();

        let package = root.join("package");
        let member = package.join("tool-linux-x64");
        if matches!(fault, "link" | "identity") {
            fs::rename(&member, package.join("same-bytes")).unwrap();
            std::os::unix::fs::symlink("same-bytes", &member).unwrap();
        } else if fault == "bytes" {
            fs::write(&member, b"Tool").unwrap();
        }
        let mut origins = json!({});
        let mut needs = json!({"producer":{"result":"success","outputs":{"artifact_id":"41","run_id":"42","attempt":"1"}}});
        let mut expected = Value::Null;
        let mut verifier = Value::Null;
        for (id, name) in [("build", "compile"), ("verify", "verify_job")] {
            if id == "verify" && (!collection || mixed) {
                continue;
            }
            let file = package.join("originals").join(id).join("receipt.json");
            let mut row: Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
            if id == "build" {
                row["transport"] = json!({"path":"original.tar"});
                match fault {
                    "path" => {
                        row["assets"]["tool"]["path"] = json!("out/other");
                        row["assets"]["tool"]["sha256"] = Value::Null;
                    }
                    "identity" => row["assets"]["tool"]["sha256"] = Value::Null,
                    "unit" => row["unit"]["id"] = json!("other"),
                    "kind" => row["lineage"]["kind"] = json!("local"),
                    "job" => row["lineage"]["job"] = json!("verify_job"),
                    "run" => row["lineage"]["run_id"] = json!(29),
                    "extra" => row["lineage"]["unexpected"] = json!("other"),
                    "retain" => row["dependency_input"] = Value::Null,
                    "release" => {
                        row["context"]["release_identity"]["source_tree"] = json!(NEW_TREE)
                    }
                    _ => (),
                }
            } else if fault == "attempt" {
                row["lineage"]["attempt"] = json!("2");
            } else if matches!(fault, "retain" | "clock" | "late-copy") {
                row["assets"]["tool"] = expected.clone();
                if fault == "late-copy" {
                    row["dependency_input"] = Value::Null;
                }
            }
            let bytes = if fault == "decode" {
                "{".to_string()
            } else {
                row.to_string()
            };
            fs::write(file, &bytes).unwrap();
            let digest = if matches!(fault, "digest" | "decode") {
                "0".repeat(64)
            } else {
                sha(bytes.as_bytes())
            };
            let selected = &report["selected"][id];
            origins[name] = json!({"selection":selected,"receipt_sha256":digest,
                "release":request["previous"],"collector":request["previous_package"]["selection"]});
            needs[name] = json!({"result":"skipped","outputs":{}});
            if id == "build" {
                expected = json!({"selection":selected,"receipt_sha256":digest,"transport":{"path":"original.tar"},
                    "identity":{"path":"out/tool","mode":493,"sha256":sha(b"tool"),"size":4,"error":null}});
            } else if matches!(fault, "retain" | "clock" | "late-copy") {
                verifier = json!({"selection":selected,"receipt_sha256":digest});
            }
        }
        let mut plan = json!({"schema":"chrono-release-preview-plan/v1","platform":"test",
            "current":request["current"],"recovery_started_ns":1,"validated_originals":origins});
        match fault {
            "clock" => plan["recovery_started_ns"] = json!(37),
            "filter" => {
                // A plan can also contain another consumer's producers.
                for job in ["a", "z"] {
                    plan["validated_originals"][job] = origins["compile"].clone();
                    plan["validated_originals"][job]["selection"]["job"] = json!(job);
                }
            }
            "plan-package" => {
                let path = root.join(".chrono-harness/release/delivery.json");
                let mut config: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
                config["packages"] = json!({});
                fs::write(path, config.to_string()).unwrap();
            }
            "plan-schema" => plan["schema"] = json!("other"),
            "plan-platform" => plan["platform"] = json!("linux-x64"),
            "plan-current" => plan["current"]["verified_ci"]["attempt"] = json!(2),
            "plan-origins" => plan["validated_originals"]["unneeded"] = Value::Null,
            // Membership is by key. A frontend is present but cannot serve as
            // a retained business job. Dependency selection must see it.
            "plan-overlap" => {
                plan["validated_originals"]["producer"] = origins["compile"].clone();
                plan["validated_originals"]["producer"]["selection"]["job"] = json!("producer");
            }
            "plan-start" => plan["recovery_started_ns"] = json!(0),
            "plan-type" => plan["recovery_started_ns"] = json!("1"),
            _ => (),
        }
        if matches!(fault, "plan-current" | "plan-origins") {
            plan["recovery_started_ns"] = Value::Null;
        }
        let plan = if matches!(fault, "plan-pin" | "plan-json") {
            "{".to_string()
        } else {
            plan.to_string()
        };
        fs::write(package.join("preview.json"), &plan).unwrap();
        needs["producer"]["outputs"]["preview_sha256"] = json!(sha(plan.as_bytes()));
        match fault {
            "plan-needs" => needs = json!([]),
            "plan-job" => needs["producer"] = Value::Null,
            "plan-front" => needs["producer"]["outputs"] = json!({}),
            "plan-newer" => needs["producer"]["outputs"]["attempt"] = json!("2"),
            "plan-missing" => needs["producer"]["outputs"]["preview_sha256"] = Value::Null,
            "plan-pin" => needs["producer"]["outputs"]["preview_sha256"] = json!("0".repeat(64)),
            _ => (),
        }
        let mut cli = Command::new(&exe);
        cli.env_clear()
            .env("TMPDIR", std::env::temp_dir())
            .current_dir(&root)
            .env("PATH", &root)
            .env("CHRONO_RELEASE_CHANNEL", "preview")
            .env("CHRONO_RELEASE_SOURCE", CURRENT)
            .env("CHRONO_RELEASE_CI_RUN_ID", "33")
            .env("CHRONO_RELEASE_CI_ATTEMPT", "1")
            .env("CHRONO_RELEASE_RUN", "42")
            .env("CHRONO_RELEASE_ATTEMPT", "1")
            .env("CHRONO_RELEASE_JOB", job)
            .env("CHRONO_RELEASE_DEPENDENCIES", needs.to_string());
        let mut measured = 37;
        if mixed {
            // Produce the fresh verifier receipt with the selected build. A
            // later collector attempt can receive this earlier verifier job.
            script["job"] = json!("verify_job");
            fs::write(root.join("mock.json"), script.to_string()).unwrap();
            let mut check = Command::new(&exe);
            check.env_clear().current_dir(&root);
            for (name, value) in cli.get_envs() {
                check.env(name, value.unwrap());
            }
            let out = check
                .env("CHRONO_RELEASE_JOB", "verify_job")
                .args([".", "verify-out", "--unit", "verify"])
                .output()
                .unwrap();
            assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
            assert_eq!(
                out.stdout,
                format!("{CURRENT}{NEW_TREE}verified{CURRENT}{NEW_TREE}").as_bytes()
            );
            assert_eq!(
                fs::read_to_string(root.join("calls")).unwrap(),
                calls.len().to_string()
            );
            for dir in ["out", "bin"] {
                fs::rename(root.join(dir), root.join(format!("verify-{dir}-saved"))).unwrap();
            }
            let raw = fs::read(root.join("verify-out/receipt.json")).unwrap();
            let check: Value = serde_json::from_slice(&raw).unwrap();
            assert_eq!(check["status"], "passed");
            let start = check["started_ns"].as_u64().unwrap();
            let end = check["finished_ns"].as_u64().unwrap();
            assert!(end > start && start > 37);
            let mut decision: Value = serde_json::from_str(&plan).unwrap();
            let recovery = if fault == "overdue" { 37 } else { end };
            measured = if fault == "overdue" { 37 } else { start };
            decision["recovery_started_ns"] = json!(recovery);
            let bytes = decision.to_string();
            fs::write(package.join("preview.json"), &bytes).unwrap();
            needs["producer"]["outputs"]["preview_sha256"] = json!(sha(bytes.as_bytes()));
            needs["verify_job"] = json!({"result":"success","outputs":{"artifact_id":"43","run_id":"42","attempt":"1"}});
            verifier = json!({"selection":{"job":"verify_job","artifact_id":"43","run_id":"42","attempt":"1"},"receipt_sha256":sha(&raw)});
            cli.env("CHRONO_RELEASE_ATTEMPT", "2")
                .env("CHRONO_RELEASE_DEPENDENCIES", needs.to_string());
            let dir = root.join("verify-out/frontend");
            script_streams(&dir);
            fs::write(front.join("calls"), "0").unwrap();
            let mut query = calls[4].clone();
            query["stdin"]["directory"] = json!(dir);
            let result = root.join("result");
            let pack = json!({"program":"out/tool","args":["pack","--root",root,"--plan",
                result.join("release-plan.json"),"--output",result.join("package")],
                "preview":request["current"],"stdout":"packed","stderr":"","exit":0});
            calls.splice(6..7, [calls[3].clone(), query, pack]);
            script["job"] = json!(job);
            script["units"] = json!(calls);
            fs::write(root.join("mock.json"), script.to_string()).unwrap();
            fs::write(root.join("calls"), "0").unwrap();
        }
        cli.args([".", "result"]);
        if collection {
            fs::write(root.join("metadata"), needs.to_string()).unwrap();
            cli.arg("--collect");
        } else {
            cli.args(["--unit", "verify"]);
        }
        let out = cli.output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        let bytes = fs::read(root.join("result/receipt.json"))
            .unwrap_or_else(|_| panic!("{fault}: {out:?}"));
        let got: Value = serde_json::from_slice(&bytes).unwrap();
        // The CLI streams the original Git observations and, on success,
        // the verification command followed by the final source readings.
        let source_output = format!("{CURRENT}{NEW_TREE}");
        if metadata_fault {
            let output = root.join("result/frontend");
            let diagnostic = match fault {
                "metadata-occupied" => format!(
                    "E_RELEASE_FRONTEND: {}",
                    fs::create_dir(&output).unwrap_err()
                ),
                _ => error.unwrap().to_owned(),
            };
            assert_eq!(out.status.code(), Some(2), "{fault}: {out:?}");
            assert_eq!(out.stdout, source_output.as_bytes(), "{fault}: {out:?}");
            assert_eq!(
                out.stderr,
                format!("{diagnostic}\n").as_bytes(),
                "{fault}: {out:?}"
            );
            assert_eq!(
                got["failure"],
                json!({"phase":"frontend-source","message":diagnostic,"exit_code":null})
            );
            assert!(got.get("frontend_input").is_none());
            assert!(root.join("result/dependency-context.json").is_file());
            assert_eq!(fs::read(root.join("calls")).unwrap(), b"5");
            assert_eq!(fs::read(front.join("calls")).unwrap(), b"1");
            match fault {
                "metadata-occupied" => assert_eq!(fs::read_dir(&output).unwrap().count(), 0),
                "metadata-changed" => {
                    assert_eq!(fs::read(output.join("a-stream")).unwrap(), frames[0].1);
                    assert!(!output.join("frontend.json").exists());
                }
                _ => assert!(!output.exists()),
            }
            assert!(!output.join("z-stream").exists());
            return;
        }
        let stdout = if mixed {
            format!("{source_output}packed{source_output}")
        } else if error.is_none() {
            format!("{source_output}verified{source_output}")
        } else {
            source_output
        };
        assert_eq!(out.stdout, stdout.as_bytes(), "{fault}: {out:?}");
        assert_eq!(
            got["verifications"]["verify"], verifier,
            "{fault}: {stderr}"
        );
        if let Some(reason) = error {
            let message = reason.replace("{member}", member.to_str().unwrap());
            let reason = message.as_str();
            assert_eq!(got["failure"]["message"], reason, "{fault}: {stderr}");
            // Restored jobs are named compile and verify_job. The caller
            // diagnoses the recipe unit, including on consumption failure.
            if matches!(fault, "attempt" | "consumption") {
                assert_eq!(
                    got["failure"]["phase"], "selected-verification:verify",
                    "{fault}"
                );
            } else if !collection && !rejected_plan {
                assert_eq!(got["failure"]["phase"], "selected-build:build", "{fault}");
            }
            assert_eq!(out.status.code(), Some(2));
            assert_eq!(got["status"], "failed");
            assert_eq!(stderr, format!("{reason}\n"));
        } else {
            assert_eq!(out.status.code(), Some(0), "{fault}: {stderr}");
            assert!(stderr.is_empty(), "{stderr}");
            assert_eq!(got["status"], "passed");
            assert_eq!(fs::read(root.join("bin/tool")).unwrap(), b"tool");
        }
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls.len().to_string(),
            "{fault}: {stderr}"
        );
        assert_eq!(
            fs::read_to_string(front.join("calls")).unwrap(),
            if rejected_plan { "0" } else { "1" }
        );
        if rejected_plan {
            assert!(got.get("retained_origins").is_none());
            assert!(got.get("dependency_input").is_none());
        } else {
            assert_eq!(got["retained_origins"], origins, "{fault}");
        }
        if matches!(fault, "retain" | "late-copy") {
            for field in ["platform_started_ns", "platform_span_ns", "originals"] {
                assert!(got.get(field).is_none());
            }
            assert_eq!(
                root.join("result/originals/build/receipt.json").is_file(),
                fault == "late-copy"
            );
            assert!(!root.join("result/originals/verify/receipt.json").exists());
        }
        if fault == "clock" || mixed {
            assert_eq!(got["platform_started_ns"], measured);
            assert_eq!(
                got["platform_span_ns"],
                got["finished_ns"].as_u64().unwrap() - measured
            );
            for unit in ["build", "verify"] {
                let path = format!("originals/{unit}/receipt.json");
                let source = if mixed && unit == "verify" {
                    root.join("verify-out/receipt.json")
                } else {
                    package.join(&path)
                };
                for file in ["frontend/frontend.json", "frontend/original.json"] {
                    let original = fs::read(source.parent().unwrap().join(file)).unwrap();
                    let copied = root.join("result/originals").join(unit).join(file);
                    assert_eq!(fs::read(copied).unwrap(), original);
                    assert_eq!(
                        got["originals"][unit][file],
                        json!({"path":file,"size":original.len(),"sha256":sha(&original)})
                    );
                }
                let bytes = fs::read(source).unwrap();
                assert_eq!(fs::read(root.join("result").join(&path)).unwrap(), bytes);
                assert_eq!(
                    got["originals"][unit]["receipt.json"]["sha256"],
                    sha(&bytes)
                );
            }
        }
        if fault == "mixed" {
            use chrono_host_release::delivery::{Package, verify_package};
            let selection = serde_json::from_value(
                json!({"job":"aggregate","run_id":"42","attempt":"2","artifact_id":"44"}),
            )
            .unwrap();
            let identity = serde_json::from_value(request["current"].clone()).unwrap();
            let package = Package {
                directory: "result".into(),
                platform: format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH),
            };
            let received =
                verify_package(&root, &release_inputs(), &package, &selection, &identity).unwrap();
            assert_eq!(received, got);
            for (name, bytes) in frames {
                let expected = format!("frontend/{name}");
                assert_eq!(
                    fs::read(root.join("verify-out").join(&expected)).unwrap(),
                    bytes
                );
                assert_eq!(
                    fs::read(root.join("result/originals/verify").join(&expected)).unwrap(),
                    bytes,
                );
                assert_eq!(
                    got["originals"]["verify"][&expected],
                    json!({"path":expected,"size":bytes.len(),"sha256":sha(bytes)})
                );
            }
        }
        let dest = root.join("out/tool");
        if error.is_none() || collection {
            assert_eq!(got["assets"]["tool"], expected);
            assert_eq!(fs::read(&dest).unwrap(), b"tool");
            assert_eq!(
                fs::metadata(dest).unwrap().permissions().mode() & 0o777,
                0o755
            );
        } else {
            assert!(!dest.exists() && !root.join("bin/tool").exists());
            assert!(got["assets"]["tool"].is_null());
        }
    }

    #[test]
    fn mixed_collector_keeps_the_earlier_current_verifier_and_delivers_its_span() {
        recover_unit("mixed", true, None);
    }

    #[test]
    fn frontend_metadata_stops_at_the_original_error_and_only_retains_the_written_prefix() {
        for (fault, diagnostic) in [
            ("metadata-missing", "E_RELEASE_FRONTEND: missing path"),
            (
                "metadata-duplicate",
                "E_RELEASE_FRONTEND: duplicate frontend metadata path",
            ),
            (
                "metadata-original",
                "E_RELEASE_RECEIPT: original process/input bytes changed",
            ),
            ("metadata-occupied", ""),
            (
                "metadata-changed",
                "E_RELEASE_FRONTEND: frontend metadata changed during retention",
            ),
        ] {
            recover_unit(fault, false, Some(diagnostic));
        }
    }

    #[test]
    fn recovery_before_the_current_verifier_can_exhaust_the_platform_budget() {
        recover_unit(
            "overdue",
            true,
            Some("E_RELEASE_EXECUTION: registered release platform span exceeded"),
        );
    }

    #[test]
    fn second_copy_failure_keeps_the_first_file_but_no_partial_clock_or_index() {
        recover_unit(
            "late-copy",
            true,
            Some("E_RELEASE_EXECUTION: missing original dependency path"),
        );
    }

    #[test]
    fn recovery_clock_reaches_collector_even_on_a_later_plan_write_failure() {
        let conflict = std::io::Error::from_raw_os_error(17);
        recover_unit(
            "clock",
            true,
            Some(&format!("E_RELEASE_EXECUTION: {conflict}")),
        );
    }

    #[test]
    fn recovery_only_reports_producers_in_the_consumers_needs() {
        recover_unit("filter", false, None);
    }

    #[test]
    fn recovery_pins_the_plan_before_decoding_or_accepting_origins() {
        let stale = "preview decision does not apply to this execution";
        let start = "missing original recovery start";
        for (fault, reason) in [
            (
                "plan-pin",
                "preview decision differs from selected frontend",
            ),
            (
                "plan-json",
                "EOF while parsing an object at line 1 column 1",
            ),
            ("plan-schema", stale),
            ("plan-platform", stale),
            ("plan-current", stale),
            ("plan-origins", "invalid type: null, expected struct Origin"),
            ("plan-start", start),
            ("plan-type", start),
            (
                "plan-overlap",
                "E_RELEASE_RECEIPT: retained producer is not a registered dependency",
            ),
        ] {
            recover_unit(fault, false, Some(reason));
        }
    }

    #[test]
    fn recovery_selects_the_registered_frontend_before_opening_the_plan() {
        for (fault, reason) in [
            ("plan-needs", "invalid release needs"),
            ("plan-job", "unregistered recovery consumer"),
            ("plan-front", "E_RELEASE_DELIVERY: missing artifact_id"),
            (
                "plan-newer",
                "E_RELEASE_DELIVERY: current dependency cannot select producer",
            ),
            ("plan-missing", "missing frontend selection digest"),
            ("plan-package", "unregistered recovery platform"),
        ] {
            recover_unit(fault, false, Some(reason));
        }
    }

    #[test]
    fn restored_verifier_requires_its_original_attempt_after_import() {
        // The matched verifier must be recorded before retention tries to
        // read the missing dependency declaration of the recovered build.
        recover_unit(
            "retain",
            true,
            Some("E_RELEASE_EXECUTION: missing original dependency path"),
        );
        // The verifier used the prior build transport. An altered attempt must
        // fail during the reread, before that later consumption error.
        recover_unit(
            "consumption",
            true,
            Some(
                "E_RELEASE_RECEIPT: selected binary or producer lineage changed after verification",
            ),
        );
        recover_unit(
            "attempt",
            true,
            Some("restored original differs from the validated preview decision"),
        );
    }

    #[test]
    fn restored_executable_retains_the_selected_identity_and_transport() {
        recover_unit("ok", false, None);
    }

    #[test]
    fn restored_build_checks_receipt_then_path_then_executable_before_copy() {
        let stale = "restored original differs from the validated preview decision";
        for (fault, reason) in [
            ("decode", "EOF while parsing an object at line 1 column 1"),
            ("digest", stale),
            ("unit", stale),
            ("release", stale),
            ("kind", stale),
            ("job", stale),
            ("run", stale),
            ("extra", stale),
            (
                "path",
                "restored member path differs from current release plan",
            ),
            ("identity", "E_RELEASE_TRANSPORT: invalid executable digest"),
            ("link", "symlink path is not allowed: {member}"),
            (
                "bytes",
                "E_RELEASE_STAGING: source bytes changed during staging",
            ),
        ] {
            recover_unit(fault, false, Some(reason));
        }
    }

    #[test]
    fn previous_public_names_are_indexed_in_order_before_package_lookup() {
        let missing = "missing public asset name";
        let duplicate = "duplicate public asset";
        let later = "platform collector selection differs from its original needs";
        let actual = json!({"name":"tool-linux-x64","state":"uploaded","size":4,
                            "digest":format!("sha256:{}",sha(b"tool"))});
        let other = json!({"name":"tool","state":"new"});
        for (assets, first) in [
            (Value::Null, "missing published assets"),
            (json!([]), "missing public asset: tool-linux-x64"),
            (json!([actual, actual]), duplicate),
            (json!([other, actual, other, {}]), duplicate),
            (json!([actual, {"name":42}, actual]), missing),
            (json!([other, actual, {"name":""}]), later),
            (json!([actual, other]), later),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let mut request = inputs(&root, "file:notes", OLD, "file:notes");
            snapshots(&root, "test", "ubuntu-latest", false);
            previous_package(&root, &mut request, "selection");
            let path = root.join("public");
            let mut public: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
            public["assets"] = assets;
            fs::write(path, public.to_string()).unwrap();
            rejected(&root, &request, first, "9");
        }
    }

    #[test]
    fn previous_package_uses_each_path_and_stops_at_the_first_bad_row() {
        // The declared tool passes verify_package. Additional receipt rows
        // must still be checked, including rows after the declared tool.
        for (extra, first) in [
            (json!({}), "missing released file name"),
            (json!({"path":"unlisted"}), "missing public asset: unlisted"),
            (
                json!({"path":"tool-linux-x64"}),
                "missing packaged asset digest",
            ),
            (
                json!({"path":"tool-linux-x64","sha256":sha(b"tool"),"size":"4"}),
                "public asset differs from previous collector: tool-linux-x64",
            ),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let mut request = inputs(&root, "file:notes", OLD, "file:notes");
            snapshots(&root, "test", "ubuntu-latest", false);
            previous_package(&root, &mut request, "selection");
            let path = root.join("package/receipt.json");
            let mut receipt: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
            let assets = &mut receipt["package"]["assets"];
            assets["x"] = extra;
            assets["y"] = json!({"path":"last"});
            fs::write(path, receipt.to_string()).unwrap();
            rejected(&root, &request, first, "9");
        }
    }

    #[test]
    fn previous_run_bounds_the_selected_attempt_before_checking_the_artifact() {
        let limit = "previous package attempt exceeds published run";
        let identity = "E_RELEASE_PROMOTION: original preview workflow attempt is not successful or has another identity";
        let branch = "previous workflow differs from the released source";
        let artifact = "previous platform artifact differs from the fixed selection";
        for (attempt, status, head_branch, first) in [
            (json!(0), "failed", json!("other"), limit),
            (Value::Null, "completed", json!("dev"), limit),
            (json!(2), "failed", json!("other"), identity),
            (json!(2), "completed", json!("other"), branch),
            (json!(1), "completed", Value::Null, branch),
            (json!(1), "completed", json!("dev"), artifact),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let mut request = inputs(&root, "file:notes", OLD, "file:notes");
            snapshots(&root, "test", "ubuntu-latest", false);
            previous_package(&root, &mut request, "latest-attempt");
            let path = root.join("run");
            let mut run: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
            run["run_attempt"] = attempt;
            run["status"] = json!(status);
            run["head_branch"] = head_branch;
            fs::write(path, run.to_string()).unwrap();
            rejected(&root, &request, first, "9");
        }
    }

    #[test]
    fn previous_workflow_on_another_commit_must_match_the_fixed_bytes() {
        let mismatch = "previous workflow differs from the released source";
        for (branch, fault, first) in [
            ("other", "read", mismatch),
            (
                "dev",
                "read",
                "release source Git failed (exit status: 7): workflow unavailable",
            ),
            ("dev", "changed", mismatch),
            ("dev", "longer", mismatch),
            (
                "dev",
                "same",
                "platform collector selection differs from its original needs",
            ),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let mut request = inputs(&root, "file:notes", OLD, "file:notes");
            snapshots(&root, "test", "ubuntu-latest", false);
            previous_package(&root, &mut request, "selection");
            let read = |name: &str| -> Value {
                serde_json::from_slice(&fs::read(root.join(name)).unwrap()).unwrap()
            };
            let mut run = read("run");
            run["head_sha"] = json!(MIDDLE);
            run["head_branch"] = json!(branch);
            fs::write(root.join("run"), run.to_string()).unwrap();
            let mut artifact = read("artifact");
            artifact["workflow_run"]["head_sha"] = json!(MIDDLE);
            fs::write(root.join("artifact"), artifact.to_string()).unwrap();

            let mut script = read("mock.json");
            let key = |rev: &str, mode: bool| {
                let mut args = vec![
                    "--no-optional-locks",
                    "--no-replace-objects",
                    "--literal-pathspecs",
                ];
                let object = format!("{rev}:{WORKFLOW}");
                if mode {
                    args.extend(["ls-tree", "--format=%(objectmode)", rev, "--", WORKFLOW]);
                } else {
                    args.extend(["cat-file", "blob", &object]);
                }
                json!(args).to_string()
            };
            script[key(MIDDLE, true)] = script[key(OLD_TREE, true)].clone();
            let mut blob = script[key(OLD_TREE, false)].clone();
            let mut bytes = blob["stdout"].as_str().unwrap().to_owned();
            match fault {
                "read" => {
                    blob["exit"] = json!(7);
                    blob["stderr"] = json!("workflow unavailable");
                }
                "changed" => bytes.replace_range(1..2, " "),
                "longer" => bytes.push('\n'),
                "same" => (),
                _ => unreachable!(),
            }
            blob["stdout"] = json!(bytes);
            script[key(MIDDLE, false)] = blob;
            fs::write(root.join("mock.json"), script.to_string()).unwrap();
            rejected(&root, &request, first, "9");
        }
    }

    #[test]
    fn duplicate_collector_in_the_previous_workflow_precedes_artifact_validation() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let mut request = inputs(&root, "file:notes", OLD, "file:notes");
        snapshots(&root, "test", "ubuntu-latest", false);
        previous_package(&root, &mut request, "latest-attempt");
        let path = root.join("mock.json");
        let mut script: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        let key = json!([
            "--no-optional-locks",
            "--no-replace-objects",
            "--literal-pathspecs",
            "cat-file",
            "blob",
            format!("{OLD_TREE}:workflow.json")
        ])
        .to_string();
        let reply = &mut script[key]["stdout"];
        let mut workflow: Value = serde_json::from_str(reply.as_str().unwrap()).unwrap();
        workflow["jobs"]
            .as_array_mut()
            .unwrap()
            .push(json!({"id":"aggregate"}));
        *reply = json!(workflow.to_string());
        fs::write(path, script.to_string()).unwrap();
        rejected(
            &root,
            &request,
            "E_RELEASE_PROMOTION: missing or ambiguous registered job aggregate",
            "9",
        );
    }

    fn rejected(root: &Path, request: &Value, first: &str, calls: &str) {
        let out = invoke(root, request);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty(), "{out:?}");
        assert_eq!(String::from_utf8(out.stderr).unwrap(), format!("{first}\n"));
        assert_eq!(fs::read_to_string(root.join("calls")).unwrap(), calls);
        assert_eq!(
            fs::symlink_metadata(root.join(OUTPUT)).unwrap_err().kind(),
            std::io::ErrorKind::NotFound
        );
    }

    #[test]
    fn preview_plan_preserves_an_existing_output_and_removes_its_staging_file() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let request = inputs(&root, "file:notes", OLD, "file:notes");
        snapshots(&root, "test", "ubuntu-latest", false);
        fs::write(root.join("request"), request.to_string()).unwrap();
        fs::write(root.join(OUTPUT), b"previous output\n").unwrap();
        let names = || {
            fs::read_dir(&root)
                .unwrap()
                .map(|entry| entry.unwrap().file_name())
                .collect::<std::collections::BTreeSet<_>>()
        };
        let before = names();
        let out = invoke(&root, &request);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty(), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("File exists"),
            "{out:?}"
        );
        assert_eq!(fs::read_to_string(root.join("calls")).unwrap(), "6");
        assert_eq!(fs::read(root.join(OUTPUT)).unwrap(), b"previous output\n");
        assert_eq!(names(), before);

        fs::write(root.join("not-a-directory"), b"parent bytes").unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let before = names();
        let out = cli(
            &root,
            ".",
            &[
                "not-a-directory/plan.json",
                "--plan-preview",
                "config",
                "request",
            ],
            b"",
        );
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty(), "{out:?}");
        let error = std::io::Error::from_raw_os_error(20).to_string();
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(&error),
            "{out:?}"
        );
        assert_eq!(fs::read_to_string(root.join("calls")).unwrap(), "6");
        assert_eq!(
            fs::read(root.join("not-a-directory")).unwrap(),
            b"parent bytes"
        );
        assert_eq!(fs::read(root.join(OUTPUT)).unwrap(), b"previous output\n");
        assert_eq!(names(), before);
    }

    #[test]
    fn preview_plan_requires_a_previous_identity_before_reading_its_package() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let mut request = inputs(&root, "file:notes", OLD, "file:notes");
        snapshots(&root, "test", "ubuntu-latest", false);
        request["previous"] = Value::Null;
        request["previous_package"] = json!({
            "selection":{"job":"aggregate","artifact_id":"42","run_id":"29","attempt":"1"},
            "run":"unavailable-run","artifact":"unavailable-artifact","release":"unavailable-publication"
        });
        let path = root.join("mock.json");
        let mut script: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        script["sequence"] = json!(script["sequence"].as_array().unwrap()[3..]);
        fs::write(path, script.to_string()).unwrap();
        rejected(
            &root,
            &request,
            "previous package requires a previous release",
            "3",
        );
    }

    #[test]
    fn landing_checks_original_paths_then_reads_then_digests_before_json() {
        for file in ["report.json", "stdout"] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let request = inputs(&root, "file:notes", OLD, "file:notes");
            let head = root.join("head");
            let check = head.join("check.json");
            let report = head.join("report.json");
            let mut reference: Value = serde_json::from_slice(&fs::read(&check).unwrap()).unwrap();
            let mut body: Value = serde_json::from_slice(&fs::read(&report).unwrap()).unwrap();
            let mut declare = |path: &str, digest: &str| {
                let original = json!({"path":path,"sha256":digest});
                if file == "stdout" {
                    body["judge"]["stdout_original"] = original;
                    body["judge"]["stdout_sha256"] = json!(digest);
                    let bytes = serde_json::to_vec(&body).unwrap();
                    fs::write(&report, &bytes).unwrap();
                    reference["original"]["sha256"] = json!(sha(&bytes));
                } else {
                    reference["original"] = original;
                }
                fs::write(&check, reference.to_string()).unwrap();
            };
            let path = format!(".chrono-harness/state/{file}");
            let wrong = sha(b"{}");
            fs::write(head.join(file), b"!").unwrap();
            declare(".chrono-harness/state-other/file", &wrong);
            rejected(
                &root,
                &request,
                "landing original outside collection state",
                "0",
            );
            declare(".chrono-harness/state/../file", &wrong);
            rejected(&root, &request, "invalid relative path: \"../file\"", "0");
            declare(".chrono-harness/state/missing", &wrong);
            let missing = std::io::Error::from_raw_os_error(2).to_string();
            rejected(&root, &request, &missing, "0");
            declare(&path, &wrong);
            rejected(
                &root,
                &request,
                &format!("landing original digest differs: {path}"),
                "0",
            );
            declare(&path, &sha(b"!"));
            rejected(&root, &request, "expected value at line 1 column 1", "0");
        }
    }

    #[test]
    fn landing_binds_the_sorted_target_set_before_selecting_jobs() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let request = inputs(&root, "file:notes", OLD, "file:notes");
        let targets = ["test:smoke", "test:lint"];
        let sorted = sha(br#"["test:lint","test:smoke"]"#);
        let received = sha(br#"["test:smoke","test:lint"]"#);
        for wrong in [&received, &sha(b"[]")] {
            landing(
                &root,
                "head",
                33,
                CURRENT,
                MIDDLE,
                "file:notes",
                (&targets, wrong),
            );
            rejected(&root, &request, "landing judge decision differs", "0");
        }
        landing(
            &root,
            "head",
            33,
            CURRENT,
            MIDDLE,
            "file:notes",
            (&targets, &sorted),
        );
        snapshots(&root, "test", "ubuntu-latest", false);
        let out = invoke(&root, &request);
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        assert!(out.stdout.is_empty() && out.stderr.is_empty(), "{out:?}");
        assert_eq!(fs::read_to_string(root.join("calls")).unwrap(), "6");
        let report: Value = serde_json::from_slice(&fs::read(root.join(OUTPUT)).unwrap()).unwrap();
        assert_eq!(
            report["jobs"],
            json!({"required":["verify_job"],"needs_original":["compile"]})
        );
    }

    #[test]
    fn repeated_predecessor_stops_before_the_next_collection() {
        for (node, first) in [
            ("file:notes", "repeated intermediate landing"),
            (
                "project:legacy",
                "intermediate landing has affected consumers",
            ),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let mut request = inputs(&root, "file:notes", CURRENT, node);
            replies(&root, &[]);
            // C -> B -> C. Reading the second link would report a different run.
            request["intervening"]
                .as_array_mut()
                .unwrap()
                .push(json!({"collection":"head","run_id":99,"attempt":1}));
            rejected(&root, &request, first, "0");
        }
    }

    #[test]
    fn registration_observation_failure_precedes_the_child_exit_and_both_streams() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let request = inputs(&root, "file:notes", OLD, "file:notes");
        snapshots(&root, "test", "ubuntu-latest", false);
        let path = root.join("mock.json");
        let mut script: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        let call = &mut script["sequence"][0];
        call["exit"] = json!(7);
        call["stdout"] = json!("{}");
        call["stderr"] = json!("child diagnostic\n");
        call["failure"] = json!("observation timed out");
        fs::write(path, script.to_string()).unwrap();
        rejected(&root, &request, "observation timed out", "1");
    }

    #[test]
    fn snapshot_manifest_owners_gate_test_owners_and_workflow_on_either_side() {
        for previous in [true, false] {
            // With all three faults present, expose each later fault only after
            // removing its predecessors. Count Git and registration together.
            for (duplicate, owners_fail, workflow, error, prefix) in [
                (
                    true,
                    true,
                    false,
                    "ambiguous manifest owner: Cargo.toml",
                    "12",
                ),
                (false, true, false, "snapshot test-owners failed", "13"),
                (
                    false,
                    false,
                    false,
                    "missing registered workflow path",
                    "15",
                ),
                (
                    false,
                    false,
                    true,
                    "invalid release workflow jobs: invalid type: null, expected a map",
                    "17",
                ),
            ] {
                let temp = tempfile::tempdir().unwrap();
                let root = temp.path().canonicalize().unwrap();
                let mut request = inputs(&root, "file:notes", OLD, "file:notes");
                let (commit, tree, registration) = if previous {
                    (OLD, OLD_TREE, 0)
                } else {
                    request["previous"] = Value::Null;
                    (CURRENT, NEW_TREE, 3)
                };
                snapshots(&root, "test", "ubuntu-latest", false);
                let path = root.join("mock.json");
                let mut script: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
                let mut projects = script["sequence"][registration]["stdin"].clone();
                let rows = projects["projects"].as_array_mut().unwrap();
                rows.push(json!({"manifest":true})); // A non-string manifest needs no id.
                if duplicate {
                    rows.push(json!({"manifest":"Cargo.toml","id":"rival"}));
                }

                let git = |argv: &[&str]| {
                    let mut args = vec![
                        "--no-optional-locks",
                        "--no-replace-objects",
                        "--literal-pathspecs",
                    ];
                    args.extend_from_slice(argv);
                    let mut reply = script[serde_json::to_string(&args).unwrap()].clone();
                    assert_eq!(reply["program"], "git");
                    reply["args"] = json!(args);
                    reply
                };
                let blob = |name: &str, contents: Option<&Value>| {
                    let mode = git(&["ls-tree", "--format=%(objectmode)", tree, "--", name]);
                    let mut data = git(&["cat-file", "blob", &format!("{tree}:{name}")]);
                    if let Some(contents) = contents {
                        data["stdout"] = json!(contents.to_string());
                    }
                    [mode, data]
                };

                let mut methods = script["sequence"][registration].clone();
                methods["stdin"] = projects.clone();
                let mut owners = script["sequence"][registration + 1].clone();
                owners["stdin"] = projects.clone();
                if owners_fail {
                    owners["exit"] = json!(7);
                    owners["stderr"] = json!("snapshot test-owners failed\n");
                    owners["stdout"] = json!("");
                }
                let mut calls = vec![git(&[
                    "rev-parse",
                    "--verify",
                    &format!("{commit}^{{tree}}"),
                ])];
                for name in [CONFIG, "plan", "host"] {
                    calls.extend(blob(name, None));
                }
                calls.extend(blob("registry", Some(&projects)));
                calls.push(methods);
                calls.extend(blob("registry", Some(&projects)));
                calls.push(owners);
                calls.extend(blob(
                    "workflow.json",
                    Some(&json!({"workflow_path": if workflow { json!(WORKFLOW) } else { json!(false) }})),
                ));
                assert_eq!(calls.len(), 15);
                if workflow {
                    let [mode, mut content] = blob(WORKFLOW, None);
                    content["stdout"] = json!("- jobs\n");
                    calls.extend([mode, content]);
                }
                // Keep the later faults in the mock and check the observed prefix.
                script["ordered_snapshot_git"] = json!(true);
                script["sequence"] = json!(calls);
                fs::write(path, script.to_string()).unwrap();
                rejected(&root, &request, error, prefix);
            }
        }
    }

    #[test]
    fn only_the_platform_with_changed_frontend_bindings_requires_work() {
        for (platform, required, retained) in [
            ("test", &["compile", "verify_job"][..], &[][..]),
            ("zz", &[][..], &["compile", "verify_job"][..]),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let mut request = inputs(&root, "file:notes", OLD, "file:notes");
            request["platform"] = json!(platform);
            snapshots(&root, "test", "ubuntu-latest", false);
            add_second_preview_platform(&root, false);
            assert_plan_jobs(&root, &request, required, retained, "8");
        }
    }

    fn add_second_preview_platform(root: &Path, change_both: bool) {
        let path = root.join("mock.json");
        let mut script: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        for tree in [OLD_TREE, NEW_TREE] {
            let key = |operation: &str, source: &str| {
                let flags = [
                    "--no-optional-locks",
                    "--no-replace-objects",
                    "--literal-pathspecs",
                ];
                let identifier = format!("{tree}:{source}");
                match operation {
                    "mode" => json!([
                        flags[0],
                        flags[1],
                        flags[2],
                        "ls-tree",
                        "--format=%(objectmode)",
                        tree,
                        "--",
                        source
                    ]),
                    _ => json!([flags[0], flags[1], flags[2], "cat-file", "blob", identifier]),
                }
                .to_string()
            };
            let read = |script: &Value, source| {
                serde_json::from_str::<Value>(
                    script[&key("blob", source)]["stdout"].as_str().unwrap(),
                )
                .unwrap()
            };
            let mut config = read(&script, CONFIG);
            let mut other_frontend = config["native_frontends"]["test"].clone();
            let other_profile = ".chrono-harness/ci/other-profile.json";
            other_frontend["job"] = json!("other_producer");
            other_frontend["bootstrap_profile"] = json!(other_profile);
            config["native_frontends"]["zz"] = other_frontend;
            config["native_jobs"]["zz"] = config["native_jobs"]["test"].clone();
            let mut workflow = read(&script, WORKFLOW);
            workflow["jobs"]["other_producer"] = workflow["jobs"]["producer"].clone();
            let mut profile = read(&script, PROFILE);
            profile["tool_bindings_registry"] = json!("other-bindings");
            let mode = script[&key("mode", PROFILE)].clone();
            script[&key("mode", other_profile)] = mode.clone();
            script[&key("mode", "other-bindings")] = mode;
            for (name, value) in [
                (CONFIG, config),
                (WORKFLOW, workflow),
                (other_profile, profile),
                (
                    "other-bindings",
                    json!({"check": if change_both && tree == NEW_TREE { "changed-other-tool" } else { "other-tool" }}),
                ),
                (
                    "bindings",
                    json!({"check": if tree == OLD_TREE { "original-tool" } else { "changed-tool" }}),
                ),
            ] {
                script[&key("blob", name)] =
                    json!({"program":"git","stdout": value.to_string(),"exit":0,"stderr":""});
            }
        }
        let calls = script["sequence"].as_array_mut().unwrap();
        calls.insert(6, calls[5].clone());
        calls.insert(3, calls[2].clone());
        fs::write(path, script.to_string()).unwrap();
    }

    #[test]
    fn automatic_preview_observes_prior_release_only_for_a_platform_with_original_jobs() {
        for all_required in [false, true] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            select_fixture(&root, OLD);
            add_second_preview_platform(&root, all_required);
            let mut config = selection_record(&root, "config");
            config["packages"]["zz"] =
                json!({"directory":"other-package","platform":"macos-arm64"});
            fs::write(root.join("config"), config.to_string()).unwrap();
            assert_selection(&root, None, |calls, snapshots| {
                let tag = fixed_previous(calls, snapshots);
                // Both ordered platform plans finish before the optional release lookup.
                calls.extend_from_slice(snapshots);
                calls.extend_from_slice(snapshots);
                if !all_required {
                    calls.push(gh_get(
                        format!("repos/x/y/releases/tags/{tag}"),
                        &previous_record(OLD, true),
                    ));
                }
            });
            let required = json!({"required":["compile","verify_job"],"needs_original":[]});
            assert_eq!(
                selection_record(&root, "selection/test.json")["jobs"],
                required
            );
            let other = selection_record(&root, "selection/zz.json");
            if all_required {
                assert_eq!(other["jobs"], required);
            } else {
                assert_eq!(
                    other["jobs"],
                    json!({"required":[],"needs_original":["compile","verify_job"]})
                );
            }
        }
    }

    #[test]
    fn snapshot_frontends_read_the_ordered_platform_prefix_and_stop_at_the_first_error() {
        for (operations, diagnostic, prefix) in [
            (Value::Null, "missing frontend operations", "22"),
            (
                json!(["missing", false]),
                "missing or ambiguous frontend operation",
                "22",
            ),
            (
                json!([false, "duplicate"]),
                "invalid frontend operation",
                "22",
            ),
            (
                json!(["duplicate"]),
                "missing or ambiguous frontend operation",
                "22",
            ),
            (
                json!(["bootstrap", "sign", "bootstrap"]),
                "second platform registration failed",
                "29",
            ),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let mut request = inputs(&root, "file:notes", OLD, "file:notes");
            request["previous"] = Value::Null;
            snapshots(&root, "test", "ubuntu-latest", false);
            let mock_path = root.join("mock.json");
            let mut script: Value = serde_json::from_slice(&fs::read(&mock_path).unwrap()).unwrap();

            let git = |args: &[&str], stdout: Option<String>| {
                let flags = [
                    "--no-optional-locks",
                    "--no-replace-objects",
                    "--literal-pathspecs",
                ];
                let argv: Vec<_> = flags.iter().copied().chain(args.iter().copied()).collect();
                let mut reply = if let Some(stdout) = stdout {
                    json!({"program":"git","stdout":stdout,"exit":0,"stderr":""})
                } else {
                    script[serde_json::to_string(&argv).unwrap()].clone()
                };
                assert_eq!(reply["program"], "git");
                reply["args"] = json!(argv);
                reply
            };
            let blob = |name: &str, value: Option<&Value>| {
                let mode = git(
                    &["ls-tree", "--format=%(objectmode)", NEW_TREE, "--", name],
                    value.map(|_| "100644\n".to_owned()),
                );
                let data = git(
                    &["cat-file", "blob", &format!("{NEW_TREE}:{name}")],
                    value.map(Value::to_string),
                );
                [mode, data]
            };

            let mut config: Value =
                serde_json::from_str(blob(CONFIG, None)[1]["stdout"].as_str().unwrap()).unwrap();
            config["native_jobs"]["zz"] = config["native_jobs"]["test"].clone();
            let mut second_frontend = config["native_frontends"]["test"].clone();
            let second_profile = ".chrono-harness/ci/second-profile.json";
            second_frontend["job"] = json!("second_producer");
            second_frontend["bootstrap_profile"] = json!(second_profile);
            config["native_frontends"]["zz"] = second_frontend;

            let registry = json!({"scripts":[{"id":"profile-owner"}]});
            let second_registry = json!({"scripts":[{"id":"second-owner"}]});
            let first_profile = json!({"tool_bindings_registry":"frontend-bindings",
                "projects":"frontend-registry","operations":operations});
            let second_profile_body = json!({"tool_bindings_registry":"second-bindings",
                "projects":"second-registry","operations":[]});
            let mut methods: Value =
                serde_json::from_str(script["sequence"][5]["stdout"].as_str().unwrap()).unwrap();
            let bootstrap = methods["bootstrap"][0].clone();
            methods["duplicate"] = json!([bootstrap, bootstrap]);
            methods["sign"] = json!([{"owner":"script:frontend","operation":"sign",
                "tool":"check","argv":["sign"]}]);

            let mut calls = vec![git(
                &["rev-parse", "--verify", &format!("{CURRENT}^{{tree}}")],
                None,
            )];
            calls.extend(blob(CONFIG, Some(&config)));
            for name in ["plan", "host", "registry"] {
                calls.extend(blob(name, None));
            }
            calls.push(script["sequence"][3].clone());
            calls.extend(blob("registry", None));
            calls.push(script["sequence"][4].clone());
            for name in ["workflow.json", WORKFLOW] {
                calls.extend(blob(name, None));
            }
            calls.extend(blob(PROFILE, Some(&first_profile)));
            calls.extend(blob("frontend-registry", Some(&registry)));
            calls.push(
                json!({"program":"chrono-judge-registration","args":["execution-methods"],
                "stdin":registry,"stdout":methods.to_string(),"stderr":"","exit":0}),
            );
            calls.extend(blob(
                "frontend-bindings",
                Some(&json!({"check":"selected"})),
            ));
            calls.extend(blob(second_profile, Some(&second_profile_body)));
            calls.extend(blob("second-registry", Some(&second_registry)));
            calls.push(json!({"program":"chrono-judge-registration","args":["execution-methods"],
                "stdin":second_registry,"stdout":"","stderr":"second platform registration failed\n","exit":7}));
            assert_eq!(calls.len(), 29);
            script["ordered_snapshot_git"] = json!(true);
            script["sequence"] = json!(calls);
            fs::write(mock_path, script.to_string()).unwrap();
            rejected(&root, &request, diagnostic, prefix);
        }
    }

    #[test]
    fn selected_frontend_methods_supply_contract_and_owner_impact() {
        for (node, change_selected, required, originals) in [
            ("file:notes", false, &[][..], &["compile", "verify_job"][..]),
            ("file:notes", true, &["compile", "verify_job"][..], &[][..]),
            (
                "script:frontend",
                false,
                &["compile", "verify_job"][..],
                &[][..],
            ),
        ] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let request = inputs(&root, node, OLD, "file:notes");
            snapshots(&root, "test", "ubuntu-latest", false);
            let mock_path = root.join("mock.json");
            let mut script: Value = serde_json::from_slice(&fs::read(&mock_path).unwrap()).unwrap();
            for (tree, query) in [(OLD_TREE, 2), (NEW_TREE, 5)] {
                let key = json!([
                    "--no-optional-locks",
                    "--no-replace-objects",
                    "--literal-pathspecs",
                    "cat-file",
                    "blob",
                    format!("{tree}:{PROFILE}")
                ])
                .to_string();
                let mut profile: Value =
                    serde_json::from_str(script[&key]["stdout"].as_str().unwrap()).unwrap();
                profile["operations"] = json!(["bootstrap", "bootstrap"]);
                script[&key]["stdout"] = json!(profile.to_string());
                let mut methods: Value =
                    serde_json::from_str(script["sequence"][query]["stdout"].as_str().unwrap())
                        .unwrap();
                let unrelated = json!({"owner":"script:unselected","operation":"other","tool":"check","argv":[tree]});
                methods["other"] = json!([unrelated, unrelated]);
                if change_selected && tree == NEW_TREE {
                    methods["bootstrap"][0]["argv"] = json!(["selected-change"]);
                }
                script["sequence"][query]["stdout"] = json!(methods.to_string());
            }
            fs::write(mock_path, script.to_string()).unwrap();
            assert_jobs(&root, &request, required, originals);
        }
    }

    #[test]
    fn first_old_registration_error_survives_without_a_plan_or_later_queries() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let request = inputs(&root, "file:notes", OLD, "file:notes");
        snapshots(&root, "test", "ubuntu-latest", false);
        let path = root.join("mock.json");
        let mut script: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        for (i, message) in [
            (1usize, "old test-owners failed\n"),
            (2, "late frontend error\n"),
        ] {
            let call = &mut script["sequence"][i];
            call["exit"] = json!(7);
            call["stderr"] = json!(message);
            call["stdout"] = json!("");
        }
        fs::write(path, script.to_string()).unwrap();
        rejected(&root, &request, "old test-owners failed", "2");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn installation_requires_exact_members_and_both_sources_in_output_order() {
    use chrono_host_release::{
        delivery::verify_installation_stdout,
        identity::{Channel, Identity},
    };
    use std::{collections::BTreeSet, os::unix::fs::PermissionsExt};
    let dir = tempfile::tempdir().unwrap();
    let host = dir.path();
    let bin = host.join(".chrono-harness/bin");
    fs::create_dir_all(&bin).unwrap();
    let member = |name: &str, mode: u32, bytes: &[u8], hash: &str| {
        let file = bin.join(name);
        fs::write(&file, bytes).unwrap();
        fs::set_permissions(&file, fs::Permissions::from_mode(0o600 | mode)).unwrap();
        json!({"name":name, "path":format!(".chrono-harness/bin/{name}"),"sha256":hash,"size":bytes.len()})
    };
    let a = member(
        "alpha",
        0o100,
        b"alpha-tool",
        "64e9c6fc743d2dcc3b7c9fa89783f258efc3d89b94652851220f8ed34c5570f6",
    );
    let b = member(
        "beta",
        0o001,
        b"tool",
        "7c9bbe5ec9b3fb774e8fa0f54247e93c34ddf8e5d16fe3073420de0ae81a262d",
    );
    let identity = Identity {
        version: "v1.2.3".into(),
        channel: Channel::Build,
        source_commit: "a".repeat(40),
        source_tree: "b".repeat(40),
        verified_ci: None,
    };
    let mut report = json!({"schema":"chrono-install-result/v1","version":identity.version,
        "source_commit":identity.source_commit,"source_tree":identity.source_tree,
        "platform":"macos-aarch64","installed":[b,a]});
    let tools = json!({"alpha":a,"beta":b});
    let names = BTreeSet::from(["alpha".to_string(), "beta".to_string()]);
    let verify = |data: &Value, assets: &Value| {
        verify_installation_stdout(
            format!(" \t\n{data}\r\n\t\n").as_bytes(),
            host,
            &identity,
            "macos-aarch64",
            &names,
            assets.as_object().unwrap(),
        )
    };
    assert_eq!(verify(&report, &tools).unwrap(), report);
    let invalid = "E_RELEASE_DELIVERY: actual installation receipt differs";
    for rows in [json!([b, a, b]), json!([b, b]), json!([b, a, {}])] {
        let mut wrong = report.clone();
        wrong["installed"] = rows;
        assert_eq!(verify(&wrong, &tools).unwrap_err(), invalid);
    }
    for (key, changed) in [("sha256", json!("0".repeat(64))), ("size", json!(5))] {
        let mut manifest = tools.clone();
        manifest["alpha"][key] = changed;
        assert_eq!(
            verify(&report, &manifest).unwrap_err(),
            "E_RELEASE_DELIVERY: installed member differs: alpha"
        );
    }
    fs::set_permissions(bin.join("alpha"), fs::Permissions::from_mode(0o600)).unwrap();
    assert_eq!(
        verify(&report, &tools).unwrap_err(),
        "E_RELEASE_DELIVERY: installed member differs: alpha"
    );
    fs::remove_file(bin.join("alpha")).unwrap();
    report["installed"][0]["size"] = json!(3);
    assert_eq!(
        verify(&report, &tools).unwrap_err(),
        "E_RELEASE_DELIVERY: installed member differs: beta"
    );
}

#[cfg(not(verus_keep_ghost))]
fn installation_original(dir: &Path, name: &str, bytes: &[u8]) -> Value {
    use sha2::{Digest, Sha256};
    fs::write(dir.join(name), bytes).unwrap();
    let hash: String = Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    json!({"path":name, "sha256":hash, "size":bytes.len()})
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn install_cli_commits_only_a_verified_installation_of_the_same_source() {
    use chrono_host_release::{recipe::Unit, transport};
    use std::process::Command;
    const TOOL: &str = "chrono-distribution";
    const FILE: &str = "chrono-distribution-linux-x64";
    const DEST: &str = ".chrono-harness/bin/chrono-distribution";
    const PROFILE: &str = ".chrono-harness/ci/bootstrap.json";
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let mut loaded = release_inputs();
    loaded.plan.assets = [(TOOL.into(), "out/tool".into())].into();
    loaded.recipe.consumer_staging.bindings[0].asset = TOOL.into();
    loaded.recipe.collector.package_asset = TOOL.into();
    let Unit::Build { asset, .. } = &mut loaded.recipe.units[0] else {
        panic!()
    };
    *asset = TOOL.into();
    loaded.recipe.native_jobs.insert(
        "test".into(),
        [
            ("build".into(), "compile".into()),
            ("verify".into(), "test_job".into()),
            ("collect".into(), "pack".into()),
        ]
        .into(),
    );
    loaded.recipe.native_frontends.insert(
        "test".into(),
        serde_json::from_value(json!({"job":"producer",
        "directory":"frontend","executable":"release","bootstrap_report":"original.json",
        "bootstrap_profile":PROFILE,"cost":"registered"}))
        .unwrap(),
    );
    let methods = recipe_files(&root, loaded);
    for tool in [
        "chrono-judge-registration",
        "git",
        "chrono-host-bootstrap",
        "shell",
        "curl",
    ] {
        mock(&root, tool);
    }
    let config = json!({"schema":"chrono-release-delivery/v1",
        "publication":{"repository":"x/y","workflow_id":87,"workflow_path":".github/workflows/check.yml",
            "branch":"dev","stable_branch":"main"},
        "packages":{"test":{"platform":"linux-x64","directory":"package"}},"frontend":"cli",
        "tools":{"git":"git"},"curl":"curl",
        "installation":{"publisher":"publish","directory":"publication","shell":"shell"}});
    fs::write(root.join("config"), config.to_string()).unwrap();
    let commit = "a".repeat(40);
    let tree = "b".repeat(40);
    let source = json!({"commit":commit,"tree":tree,"dirty":false,"error":null});
    let platform = json!({"system":"Linux","machine":"x86_64"});
    let identity = json!({"channel":"build","version":"1.0.0","source_commit":commit,"source_tree":tree,"verified_ci":null});
    let lineage = |job: &str| json!({"kind":"github","job":job,"run_id":"42","attempt":"1"});
    let needs = json!({"publish":{"result":"success","outputs":{"run_id":"42","attempt":"1","artifact_id":"8"}},
        "producer":{"result":"success","outputs":{"run_id":"42","attempt":"1","artifact_id":"9"}}});
    let front = root.join("frontend");
    fs::create_dir(&front).unwrap();
    let exe = front.join("release");
    fs::copy(
        std::env::var_os("CHRONO_HOST_RELEASE_TEST_EXE").unwrap(),
        &exe,
    )
    .unwrap();
    let packed = transport::pack(&front, "release", &front.join("executable.tar")).unwrap();
    let frontend = json!({"schema":"chrono-release-frontend/v1","lineage":lineage("producer"),
        "system":"Linux","machine":"x86_64","source":source,
        "executable":packed.executable.receipt("release"),"archive":packed.archive.receipt(),
        "bootstrap":installation_original(&front,"original.json",b"{}")});
    fs::write(front.join("frontend.json"), frontend.to_string()).unwrap();
    let path = ".chrono-harness/bin/chrono-host-release";
    let summary = json!({"destinations":[path],"installed":[{"path":path,"sha256":packed.executable.sha256}],"streams":[]});
    let publication = root.join("publication");
    let release = publication.join("release");
    fs::create_dir_all(&release).unwrap();
    let tool = installation_original(&release, FILE, b"tool");
    let manifest = json!({"schema":"chrono-release/v1","version":"1.0.0","source_commit":commit,"source_tree":tree,
        "platforms":{"linux-x64":{(TOOL):{"file":FILE,"size":4,"sha256":tool["sha256"]}}}});
    let receipt = json!({"schema":"chrono-release-publication/v1","status":"passed","lineage":lineage("publish"),
        "identity":identity,"result":{"mode":"build","assets":{(FILE):tool,
            "install.sh":installation_original(&release,"install.sh",b"init"),
            "release.json":installation_original(&release,"release.json",manifest.to_string().as_bytes())}},
        "processes":[{"stdout":installation_original(&publication,"stdout",b"ok"),
            "stderr":installation_original(&publication,"stderr",b""),"exit_code":0,
            "observation":{"failure":null,"exit_signal":null,"engine_exit_code":0}}]});
    fs::write(publication.join("receipt.json"), receipt.to_string()).unwrap();
    let adopted = json!({"version":"1.0.0","lock":".chrono-harness/distribution.json","bootstrap":".chrono-harness/install.sh"});
    let installed = json!({"schema":"chrono-install-result/v1","version":"1.0.0","source_commit":commit,
        "source_tree":tree,"platform":"linux-x64","installed":[{"name":TOOL,"path":DEST,"sha256":tool["sha256"],"size":4}]});
    let drift = "E_RELEASE_DELIVERY: source changed during installation";
    let failed = format!(
        "E_RELEASE_DELIVERY: original {} exited 17",
        root.join("shell").display()
    );
    for (case, count, expected) in [
        ("success", 8, None),
        ("commit", 8, Some(drift)),
        ("tree", 8, Some(drift)),
        (
            "dirty",
            8,
            Some("E_RELEASE_DELIVERY: delivery requires fixed clean source"),
        ),
        (
            "read",
            6,
            Some("E_RELEASE_DELIVERY: original git exited 39"),
        ),
        ("install", 5, Some(failed.as_str())),
        ("write", 8, None),
    ] {
        let host = root.join(case).join("host");
        let git = |arg: &[&str], out: &str| json!({"program":"git","args":arg,"stdout":out,"stderr":"","exit":0});
        let head = git(&["rev-parse", "HEAD"], &commit);
        let tree_call = git(&["rev-parse", "HEAD^{tree}"], &tree);
        let status = git(&["status", "--porcelain", "--untracked-files=normal"], "");
        let bootstrap = |input: Value, out: &Value| {
            json!({"program":"chrono-host-bootstrap","args":["original-report-v1"],
            "stdin":input,"stdout":out.to_string(),"stderr":"","exit":0})
        };
        let mut calls = json!([head,tree_call,status,
            bootstrap(json!({"operation":"platform"}),&platform),
            bootstrap(json!({"operation":"retained","profile":PROFILE,"platform":platform,
                "source":source,"report":"{}","directory":front,"revision":null}),&summary),
            {"program":format!("publication/release/{FILE}"),"args":["adopt","--host-root",host,
                "--manifest",release.join("release.json"),"--source-dir",release,"--tool",TOOL],
                "stdout":adopted.to_string(),"stderr":"","exit":0},
            {"program":"shell","args":[host.join(".chrono-harness/install.sh"),"--host-root",host],
                "stdout":installed.to_string(),"stderr":"","exit":0,"installed_tool":host.join(DEST)},
            head,tree_call,status]);
        match case {
            "commit" => calls[7]["stdout"] = json!("c".repeat(40)),
            "tree" | "dirty" => calls[8]["stdout"] = json!("d".repeat(40)),
            "read" => calls[7]["exit"] = json!(39),
            "install" => calls[6]["exit"] = json!(17),
            "write" => calls[9]["block_receipt"] = json!("write/report/receipt.json"),
            _ => {}
        }
        if case == "dirty" {
            calls[9]["stdout"] = json!(" M file\n");
        }
        let mut script = json!({"job":"install","units":calls});
        script[json!(["execution-methods"]).to_string()] =
            json!({"stdin":{},"stdout":methods.to_string(),"stderr":"","exit":0});
        fs::write(root.join("mock.json"), script.to_string()).unwrap();
        fs::write(root.join("calls"), "0").unwrap();
        let out = Command::new(&exe)
            .env_clear()
            .env("TMPDIR", std::env::temp_dir())
            .env("PATH", &root)
            .current_dir(&root)
            .env("CHRONO_RELEASE_JOB", "install")
            .env("CHRONO_RELEASE_CHANNEL", "build")
            .env("CHRONO_RELEASE_RUN", "42")
            .env("CHRONO_RELEASE_ATTEMPT", "2")
            .env("CHRONO_RELEASE_DEPENDENCIES", needs.to_string())
            .args([".", case, "--install", "config", "test"])
            .output()
            .unwrap();
        let calls_done = fs::read_to_string(root.join("calls")).unwrap();
        assert_eq!(
            calls_done,
            (count + 2).to_string(),
            "{case}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let report = root.join(case).join("report");
        let target = report.join("receipt.json");
        if case == "write" {
            assert_eq!(out.status.code(), Some(2));
            assert!(target.is_dir());
            let io = fs::write(target, []).unwrap_err();
            assert_eq!(
                String::from_utf8(out.stderr).unwrap(),
                format!("E_RELEASE_DELIVERY: {io}\n")
            );
            continue;
        }
        let record: Value = serde_json::from_slice(&fs::read(target).unwrap()).unwrap();
        assert_eq!(record["schema"], "chrono-release-installation/v1");
        assert_eq!(record["identity"], identity);
        let processes = record["processes"].as_array().unwrap();
        assert_eq!(processes.len(), count);
        for (i, row) in processes.iter().enumerate() {
            let call = &calls[if i < 3 { i } else { i + 2 }];
            assert_eq!(row["exit_code"], call["exit"]);
            for stream in ["stdout", "stderr"] {
                assert_eq!(
                    fs::read(report.join(row[stream]["path"].as_str().unwrap())).unwrap(),
                    call[stream].as_str().unwrap().as_bytes()
                );
            }
        }
        if let Some(error) = expected {
            assert_eq!(out.status.code(), Some(2));
            assert_eq!(record["status"], "failed");
            assert!(record.get("result").is_none());
            assert_eq!(record["failure"], error);
            assert_eq!(String::from_utf8(out.stderr).unwrap(), format!("{error}\n"));
        } else {
            assert_eq!(out.status.code(), Some(0));
            assert!(out.stderr.is_empty());
            assert_eq!(record["status"], "passed");
            assert_eq!(record["result"], installed);
            assert!(record.get("failure").is_none());
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn installation_stops_before_launch_on_bad_originals_or_failed_adoption() {
    use self::installation_original as original;
    use chrono_host_release::{
        delivery::install_release,
        identity::{Channel, Identity},
        publication::{Commands, Reply},
    };
    use std::{collections::BTreeSet, os::unix::fs::PermissionsExt};

    const TOOL: &str = "chrono-distribution";
    const FILE: &str = "chrono-distribution-linux-x64";
    const URL: &str = "https://example.org/install.sh";
    const CHANGED: &str = "E_RELEASE_RECEIPT: original process/input bytes changed";
    const ADOPTION: &str = "E_RELEASE_DELIVERY: actual adoption result differs";
    struct Installer<'a> {
        host: &'a Path,
        release: &'a Path,
        build: bool,
        fault: &'a str,
        installed: &'a Value,
        calls: usize,
    }
    impl Commands for Installer<'_> {
        fn body(&mut self, _: &Value) -> Result<String, String> {
            panic!("installation cannot publish")
        }
        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            self.calls += 1;
            let host = self.host.to_str().unwrap();
            let release = self.release.to_str().unwrap();
            let mut adopted = json!({"version":"v1.2.3","lock":".chrono-harness/distribution.json","bootstrap":".chrono-harness/install.sh"});
            if self.fault == "version" {
                adopted["version"] = json!("v1.2.4");
            }
            if self.fault == "bootstrap" {
                adopted["bootstrap"] = json!("install.sh");
            }
            if self.fault == "lock" {
                adopted["lock"] = Value::Null;
            }
            let stdout = match (self.calls, self.build) {
                (1, true) => {
                    assert_eq!(program, format!("{release}/{FILE}"));
                    assert_eq!(
                        &args[..7],
                        [
                            "adopt",
                            "--host-root",
                            host,
                            "--manifest",
                            &format!("{release}/release.json"),
                            "--source-dir",
                            release,
                        ]
                    );
                    if self.fault == "multiple" {
                        assert_eq!(&args[7..], ["--tool", "alpha", "--tool", TOOL]);
                    } else {
                        assert_eq!(&args[7..], ["--tool", TOOL]);
                    }
                    if self.fault == "exit" {
                        return Ok(Reply {
                            exit: 17,
                            stdout: b"invalid".to_vec(),
                        });
                    }

                    adopted.to_string()
                }
                (1, false) => {
                    assert_eq!(program, "curl");
                    assert_eq!(
                        args,
                        [
                            "--disable",
                            "--proto",
                            "=https",
                            "--proto-redir",
                            "=https",
                            "--fail",
                            "--show-error",
                            "--location",
                            "--output",
                            &format!("{host}/install.sh"),
                            URL
                        ]
                    );
                    fs::write(
                        self.host.join("install.sh"),
                        if self.fault == "download" {
                            b"fail"
                        } else {
                            b"init"
                        },
                    )
                    .unwrap();
                    String::new()
                }
                (2, build) => {
                    assert_eq!(program, "shell");
                    let launcher = if build {
                        ".chrono-harness/install.sh"
                    } else {
                        "install.sh"
                    };
                    assert_eq!(
                        args,
                        [format!("{host}/{launcher}").as_str(), "--host-root", host]
                    );
                    if self.fault == "lock" {
                        return Ok(Reply {
                            exit: 0,
                            stdout: format!("{adopted}\nbad").into_bytes(),
                        });
                    }
                    let bin = self.host.join(".chrono-harness/bin");
                    fs::create_dir_all(&bin).unwrap();
                    if self.fault == "multiple" {
                        let other = bin.join("alpha");
                        fs::copy(self.release.join("alpha-linux-x64"), &other).unwrap();
                        fs::set_permissions(other, fs::Permissions::from_mode(0o755)).unwrap();
                    }
                    let tool = bin.join(TOOL);
                    fs::copy(self.release.join(FILE), &tool).unwrap();
                    fs::set_permissions(tool, fs::Permissions::from_mode(0o755)).unwrap();
                    if build {
                        self.installed.to_string()
                    } else {
                        format!("{adopted}\n{}", self.installed)
                    }
                }
                _ => panic!("unexpected {program}"),
            };
            Ok(Reply {
                exit: 0,
                stdout: stdout.into_bytes(),
            })
        }
    }

    for (channel, fault, calls, error) in [
        (Channel::Build, "version", 1, Some(ADOPTION)),
        (Channel::Build, "multiple", 2, None),
        (Channel::Build, "bootstrap", 1, Some(ADOPTION)),
        (Channel::Build, "exit", 1, Some("exited 17")),
        (Channel::Preview, "download", 1, Some(CHANGED)),
        (Channel::Stable, "lock", 2, Some(ADOPTION)),
        (Channel::Build, "stream", 0, Some(CHANGED)),
        (
            Channel::Stable,
            "name",
            0,
            Some("E_RELEASE_DELIVERY: installation asset filename mismatch"),
        ),
        (Channel::Stable, "asset", 0, Some(CHANGED)),
        (Channel::Build, "", 2, None),
        (Channel::Preview, "", 2, None),
        (Channel::Stable, "", 2, None),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let release = root.join("release");
        fs::create_dir(&release).unwrap();
        let host = root.join("host");
        let identity = Identity {
            channel,
            version: "v1.2.3".into(),
            source_commit: "a".repeat(40),
            source_tree: "b".repeat(40),
            verified_ci: None,
        };
        let build = identity.channel == Channel::Build;
        let tool = original(&release, FILE, b"tool");
        let file = if matches!(fault, "name" | "stream") {
            "wrong"
        } else {
            FILE
        };
        let mut manifest = json!({"schema":"chrono-release/v1","version":identity.version,
            "source_commit":identity.source_commit,"source_tree":identity.source_tree,
            "platforms":{"linux-x64":{(TOOL):{"file":file,"size":4,"sha256":tool["sha256"]}}}});
        let mut members = BTreeSet::from([TOOL.to_string()]);
        let mut assets = json!({"install.sh":original(&release,"install.sh",b"init"),(FILE):tool});
        if fault == "multiple" {
            members.insert("alpha".to_string());
            let extra = original(&release, "alpha-linux-x64", b"first");
            manifest["platforms"]["linux-x64"]["alpha"] =
                json!({"file":"alpha-linux-x64","size":5,"sha256":extra["sha256"]});
            assets["alpha-linux-x64"] = extra;
        }
        assets["release.json"] =
            original(&release, "release.json", manifest.to_string().as_bytes());
        if fault == "name" {
            assets["release.json"]["sha256"] = json!("0".repeat(64));
        }
        if fault == "asset" {
            fs::write(release.join(FILE), b"oops").unwrap();
        }
        let receipt = json!({"schema":"chrono-release-publication/v1","status":"passed","identity":identity,
            "result":{"mode":if build {"build"} else {"publish"},"release":{"draft":false,"tag_name":identity.version},"assets":assets},
            "processes":[{"stdout":original(root,"stdout",b"ok"),"stderr":original(root,"stderr",b""),"exit_code":0,
                "observation":{"failure":null,"exit_signal":null,"engine_exit_code":0}}]});
        fs::write(root.join("receipt.json"), receipt.to_string()).unwrap();
        if fault == "stream" {
            fs::write(root.join("stdout"), b"no").unwrap();
        }
        let mut installed = json!({"schema":"chrono-install-result/v1","version":identity.version,
            "source_commit":identity.source_commit,"source_tree":identity.source_tree,"platform":"linux-x64",
            "installed":[{"name":TOOL,"path":".chrono-harness/bin/chrono-distribution","sha256":tool["sha256"],"size":4}]});
        if fault == "multiple" {
            installed["installed"].as_array_mut().unwrap().push(json!({"name":"alpha","path":".chrono-harness/bin/alpha","size":5,"sha256":assets["alpha-linux-x64"]["sha256"]}));
        }
        let mut commands = Installer {
            host: &host,
            release: &release,
            build,
            fault,
            installed: &installed,
            calls: 0,
        };
        let actual = install_release(
            root,
            &host,
            &identity,
            "linux-x64",
            &members,
            "shell",
            "curl",
            "org/product",
            URL,
            &mut commands,
        );
        match error {
            Some("exited 17") => assert_eq!(
                actual.unwrap_err(),
                format!(
                    "E_RELEASE_DELIVERY: original {}/{FILE} exited 17",
                    release.display()
                )
            ),
            Some(e) => assert_eq!(actual.unwrap_err(), e, "{fault}"),
            None => assert_eq!(actual.unwrap(), installed),
        }
        assert_eq!(commands.calls, calls, "{fault}");
        assert_eq!(host.exists(), calls != 0, "{fault}");
    }
}

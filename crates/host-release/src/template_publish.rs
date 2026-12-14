//! Publish an accepted Copier template or binary release from the GitHub workflow.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[derive(PartialEq, Eq, Debug)]
pub enum Existing { Unrelated, Verify, Unfinished }

/// Another numbered preview can satisfy recovery only when it identifies the same landing.
pub fn landing_preview(different_tag: bool, same_series: bool, commit: bool, same_sha: bool,
                       published: bool) -> (choice: Existing)
    ensures
        (choice is Unrelated) == !(different_tag && same_series && commit && same_sha),
        (choice is Verify) == (different_tag && same_series && commit && same_sha && published),
        (choice is Unfinished) == (different_tag && same_series && commit && same_sha && !published),
{
    if !(different_tag && same_series && commit && same_sha) { Existing::Unrelated }
    else if published { Existing::Verify } else { Existing::Unfinished }
}

#[derive(PartialEq, Eq, Debug)]
pub enum HttpReply { Read, Missing, Error }

pub fn response_action(code: u16, successful: bool, optional: bool) -> (action: HttpReply)
    ensures
        (action is Missing) == (code == 404 && optional),
        (action is Read) == (200 <= code < 300 && successful),
        (action is Error) == (!(code == 404 && optional) && !(200 <= code < 300 && successful)),
{
    if code == 404 && optional { HttpReply::Missing }
    else if code >= 200 && code < 300 && successful { HttpReply::Read }
    else { HttpReply::Error }
}

pub fn missing_request_token(copier_cli: bool, token_present: bool) -> (missing: bool)
    ensures missing == (copier_cli && !token_present),
{ copier_cli && !token_present }

/// Which source-level request first consumes the token in the Python publication command.
pub fn token_at_landing(stable: bool, has_landing: bool) -> (first_landing: bool)
    ensures first_landing == (!stable && has_landing),
{ !stable && has_landing }

pub fn next_page(found: usize) -> (more: bool)
    ensures more == (found >= 100),
{ found >= 100 }
}

#[cfg(not(verus_keep_ghost))]
pub mod host {
    use super::super::component_cli::host::{Failure, json_input};
    use super::{Existing, landing_preview, next_page};
    use crate::publication::Commands;
    use crate::{codec, files, template_run};
    use serde_json::{Value, json};
    use std::{
        collections::BTreeMap,
        fs,
        path::{Path, PathBuf},
    };

    fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str, String> {
        row[key].as_str().ok_or_else(|| format!("missing {key}"))
    }
    fn number(row: &Value, key: &str) -> Result<u64, String> {
        row[key]
            .as_u64()
            .or_else(|| row[key].as_str()?.parse().ok())
            .ok_or_else(|| format!("invalid {key}"))
    }
    fn require(observed: bool, message: &str) -> Result<(), String> {
        if observed {
            Ok(())
        } else {
            Err(message.to_owned())
        }
    }
    /// The original source command invokes these release judges through the caller's PATH.
    pub trait PublishJudge {
        fn judge(&mut self, command: &str, request: Value) -> Result<Value, String>;
    }

    struct TemplateJudge;

    impl PublishJudge for TemplateJudge {
        fn judge(&mut self, command: &str, request: Value) -> Result<Value, String> {
            let text = request.to_string();
            match command {
                "template-publication-v1" => template_run::publication(text.as_bytes()),
                "template-release-v1" => {
                    template_run::release(text.as_bytes()).map(|()| Value::Null)
                }
                "template-binary-origins-v1" => template_run::binary_origins(text.as_bytes()),
                _ => Err(format!("unknown publication judge {command}")),
            }
        }
    }
    fn check_release(
        release: &Value,
        tag: &str,
        preview: bool,
        draft: bool,
        assets: &BTreeMap<String, String>,
        judge: &mut impl PublishJudge,
    ) -> Result<(), String> {
        let data =
            json!({"release":release,"tag":tag,"prerelease":preview,"draft":draft,"assets":assets});
        judge.judge("template-release-v1", data).map(|_| ())
    }
    fn check_ref(
        name: &str,
        sha: &str,
        reference: Value,
        judge: &mut impl PublishJudge,
    ) -> Result<(), String> {
        judge.judge(
            "template-publication-v1",
            json!({"kind":"ref","source":sha,"name":format!("refs/{name}"),"reference":reference}),
        )?;
        Ok(())
    }

    pub(crate) fn http_parts<'a>(
        reply: &'a crate::publication::Reply,
        method: &str,
        tail: &str,
    ) -> Result<(u16, &'a str, &'a [u8]), String> {
        let separator = reply
            .stdout
            .windows(4)
            .position(|w| w == b"\r\n\r\n")
            .map(|n| (n, 4))
            .or_else(|| {
                reply
                    .stdout
                    .windows(2)
                    .position(|w| w == b"\n\n")
                    .map(|n| (n, 2))
            })
            .ok_or_else(|| {
                format!(
                    "gh api {method} {tail} exited {} without an HTTP response",
                    reply.exit
                )
            })?;
        let header =
            std::str::from_utf8(&reply.stdout[..separator.0]).map_err(|e| e.to_string())?;
        let status_line = header.lines().next().ok_or("missing HTTP status")?;
        let mut words = status_line.split_ascii_whitespace();
        require(
            words.next().is_some_and(|v| v.starts_with("HTTP/")),
            "invalid HTTP status line",
        )?;
        let status = words
            .next()
            .ok_or("missing HTTP status")?
            .parse::<u16>()
            .map_err(|e| e.to_string())?;
        let body = &reply.stdout[separator.0 + separator.1..];
        Ok((status, status_line, body))
    }

    pub struct Github<'a, C> {
        pub commands: &'a mut C,
        pub repo: &'a str,
    }
    impl<C: Commands> Github<'_, C> {
        fn path(&self, tail: &str) -> String {
            format!("repos/{}/{tail}", self.repo)
        }
        fn request(
            &mut self,
            method: &str,
            tail: &str,
            data: Option<Value>,
            optional: bool,
        ) -> Result<Value, Failure> {
            let mut args = vec![
                "api".into(),
                "--method".into(),
                method.into(),
                self.path(tail),
                "--include".into(),
            ];
            if let Some(data) = data {
                args.extend(["--input".into(), self.commands.body(&data)?]);
            }
            let reply = self.commands.execute("gh", &args)?;
            // gh includes the transport status even for an HTTP error without a JSON body.
            let (status, status_line, body) = http_parts(&reply, method, tail)?;
            let action = super::response_action(status, reply.exit == 0, optional);
            if action == super::HttpReply::Missing {
                return Ok(Value::Null);
            }
            if action == super::HttpReply::Error {
                let detail = String::from_utf8_lossy(&body[..body.len().min(4096)]);
                let reason = status_line.splitn(3, ' ').nth(2).unwrap_or("");
                let native = format!("{status_line} ({method} {tail}): {detail:?}");
                return Err(
                    Failure::http(status, reason, method, tail, &detail, native).at("request.open")
                );
            }
            Ok(codec::json(body)?)
        }
        fn get(&mut self, tail: &str) -> Result<Value, Failure> {
            self.request("GET", tail, None, false)
        }
        fn optional(&mut self, tail: &str) -> Result<Value, Failure> {
            self.request("GET", tail, None, true)
                .map_err(|e| e.at("optional.request"))
        }
        fn write(&mut self, method: &str, tail: &str, data: Value) -> Result<Value, Failure> {
            self.request(method, tail, Some(data), false)
        }
        fn release_command(&mut self, args: &[String]) -> Result<(), String> {
            let mut argv = vec!["release".to_owned()];
            argv.extend_from_slice(args);
            argv.extend(["--repo".to_owned(), self.repo.to_owned()]);
            let reply = self.commands.execute("gh", &argv)?;
            use std::io::Write;
            std::io::stdout()
                .lock()
                .write_all(&reply.stdout)
                .map_err(|e| e.to_string())?;
            require(
                reply.exit == 0,
                &format!("gh release exited {}", reply.exit),
            )
        }
        fn config(&mut self, sha: &str) -> Result<Value, Failure> {
            super::super::template_plan::host::fixed_config(
                self.commands,
                self.repo,
                sha,
                Some("cannot read release config at fixed source"),
            )
        }

        fn jobs(&mut self, run: u64, attempt: u64) -> Result<Vec<Value>, String> {
            let argv = vec![
                "api".into(),
                "--paginate".into(),
                "--slurp".into(),
                self.path(&format!(
                    "actions/runs/{run}/attempts/{attempt}/jobs?per_page=100"
                )),
            ];
            let reply = self.commands.execute("gh", &argv)?;
            require(reply.exit == 0, "cannot read build attempt jobs")?;
            let pages: Vec<Value> =
                serde_json::from_slice(&reply.stdout).map_err(|e| e.to_string())?;
            let mut jobs = Vec::new();
            for page in pages {
                jobs.extend_from_slice(page["jobs"].as_array().ok_or("missing jobs")?);
            }
            Ok(jobs)
        }
        fn tagged(&mut self, tag: &str) -> Result<Value, Failure> {
            let public = self
                .optional(&format!("releases/tags/{tag}"))
                .map_err(|e| e.at("tag.optional"))?;
            if !public.is_null() {
                return Ok(public);
            }
            let mut found = None;
            let mut page = 1;
            loop {
                let list = self
                    .get(&format!("releases?per_page=100&page={page}"))
                    .map_err(|e| e.at("tag.page"))?;
                let rows = list.as_array().ok_or("expected release page")?;
                for row in rows {
                    if row["tag_name"] == tag {
                        require(found.is_none(), "ambiguous existing release")?;
                        found = Some(row.clone());
                    }
                }
                if !next_page(rows.len()) {
                    return Ok(found.unwrap_or(Value::Null));
                }
                page += 1;
            }
        }
        fn existing_landing(&mut self, tag: &str, sha: &str) -> Result<Option<String>, Failure> {
            let series = format!(
                "{}.",
                tag.rsplit_once('.').map_or(tag, |(prefix, _)| prefix)
            );
            let list = self
                .get(&format!("git/matching-refs/tags/{series}"))
                .map_err(|e| e.at("landing.refs"))?;
            for row in list.as_array().ok_or("invalid tag references")? {
                let reference = field(row, "ref")?;
                let name = reference.strip_prefix("refs/tags/").unwrap_or(reference);
                let same_series = name.strip_prefix(&series).is_some_and(|serial| {
                    crate::verified_recipe::delivery::decimal_text(serial.as_bytes(), false)
                });
                let facts = (
                    name != tag,
                    same_series,
                    row["object"]["type"] == "commit",
                    row["object"]["sha"] == sha,
                );
                if matches!(
                    landing_preview(facts.0, facts.1, facts.2, facts.3, false),
                    Existing::Unrelated
                ) {
                    continue;
                }
                let prior = self
                    .optional(&format!("releases/tags/{name}"))
                    .map_err(|e| e.at("landing.optional"))?;
                if matches!(
                    landing_preview(facts.0, facts.1, facts.2, facts.3, prior["draft"] == false),
                    Existing::Verify
                ) {
                    check_release(
                        &prior,
                        name,
                        true,
                        false,
                        &BTreeMap::new(),
                        &mut TemplateJudge,
                    )?;
                    return Ok(Some(name.to_string()));
                }
                return Err(format!(
                    "unfinished preview {name} already refers to the selected landing"
                )
                .into());
            }
            Ok(None)
        }
        fn state(
            &mut self,
            tag: &str,
            sha: &str,
            preview: bool,
            digests: &BTreeMap<String, String>,
            release: &Value,
            judge: &mut impl PublishJudge,
        ) -> Result<Value, String> {
            let reference = self.optional(&format!("git/ref/tags/{tag}"))?;
            judge.judge("template-publication-v1",
                json!({"kind":"state","source":sha,"tag":tag,"reference":reference,"prerelease":preview,"release":release,"assets":digests}),
            )
        }
    }

    pub(crate) fn binary_names(binary: &str) -> [String; 2] {
        [
            format!("{binary}-macos-aarch64"),
            format!("{binary}-linux-x86_64"),
        ]
    }
    fn checksums(
        dir: &Path,
        binary: &str,
        source_files: &BTreeMap<String, Vec<u8>>,
        judge: &mut impl PublishJudge,
        original: bool,
    ) -> Result<BTreeMap<String, String>, String> {
        let mut expected = BTreeMap::new();
        for name in binary_names(binary) {
            let (digest, _) = files::file_identity(&dir.join(&name))?;
            expected.insert(name, digest);
        }
        for (name, bytes) in source_files {
            let digest = files::sha256(bytes);
            let (actual, _) = files::file_identity(&dir.join(name))?;
            require(
                actual == digest,
                &format!("release file differs from fixed source: {name}"),
            )?;
            expected.insert(name.clone(), digest);
        }
        let path = dir.join("SHA256SUMS");
        let manifest = fs::read_to_string(&path).map_err(|e| e.to_string())?;
        let lines: Vec<String> = manifest.lines().map(str::to_owned).collect();
        if original {
            let rows: Vec<_> = binary_names(binary)
                .iter()
                .map(|name| format!("{}  {name}", expected[name]))
                .collect();
            judge.judge(
                "template-publication-v1",
                json!({"kind":"checksums","lines":lines,"expected":rows}),
            )?;
        } else {
            let rows = expected
                .iter()
                .map(|(name, digest)| format!("{digest}  {name}"))
                .collect();
            template_run::verify_manifest_lines(rows, lines)?;
        }
        expected.insert("SHA256SUMS".into(), files::sha256(manifest.as_bytes()));
        Ok(expected)
    }
    fn release_assets(digests: &BTreeMap<String, String>) -> BTreeMap<String, String> {
        digests
            .iter()
            .map(|(key, digest)| (key.clone(), format!("sha256:{digest}")))
            .collect()
    }
    pub fn notes_json(value: &Value, pretty: bool) -> Result<String, String> {
        let raw = if pretty {
            serde_json::to_string_pretty(value)
        } else {
            serde_json::to_string(value)
        }
        .map_err(|e| e.to_string())?;
        let mut text = String::new();
        let mut in_string = false;
        let mut escaped = false;
        for ch in raw.chars() {
            if !ch.is_ascii() || ch == '\x7f' {
                use std::fmt::Write;
                for word in ch.encode_utf16(&mut [0; 2]) {
                    write!(text, "\\u{word:04x}").unwrap();
                }
            } else {
                text.push(ch);
                if !in_string && !pretty && matches!(ch, ',' | ':') {
                    text.push(' ');
                }
                if ch == '"' && !escaped {
                    in_string = !in_string;
                }
                escaped = in_string && ch == '\\' && !escaped;
            }
        }
        Ok(text)
    }

    pub struct Env(pub BTreeMap<String, String>);
    impl Env {
        fn read(&self, key: &str) -> Result<&str, Failure> {
            self.0
                .get(key)
                .map(String::as_str)
                .ok_or_else(|| Failure::key(key))
        }
        fn value(&self, key: &str) -> Result<Value, Failure> {
            json_input(self.read(key)?)
        }
        fn integer(&self, key: &str) -> Result<u64, String> {
            self.read(key)?
                .parse()
                .map_err(|_| format!("invalid {key}"))
        }
    }
    pub fn origins<C: Commands>(
        gh: &mut Github<C>,
        env: &Env,
        config: &Value,
        sha: &str,
        binary: &str,
        digests: &BTreeMap<String, String>,
    ) -> Result<Value, String> {
        origins_component(gh, env, config, sha, binary, digests, &mut TemplateJudge)
            .map_err(Failure::native)
    }

    fn origins_component<C: Commands>(
        gh: &mut Github<C>,
        env: &Env,
        config: &Value,
        sha: &str,
        binary: &str,
        digests: &BTreeMap<String, String>,
        judge: &mut impl PublishJudge,
    ) -> Result<Value, Failure> {
        let data = fs::read(env.read("GITHUB_EVENT_PATH")?).map_err(|e| e.to_string())?;
        let event = codec::json(&data)?;
        let check_id = number(&event["workflow_run"], "id")?;
        let check_attempt = number(&event["workflow_run"], "run_attempt")?;
        let run_id = env.integer("GITHUB_RUN_ID")?;
        let mut query = json!({"repository":gh.repo,"binary":binary,"source":sha,"workflow":field(&config["check"],"file")?,
            "check_id":check_id,"check_attempt":check_attempt,"check":gh.get(&format!("actions/runs/{check_id}/attempts/{check_attempt}"))?,
            "run_id":run_id,"current_attempt":env.integer("GITHUB_RUN_ATTEMPT")?,"workflow_sha":env.read("GITHUB_SHA")?});
        let outputs = env.value("BUILD_RECEIPTS")?;
        let mut attempts = BTreeMap::new();
        for (key, platform) in [("macos", "macos-aarch64"), ("linux", "linux-x86_64")] {
            let selected = codec::json(field(&outputs, key)?.as_bytes())?;
            let attempt = number(&selected, "attempt")?;
            let artifact = number(&selected, "id")?;
            if let std::collections::btree_map::Entry::Vacant(entry) = attempts.entry(attempt) {
                entry.insert((
                    gh.get(&format!("actions/runs/{run_id}/attempts/{attempt}"))?,
                    gh.jobs(run_id, attempt)?,
                ));
            }
            let (run, jobs) = &attempts[&attempt];
            query[key] = json!({"selected_run":number(&selected,"run")?,"attempt":attempt,"artifact_id":artifact,
                "archive":selected["archive"],"file":selected["file"],"downloaded":digests.get(&format!("{binary}-{platform}")).ok_or("missing build digest")?,
                "run":run,"jobs":jobs,"artifact":gh.get(&format!("actions/artifacts/{artifact}"))?});
        }
        Ok(judge.judge("template-binary-origins-v1", query)?)
    }
    fn draft_notes(
        release: &Value,
        expected: &str,
        verify: bool,
        judge: &mut impl PublishJudge,
    ) -> Result<bool, String> {
        judge.judge("template-publication-v1",json!({"kind":"draft","release":release,"origins":true,"verify":verify,"expected":expected}))?
            .as_bool().ok_or_else(||"invalid draft decision".into())
    }
    fn asset_command<C: Commands>(
        gh: &mut Github<C>,
        tag: &str,
        directory: &Path,
    ) -> Result<(), String> {
        gh.release_command(&[
            "download".into(),
            tag.into(),
            "--dir".into(),
            directory
                .to_str()
                .ok_or("invalid release directory")?
                .into(),
        ])
    }

    pub fn publish<C: Commands>(gh: &mut Github<C>, env: &Env) -> Result<Option<String>, String> {
        publish_component(gh, env).map_err(Failure::native)
    }

    pub fn publish_component<C: Commands>(
        gh: &mut Github<C>,
        env: &Env,
    ) -> Result<Option<String>, Failure> {
        publish_script(gh, env, true)
    }

    pub fn publish_script<C: Commands>(
        gh: &mut Github<C>,
        env: &Env,
        request_token_available: bool,
    ) -> Result<Option<String>, Failure> {
        publish_from(gh, env, request_token_available, &mut TemplateJudge, false)
    }

    fn publish_from<C: Commands>(
        gh: &mut Github<C>,
        env: &Env,
        request_token_available: bool,
        judge: &mut impl PublishJudge,
        original: bool,
    ) -> Result<Option<String>, Failure> {
        let mode = env
            .read("MODE")
            .map_err(|e| e.at("main.input_generator").at("main.inputs"))?;
        let tag = env
            .read("TAG")
            .map_err(|e| e.at("main.input_generator").at("main.inputs"))?;
        let sha = env
            .read("SOURCE_SHA")
            .map_err(|e| e.at("main.input_generator").at("main.inputs"))?;
        let config = gh.config(sha).map_err(|e| e.at("main.config"))?;
        require(
            matches!(mode, "preview" | "stable"),
            "unsupported publication mode",
        )?;
        let binary = match field(&config, "kind")? {
            "copier" => None,
            "binary" => Some(field(&config, "binary")?),
            _ => return Err("unsupported product".into()),
        };
        let dist = PathBuf::from(env.read("DIST").map_err(|e| e.at("main.dist"))?);
        if !dist.is_dir() {
            fs::create_dir(&dist).map_err(|e| Failure::io(e, &dist))?;
        }
        let stable = mode == "stable";
        let landing = !original
            && super::token_at_landing(stable, env.0.get("LANDING").is_some_and(|s| !s.is_empty()));
        if !request_token_available {
            let failure = Failure::key("GH_TOKEN").at("request.token");
            return Err(if landing {
                failure.at("landing.refs").at("main.landing")
            } else {
                failure
                    .at("optional.request")
                    .at("tag.optional")
                    .at("main.tag")
            });
        }
        if let Some(existing) = if landing {
            gh.existing_landing(tag, sha)
                .map_err(|e| e.at("main.landing"))?
        } else {
            None
        } {
            return Ok(Some(format!(
                "Dependency landing {sha} already has preview {existing}"
            )));
        }
        let mut release = gh.tagged(tag).map_err(|e| e.at("main.tag"))?;
        let source_files = if original {
            BTreeMap::new()
        } else {
            super::super::template_plan::host::release_files(gh.commands, gh.repo, sha, &config)?
        };
        if let Some(bin) = binary.filter(|_| !stable) {
            let mut lines = String::new();
            for name in binary_names(bin) {
                let (digest, _) = files::file_identity(&dist.join(&name))?;
                lines.push_str(&format!("{digest}  {name}\n"));
            }
            for (name, bytes) in &source_files {
                let path = files::prepare_publication(&dist, name)?;
                fs::write(&path, bytes).map_err(|e| Failure::io(e, &path))?;
                lines.push_str(&format!("{}  {name}\n", files::sha256(bytes)));
            }
            fs::write(dist.join("SHA256SUMS"), lines).map_err(|e| e.to_string())?;
        }
        if stable {
            let parent = env.read("PREVIEW").map_err(|e| e.at("main.preview"))?;
            let (version, _) = super::super::template_plan::host::preview_id(parent)?;
            require(
                tag.strip_prefix('v') == Some(version),
                "stable tag differs from public preview version",
            )?;
            let name = format!("tags/{parent}");
            let reference = gh
                .get(&format!("git/ref/{name}"))
                .map_err(|e| e.at("main.preview_ref"))?;
            check_ref(&name, sha, reference, judge)?;
            if binary.is_some() {
                asset_command(gh, parent, &dist)?;
            }
        }
        let digests = binary
            .map(|bin| checksums(&dist, bin, &source_files, judge, original))
            .transpose()?
            .unwrap_or_default();
        let assets = release_assets(&digests);
        let origins = if !stable {
            binary
                .map(|bin| origins_component(gh, env, &config, sha, bin, &digests, judge))
                .transpose()?
        } else {
            None
        };
        if stable {
            let parent = env.read("PREVIEW").map_err(|e| e.at("main.preview"))?;
            check_release(
                &gh.get(&format!("releases/tags/{parent}"))
                    .map_err(|e| e.at("main.preview_release"))?,
                parent,
                true,
                false,
                &assets,
                judge,
            )?;
        }
        let decision = gh.state(tag, sha, !stable, &digests, &release, judge)?;
        if decision["action"] == "replay" {
            if let Some(bin) = binary {
                let tmp = tempfile::tempdir().map_err(|e| e.to_string())?;
                asset_command(gh, tag, tmp.path())?;
                check_release(
                    &release,
                    tag,
                    !stable,
                    false,
                    &release_assets(&checksums(tmp.path(), bin, &source_files, judge, original)?),
                    judge,
                )?;
            }
            if stable {
                check_ref(
                    "heads/main",
                    sha,
                    gh.get("git/ref/heads/main")
                        .map_err(|e| e.at("main.replayed_head"))?,
                    judge,
                )?;
            }
            return Ok(None);
        }
        let name = format!("tags/{tag}");
        let reference = if decision["create_tag"] == true {
            gh.write(
                "POST",
                "git/refs",
                json!({"ref":format!("refs/{name}"),"sha":sha}),
            )?
        } else {
            gh.get(&format!("git/ref/{name}"))?
        };
        check_ref(&name, sha, reference, judge)?;
        let mut notes = if stable {
            format!("Verified preview {} at {sha}", env.read("PREVIEW")?)
        } else {
            format!("Preview of {sha}")
        };
        if landing {
            require(
                binary.is_none(),
                "unexpected dependency landing for binary publication",
            )?;
            let receipt = env.value("LANDING")?;
            require(
                receipt["sha"] == sha,
                "landing preview source differs from publication",
            )?;
            notes = format!(
                "Preview of {sha}\n\nDependency landing\n{}",
                notes_json(&receipt, false)?
            );
        }
        if let Some(ref evidence) = origins {
            notes.push_str(&format!(
                "\n\nBuild origins\n\n```json\n{}\n```",
                notes_json(evidence, true)?
            ));
        }
        if decision["action"] == "create" {
            release=gh.write("POST","releases",json!({"tag_name":tag,"target_commitish":sha,"name":tag,"body":notes,"draft":true,"prerelease":!stable}))?;
        }
        let address = format!("releases/{}", number(&release, "id")?);
        let current = gh.get(&address).map_err(|e| e.at("main.current"))?;
        let decision = gh.state(tag, sha, !stable, &digests, &current, judge)?;
        require(decision["action"] == "resume", "expected a verified draft")?;
        let has_origins = origins.is_some() || landing;
        if has_origins && draft_notes(&current, &notes, false, judge)? {
            gh.write("PATCH", &address, json!({"body":notes}))?;
        }
        let missing = decision["missing"].as_array().ok_or("invalid upload set")?;
        if !missing.is_empty() {
            let mut args = vec!["upload".into(), tag.into()];
            for asset in missing {
                let path = dist.join(asset.as_str().ok_or("invalid asset name")?);
                args.push(path.to_str().ok_or("invalid release directory")?.to_owned());
            }
            gh.release_command(&args)?;
        }
        let draft = gh.get(&address).map_err(|e| e.at("main.draft"))?;
        check_release(&draft, tag, !stable, true, &assets, judge)?;
        if has_origins {
            draft_notes(&draft, &notes, true, judge)?;
        }
        check_ref(&name, sha, gh.get(&format!("git/ref/{name}"))?, judge)?;
        if stable {
            let mut main = gh
                .get("git/ref/heads/main")
                .map_err(|e| e.at("main.head"))?;
            if judge.judge(
                "template-publication-v1",
                json!({"kind":"main","source":sha,"reference":main}),
            )? == true
            {
                main = gh.write(
                    "PATCH",
                    "git/refs/heads/main",
                    json!({"sha":sha,"force":false}),
                )?;
            }
            check_ref("heads/main", sha, main, judge)?;
        }
        let published = gh
            .write("PATCH", &address, json!({"draft":false}))
            .map_err(|e| e.at("main.publish"))?;
        check_release(&published, tag, !stable, false, &assets, judge)?;
        Ok(None)
    }
    pub fn run() -> Result<(), Failure> {
        run_mode(false)
    }

    pub fn run_mode(copier_cli: bool) -> Result<(), Failure> {
        let mut commands = crate::publication::content::template_commands_for(copier_cli)?;
        run_from(&mut commands, &mut TemplateJudge, copier_cli, false)
    }

    /// Use the original host's command and network implementations for each publication operation.
    pub fn run_original(
        commands: &mut impl Commands,
        judge: &mut impl PublishJudge,
    ) -> Result<(), Failure> {
        run_from(commands, judge, true, true)
    }

    fn run_from(
        commands: &mut impl Commands,
        judge: &mut impl PublishJudge,
        copier_cli: bool,
        original: bool,
    ) -> Result<(), Failure> {
        let keys = [
            "MODE",
            "TAG",
            "SOURCE_SHA",
            "DIST",
            "PREVIEW",
            "LANDING",
            "GITHUB_EVENT_PATH",
            "BUILD_RECEIPTS",
            "GITHUB_RUN_ID",
            "GITHUB_RUN_ATTEMPT",
            "GITHUB_SHA",
        ];
        let env = Env(keys
            .into_iter()
            .filter_map(|k| std::env::var(k).ok().map(|v| (k.to_owned(), v)))
            .collect());
        let repo = super::super::component_cli::host::env("GITHUB_REPOSITORY")
            .map_err(|e| e.at("publish.repository"))?;
        if let Some(line) = publish_from(
            &mut Github {
                commands,
                repo: &repo,
            },
            &env,
            !super::missing_request_token(copier_cli, std::env::var_os("GH_TOKEN").is_some()),
            judge,
            original,
        )
        .map_err(|e| (if original { e.source_request() } else { e }).at("publish.call"))?
        {
            println!("{line}");
        }
        Ok(())
    }
}

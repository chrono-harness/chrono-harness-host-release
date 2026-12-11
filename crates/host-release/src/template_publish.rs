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

pub fn next_page(found: usize) -> (more: bool)
    ensures more == (found >= 100),
{ found >= 100 }
}

#[cfg(not(verus_keep_ghost))]
pub mod host {
    use super::{Existing, landing_preview, next_page};
    use crate::publication::{Commands, api, read_api};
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
    fn publication(data: Value) -> Result<Value, String> {
        template_run::publication(data.to_string().as_bytes())
    }
    fn check_release(
        release: &Value,
        tag: &str,
        preview: bool,
        draft: bool,
        assets: &BTreeMap<String, String>,
    ) -> Result<(), String> {
        let data =
            json!({"release":release,"tag":tag,"prerelease":preview,"draft":draft,"assets":assets});
        template_run::release(data.to_string().as_bytes())
    }
    fn check_ref(name: &str, sha: &str, reference: Value) -> Result<(), String> {
        publication(
            json!({"kind":"ref","name":format!("refs/{name}"),"source":sha,"reference":reference}),
        )?;
        Ok(())
    }

    pub struct Github<'a, C> {
        pub commands: &'a mut C,
        pub repo: &'a str,
    }
    impl<C: Commands> Github<'_, C> {
        fn path(&self, tail: &str) -> String {
            format!("repos/{}/{tail}", self.repo)
        }
        fn get(&mut self, tail: &str) -> Result<Value, String> {
            read_api(self.commands, self.path(tail))
        }
        fn optional(&mut self, tail: &str) -> Result<Value, String> {
            Ok(api(self.commands, "GET", self.path(tail), None, true)?.unwrap_or(Value::Null))
        }
        fn write(&mut self, method: &str, tail: &str, data: Value) -> Result<Value, String> {
            api(self.commands, method, self.path(tail), Some(data), false)?
                .ok_or_else(|| "missing GitHub write result".into())
        }
        fn release_command(&mut self, args: &[String]) -> Result<(), String> {
            let mut argv = vec!["release".to_owned()];
            argv.extend_from_slice(args);
            argv.extend(["--repo".to_owned(), self.repo.to_owned()]);
            let reply = self.commands.execute("gh", &argv)?;
            require(
                reply.exit == 0,
                &format!("gh release exited {}", reply.exit),
            )
        }
        fn config(&mut self, sha: &str) -> Result<Value, String> {
            require(
                sha.len() == 40
                    && sha
                        .bytes()
                        .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)),
                "release config requires a commit SHA",
            )?;
            let argv = vec![
                "api".into(),
                "-H".into(),
                "Accept: application/vnd.github.raw+json".into(),
                self.path(&format!("contents/.chrono-harness/release.json?ref={sha}")),
            ];
            let reply = self.commands.execute("gh", &argv)?;
            require(
                reply.exit == 0,
                "cannot read release config at fixed source",
            )?;
            codec::json(&reply.stdout)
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
        fn tagged(&mut self, tag: &str) -> Result<Value, String> {
            let public = self.optional(&format!("releases/tags/{tag}"))?;
            if !public.is_null() {
                return Ok(public);
            }
            let mut found = None;
            let mut page = 1;
            loop {
                let list = self.get(&format!("releases?per_page=100&page={page}"))?;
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
        fn existing_landing(&mut self, tag: &str, sha: &str) -> Result<Option<String>, String> {
            let series = format!(
                "{}.",
                tag.rsplit_once('.').map_or(tag, |(prefix, _)| prefix)
            );
            let list = self.get(&format!("git/matching-refs/tags/{series}"))?;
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
                let prior = self.optional(&format!("releases/tags/{name}"))?;
                if matches!(
                    landing_preview(facts.0, facts.1, facts.2, facts.3, prior["draft"] == false),
                    Existing::Verify
                ) {
                    check_release(&prior, name, true, false, &BTreeMap::new())?;
                    return Ok(Some(name.to_string()));
                }
                return Err(format!(
                    "unfinished preview {name} already refers to the selected landing"
                ));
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
        ) -> Result<Value, String> {
            let reference = self.optional(&format!("git/ref/tags/{tag}"))?;
            publication(
                json!({"kind":"state","source":sha,"tag":tag,"reference":reference,"prerelease":preview,"release":release,"assets":digests}),
            )
        }
    }

    fn binary_names(binary: &str) -> [String; 2] {
        [
            format!("{binary}-macos-aarch64"),
            format!("{binary}-linux-x86_64"),
        ]
    }
    fn checksums(dir: &Path, binary: &str) -> Result<BTreeMap<String, String>, String> {
        let mut expected = BTreeMap::new();
        for name in binary_names(binary) {
            let (digest, _) = files::file_identity(&dir.join(&name))?;
            expected.insert(name, digest);
        }
        let path = dir.join("SHA256SUMS");
        let manifest = fs::read_to_string(&path).map_err(|e| e.to_string())?;
        let lines: Vec<_> = manifest.lines().collect();
        let rows: Vec<_> = expected
            .iter()
            .map(|(name, digest)| format!("{digest}  {name}"))
            .collect();
        publication(json!({"kind":"checksums","lines":lines,"expected":rows}))?;
        expected.insert("SHA256SUMS".into(), files::sha256(manifest.as_bytes()));
        Ok(expected)
    }
    fn release_assets(digests: &BTreeMap<String, String>) -> BTreeMap<String, String> {
        digests
            .iter()
            .map(|(key, digest)| (key.clone(), format!("sha256:{digest}")))
            .collect()
    }
    fn notes_json(value: &Value, pretty: bool) -> Result<String, String> {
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
            if !ch.is_ascii() {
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
        fn read(&self, key: &str) -> Result<&str, String> {
            self.0
                .get(key)
                .map(String::as_str)
                .ok_or_else(|| format!("missing {key}"))
        }
        fn value(&self, key: &str) -> Result<Value, String> {
            codec::json(self.read(key)?.as_bytes())
        }
        fn integer(&self, key: &str) -> Result<u64, String> {
            self.read(key)?
                .parse()
                .map_err(|_| format!("invalid {key}"))
        }
    }
    fn origins<C: Commands>(
        gh: &mut Github<C>,
        env: &Env,
        config: &Value,
        sha: &str,
        binary: &str,
        digests: &BTreeMap<String, String>,
    ) -> Result<Value, String> {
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
        template_run::binary_origins(query.to_string().as_bytes())
    }
    fn draft_notes(release: &Value, expected: &str, verify: bool) -> Result<bool, String> {
        publication(json!({"kind":"draft","release":release,"origins":true,"verify":verify,"expected":expected}))?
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
        let mode = env.read("MODE")?;
        let tag = env.read("TAG")?;
        let sha = env.read("SOURCE_SHA")?;
        let config = gh.config(sha)?;
        require(
            matches!(mode, "preview" | "stable"),
            "unsupported publication mode",
        )?;
        let binary = match field(&config, "kind")? {
            "copier" => None,
            "binary" => Some(field(&config, "binary")?),
            _ => return Err("unsupported product".into()),
        };
        let dist = PathBuf::from(env.read("DIST")?);
        if !dist.is_dir() {
            fs::create_dir(&dist).map_err(|e| e.to_string())?;
        }
        let stable = mode == "stable";
        let landing = !stable && env.0.get("LANDING").is_some_and(|s| !s.is_empty());
        if landing && let Some(existing) = gh.existing_landing(tag, sha)? {
            return Ok(Some(format!(
                "Dependency landing {sha} already has preview {existing}"
            )));
        }
        let mut release = gh.tagged(tag)?;
        if !stable && let Some(bin) = binary {
            let mut lines = String::new();
            for name in binary_names(bin) {
                let (digest, _) = files::file_identity(&dist.join(&name))?;
                lines.push_str(&format!("{digest}  {name}\n"));
            }
            fs::write(dist.join("SHA256SUMS"), lines).map_err(|e| e.to_string())?;
        }
        if stable {
            let parent = env.read("PREVIEW")?;
            let name = format!("tags/{parent}");
            check_ref(&name, sha, gh.get(&format!("git/ref/{name}"))?)?;
            if binary.is_some() {
                asset_command(gh, parent, &dist)?;
            }
        }
        let digests = binary
            .map(|bin| checksums(&dist, bin))
            .transpose()?
            .unwrap_or_default();
        let assets = release_assets(&digests);
        let origins = if !stable {
            binary
                .map(|bin| origins(gh, env, &config, sha, bin, &digests))
                .transpose()?
        } else {
            None
        };
        if stable {
            let parent = env.read("PREVIEW")?;
            check_release(
                &gh.get(&format!("releases/tags/{parent}"))?,
                parent,
                true,
                false,
                &assets,
            )?;
        }
        let decision = gh.state(tag, sha, !stable, &digests, &release)?;
        if decision["action"] == "replay" {
            if let Some(bin) = binary {
                let tmp = tempfile::tempdir().map_err(|e| e.to_string())?;
                asset_command(gh, tag, tmp.path())?;
                check_release(
                    &release,
                    tag,
                    !stable,
                    false,
                    &release_assets(&checksums(tmp.path(), bin)?),
                )?;
            }
            if stable {
                check_ref("heads/main", sha, gh.get("git/ref/heads/main")?)?;
            }
            return Ok(None);
        }
        if decision["create_tag"] == true {
            gh.write(
                "POST",
                "git/refs",
                json!({"ref":format!("refs/tags/{tag}"),"sha":sha}),
            )?;
        }
        let name = format!("tags/{tag}");
        check_ref(&name, sha, gh.get(&format!("git/ref/{name}"))?)?;
        let mut notes = if stable {
            format!(
                "Verified preview {}\nConsumer acceptance: {}",
                env.read("PREVIEW")?,
                env.read("PROOF")?
            )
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
        let current = gh.get(&address)?;
        let decision = gh.state(tag, sha, !stable, &digests, &current)?;
        require(decision["action"] == "resume", "expected a verified draft")?;
        let has_origins = origins.is_some() || landing;
        if has_origins && draft_notes(&current, &notes, false)? {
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
        let draft = gh.get(&address)?;
        check_release(&draft, tag, !stable, true, &assets)?;
        if has_origins {
            draft_notes(&draft, &notes, true)?;
        }
        check_ref(&name, sha, gh.get(&format!("git/ref/{name}"))?)?;
        if stable {
            let mut main = gh.get("git/ref/heads/main")?;
            if publication(json!({"kind":"main","source":sha,"reference":main}))? == true {
                main = gh.write(
                    "PATCH",
                    "git/refs/heads/main",
                    json!({"sha":sha,"force":false}),
                )?;
            }
            check_ref("heads/main", sha, main)?;
        }
        let published = gh.write("PATCH", &address, json!({"draft":false}))?;
        check_release(&published, tag, !stable, false, &assets)?;
        Ok(None)
    }
    pub fn run() -> Result<(), String> {
        let keys = [
            "MODE",
            "TAG",
            "SOURCE_SHA",
            "DIST",
            "PREVIEW",
            "PROOF",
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
        let repo = std::env::var("GITHUB_REPOSITORY").map_err(|e| e.to_string())?;
        let mut commands = crate::publication::content::roadmap_commands()?;
        if let Some(line) = publish(
            &mut Github {
                commands: &mut commands,
                repo: &repo,
            },
            &env,
        )? {
            println!("{line}");
        }
        Ok(())
    }
}

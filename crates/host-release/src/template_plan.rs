//! Select the exact Copier release, source commit and downstream acceptance run.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn landing_workflow(copier: bool, enabled: bool, selected_workflow: bool, repositories: bool,
                        completed: bool, success: bool) -> (valid: bool)
    ensures valid == (copier && enabled && selected_workflow && repositories && completed && success),
{ copier && enabled && selected_workflow && repositories && completed && success }

pub fn actions_merged(merger: bool, automatic: bool) -> (accepted: bool)
    ensures accepted == (merger && automatic),
{ merger && automatic }

pub fn merge_parent_matches(same_commit: bool, two_parents: bool, valid_ids: bool, same_repo: bool, head: bool) -> (valid: bool)
    ensures valid == (same_commit && two_parents && valid_ids && same_repo && head),
{ same_commit && two_parents && valid_ids && same_repo && head }
}

#[cfg(not(verus_keep_ghost))]
pub mod host {
    use crate::publication::Commands;
    use crate::verified_recipe::{component_pin, delivery};
    use crate::{codec, template_run};
    use serde_json::{Value, json};
    use std::fs::{self, OpenOptions};
    use std::io::{BufWriter, Write};
    use std::path::Path;

    fn field<'a>(doc: &'a Value, key: &str) -> Result<&'a str, String> {
        doc[key].as_str().ok_or_else(|| format!("missing {key}"))
    }
    fn integer(doc: &Value, key: &str) -> Result<u64, String> {
        doc[key].as_u64().ok_or_else(|| format!("invalid {key}"))
    }
    fn check(ok: bool, message: &str) -> Result<(), String> {
        if ok { Ok(()) } else { Err(message.to_owned()) }
    }
    fn promotion(data: Value) -> Result<Value, String> {
        template_run::promotion(data.to_string().as_bytes())
    }
    fn checked_run(
        run: &Value,
        repo: &str,
        branch: &str,
        workflow: &str,
        sha: &str,
        evidence: Option<&Value>,
    ) -> Result<(), String> {
        let mut doc =
            json!({"run":run,"repository":repo,"branch":branch,"workflow":workflow,"sha":sha});
        if let Some(evidence) = evidence {
            doc["landing"] = evidence.clone();
        }
        template_run::check(doc.to_string().as_bytes())
    }
    fn same_repo(run: &Value, repo: &str) -> bool {
        run["repository"]["full_name"] == repo && run["head_repository"]["full_name"] == repo
    }
    fn sha(s: &str) -> bool {
        component_pin::source_commit(s.as_bytes())
    }
    fn locator(title: &str, prefix: &str) -> Result<(u64, u64), String> {
        let (r, a) = title
            .strip_prefix(prefix)
            .and_then(|s| s.split_once('/'))
            .ok_or("invalid landing run locator")?;
        check(
            [r, a]
                .into_iter()
                .all(|v| delivery::decimal_text(v.as_bytes(), false)),
            "invalid landing run locator",
        )?;
        Ok((
            r.parse().map_err(|_| "invalid landing run")?,
            a.parse().map_err(|_| "invalid landing attempt")?,
        ))
    }

    pub struct Github<'a, C> {
        pub commands: &'a mut C,
    }
    impl<C: Commands> Github<'_, C> {
        fn call(&mut self, args: &[String]) -> Result<Value, String> {
            let reply = self.commands.execute("gh", args)?;
            check(
                reply.exit == 0,
                &format!("gh {} exited {}", args.join(" "), reply.exit),
            )?;
            codec::json(&reply.stdout)
        }
        fn get(&mut self, repo: &str, path: &str) -> Result<Value, String> {
            self.call(&["api".into(), format!("repos/{repo}/{path}")])
        }
        fn rows(&mut self, repo: &str, path: &str, key: &str) -> Result<Vec<Value>, String> {
            let pages = self.call(&[
                "api".into(),
                "--paginate".into(),
                "--slurp".into(),
                format!("repos/{repo}/{path}"),
            ])?;
            let mut rows = Vec::new();
            for page in pages.as_array().ok_or("invalid paginated response")? {
                rows.extend_from_slice(page[key].as_array().ok_or("invalid response page")?);
            }
            Ok(rows)
        }
        fn contents(&mut self, repo: &str, path: &str, revision: &str) -> Result<String, String> {
            use base64::{Engine, engine::general_purpose::STANDARD};
            let data = self.get(repo, &format!("contents/{path}?ref={revision}"))?;
            let content: Vec<u8> = field(&data, "content")?
                .bytes()
                .filter(|c| !c.is_ascii_whitespace())
                .collect();
            String::from_utf8(STANDARD.decode(content).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())
        }
        fn config(&mut self, repo: &str, revision: &str) -> Result<Value, String> {
            check(sha(revision), "release config requires a commit SHA")?;
            codec::json(
                self.contents(repo, ".chrono-harness/release.json", revision)?
                    .as_bytes(),
            )
        }
        fn reference(&mut self, repo: &str, name: &str) -> Result<String, String> {
            let data = self.get(repo, &format!("git/ref/{name}"))?;
            let object = &data["object"];
            let revision = field(object, "sha")?;
            check(
                object["type"] == "commit" && sha(revision),
                &format!("{name} must point directly to a commit"),
            )?;
            Ok(revision.to_owned())
        }
        fn compare(&mut self, repo: &str, base: &str, head: &str) -> Result<Value, String> {
            self.get(repo, &format!("compare/{base}...{head}"))
        }
        fn contains(&mut self, repo: &str, base: &str, head: &str) -> Result<(), String> {
            promotion(json!({"kind":"contains","comparison":self.compare(repo,base,head)?}))?;
            Ok(())
        }
        fn jobs(&mut self, repo: &str, run: u64, attempt: u64) -> Result<Vec<Value>, String> {
            self.rows(
                repo,
                &format!("actions/runs/{run}/attempts/{attempt}/jobs?per_page=100"),
                "jobs",
            )
        }
        fn attempts(&mut self, repo: &str, run: u64, attempt: u64) -> Result<Value, String> {
            let result = self.get(repo, &format!("actions/runs/{run}/attempts/{attempt}"))?;
            check(
                result["id"] == run && result["run_attempt"] == attempt,
                "different run or attempt",
            )?;
            Ok(result)
        }
        fn successful(
            &mut self,
            repo: &str,
            branch: &str,
            workflow: &str,
            revision: &str,
        ) -> Result<Value, String> {
            let data=self.get(repo,&format!("actions/workflows/{workflow}/runs?event=push&branch={}&head_sha={revision}&status=success&per_page=1",query_value(branch)))?;
            if let Some(first) = data["workflow_runs"]
                .as_array()
                .ok_or("invalid workflow list")?
                .first()
            {
                return Ok(first.clone());
            }
            let runs = self.rows(
                repo,
                &format!("actions/runs?head_sha={revision}&per_page=100"),
                "workflow_runs",
            )?;
            runs.into_iter()
                .find(|run| checked_run(run, repo, branch, workflow, revision, None).is_ok())
                .ok_or_else(|| format!("no successful {workflow} push for {repo}@{revision}"))
        }
        fn all_pages(&mut self, repo: &str, endpoint: &str) -> Result<Vec<Value>, String> {
            let mut result = Vec::new();
            let mut page = 1u64;
            loop {
                let data = self.get(repo, &format!("{endpoint}?per_page=100&page={page}"))?;
                let rows = data.as_array().ok_or("invalid response page")?;
                result.extend_from_slice(rows);
                if rows.len() < 100 {
                    return Ok(result);
                }
                page = page.checked_add(1).ok_or("release page limit")?;
            }
        }
        fn latest(&mut self, repo: &str) -> Result<Option<(String, String)>, String> {
            let rows = self.all_pages(repo, "releases")?;
            let mut reduced = Vec::new();
            for row in &rows {
                let mut item = json!({});
                for key in ["tag_name", "draft", "prerelease", "published_at"] {
                    item[key] = row.get(key).ok_or("invalid release listing")?.clone();
                }
                reduced.push(item);
            }
            let Some(tag) = template_run::latest_stable(json!(reduced).to_string().as_bytes())?
            else {
                return Ok(None);
            };
            let commit = self.reference(repo, &format!("tags/{tag}"))?;
            self.contains(repo, &commit, "main")?;
            Ok(Some((tag, commit)))
        }
        fn complete(
            &mut self,
            repo: &str,
            latest: &Option<(String, String)>,
            candidate: &str,
        ) -> Result<Option<Plan>, String> {
            if let Some((tag, commit)) = latest {
                if promotion(
                    json!({"kind":"candidate","comparison":self.compare(repo,commit,candidate)?}),
                )? == true
                {
                    return Ok(Some(Plan::complete(tag, commit)));
                }
            }
            Ok(None)
        }
        fn public_preview(
            &mut self,
            repo: &str,
            tag: &str,
            checksums: &Value,
        ) -> Result<Value, String> {
            let release = self.get(repo, &format!("releases/tags/{tag}"))?;
            let mut assets = if checksums.is_null() {
                json!({})
            } else {
                checksums.clone()
            };
            if !checksums.is_null() {
                assets["SHA256SUMS"] = Value::Null;
            }
            template_run::release(json!({"release":release,"tag":tag,"prerelease":true,"draft":false,"assets":assets}).to_string().as_bytes())?;
            Ok(release)
        }
        fn consumer_pin(
            &mut self,
            config: &Value,
            repository: &str,
            adopted: &str,
            rolling: bool,
        ) -> Result<Value, String> {
            let consumer = &config["consumer"];
            let downstream = field(consumer, "repository")?;
            let raw = self.contents(downstream, field(consumer, "pin")?, adopted)?;
            let request = if config["kind"] == "copier" {
                let answers: Value = serde_yaml_ng::from_str(&raw).map_err(|e| e.to_string())?;
                json!({"kind":"copier","repository":repository,"version":config["version"],"rolling":rolling,"answers":answers})
            } else {
                let binary = field(config, "binary")?;
                let parsed: Value = toml::from_str(&raw).map_err(|e| e.to_string())?;
                json!({"kind":"binary","repository":repository,"binary":binary,"version":config["version"],"tool":parsed["tools"][format!("http:{binary}")]})
            };
            template_run::consumer_pin(request.to_string().as_bytes())
        }
    }

    fn query_value(value: &str) -> String {
        let mut output = String::new();
        for b in value.bytes() {
            if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') {
                output.push(b as char);
            } else if b == b' ' {
                output.push('+');
            } else {
                use std::fmt::Write;
                write!(output, "%{b:02X}").unwrap();
            }
        }
        output
    }

    struct Landing {
        receipt: Value,
        evidence: Value,
    }

    impl<C: Commands> Github<'_, C> {
        fn verified_merge(
            &mut self,
            repo: &str,
            n: u64,
            revision: &str,
            pr: &Value,
        ) -> Result<Option<Value>, String> {
            check(
                pr["number"] == n
                    && pr["merged"] == true
                    && pr["merged_at"].as_str().is_some_and(|d| !d.is_empty())
                    && pr["merge_commit_sha"] == revision
                    && pr["base"]["repo"]["full_name"] == repo
                    && pr["base"]["ref"] == "dev"
                    && pr["user"]["login"] == "dependabot[bot]",
                "pull request does not identify this merge",
            )?;
            if !super::actions_merged(
                pr["merged_by"]["login"] == "github-actions[bot]",
                pr["auto_merge"]["enabled_by"]["login"] == "github-actions[bot]",
            ) {
                return Ok(None);
            }
            let commit = self.get(repo, &format!("git/commits/{revision}"))?;
            let parents = commit["parents"]
                .as_array()
                .ok_or("missing merge parents")?;
            let ids: Vec<&str> = parents
                .iter()
                .map(|p| field(p, "sha"))
                .collect::<Result<_, _>>()?;
            check(
                super::merge_parent_matches(
                    commit["sha"] == revision,
                    ids.len() == 2,
                    ids.iter().all(|id| sha(id)),
                    pr["head"]["repo"]["full_name"] == repo,
                    ids.get(1)
                        .copied()
                        .is_some_and(|id| pr["head"]["sha"] == id),
                ),
                "Git merge parents do not bind the dependency pull request head",
            )?;
            Ok(Some(
                json!({"pr":n,"base":ids[0],"head":ids[1],"sha":revision}),
            ))
        }
        fn codeql_select(&mut self, repo: &str, run: &Value) -> Result<Option<Value>, String> {
            let revision = field(run, "head_sha")?;
            check(
                same_repo(run, repo)
                    && run["path"] == "dynamic/github-code-scanning/codeql"
                    && run["event"] == "dynamic"
                    && run["head_branch"] == "dev"
                    && run["status"] == "completed"
                    && run["conclusion"] == "success"
                    && sha(revision),
                "expected a successful CodeQL run on this repository's dev branch",
            )?;
            let rows = self.all_pages(repo, &format!("commits/{revision}/pulls"))?;
            let mut matching = rows.iter().filter(|p| {
                p["merge_commit_sha"] == revision
                    && p["merged_at"].as_str().is_some_and(|d| !d.is_empty())
                    && p["base"]["ref"] == "dev"
                    && p["base"]["repo"]["full_name"] == repo
                    && p["user"]["login"] == "dependabot[bot]"
            });
            let Some(first) = matching.next() else {
                return Ok(None);
            };
            check(
                matching.next().is_none(),
                "ambiguous landed dependency pull request",
            )?;
            let n = integer(first, "number")?;
            let pr = self.get(repo, &format!("pulls/{n}"))?;
            self.verified_merge(repo, n, revision, &pr)
        }
        fn pull_check(
            &mut self,
            repo: &str,
            workflow: &str,
            run: &Value,
        ) -> Result<Option<(Value, Value)>, String> {
            let revision = field(run, "head_sha")?;
            let branch = field(run, "head_branch")?;
            check(
                same_repo(run, repo)
                    && run["event"] == "pull_request"
                    && run["path"] == format!(".github/workflows/{workflow}")
                    && run["status"] == "completed"
                    && run["conclusion"] == "success"
                    && run["actor"]["login"] == "dependabot[bot]"
                    && branch.starts_with("dependabot/")
                    && sha(revision),
                "expected the successful dependency PR check for this repository",
            )?;
            let rows = self.all_pages(repo, &format!("commits/{revision}/pulls"))?;
            let matches = |pr: &Value| {
                pr["user"]["login"] == "dependabot[bot]"
                    && pr["base"]["ref"] == "dev"
                    && pr["base"]["repo"]["full_name"] == repo
                    && pr["head"]["repo"]["full_name"] == repo
                    && pr["head"]["ref"] == branch
                    && pr["head"]["sha"] == revision
            };
            let numbers = rows
                .iter()
                .filter(|p| matches(p))
                .map(|p| integer(p, "number"))
                .collect::<Result<Vec<_>, _>>()?;
            let [n] = numbers.as_slice() else {
                return Err("expected one Dependabot PR at the checked head".into());
            };
            let pr = self.get(repo, &format!("pulls/{n}"))?;
            check(
                pr["number"] == *n && matches(&pr),
                "dependency PR identity changed after its check",
            )?;
            if pr["merged"] != true {
                if pr["state"] == "closed" {
                    return Ok(None);
                }
                return Err("the checked PR has not merged".into());
            }
            let revision = field(&pr, "merge_commit_sha")?;
            let selected = self.verified_merge(repo, *n, revision, &pr)?;
            Ok(selected.map(|v| (v, pr)))
        }
        fn landing(&mut self, repo: &str, run: &Value) -> Result<Option<Landing>, String> {
            let fixed = field(run, "head_sha")?;
            check(sha(fixed), "invalid landing workflow revision")?;
            self.contains(repo, fixed, "dev")?;
            let id = integer(run, "id")?;
            let attempt = integer(run, "run_attempt")?;
            let mut source = json!({"id":id,"attempt":attempt,"event":run["event"]});
            let title = field(run, "display_title")?;
            let (selected, extras) = if run["path"] == ".github/workflows/dependency-landing.yml" {
                let config = self.config(repo, fixed)?;
                check(
                    config["check"]["pr_check_landings"] == true && run["event"] == "workflow_run",
                    "PR check landing is not enabled for this workflow",
                )?;
                let (up_id, up_attempt) = locator(title, "PR check ")?;
                let check_run = self.attempts(repo, up_id, up_attempt)?;
                let Some((selected, pr)) =
                    self.pull_check(repo, field(&config["check"], "file")?, &check_run)?
                else {
                    return Ok(None);
                };
                source["pr_check_run"] = json!(up_id);
                source["pr_check_attempt"] = json!(up_attempt);
                (selected, Some((check_run, pr)))
            } else {
                let (up_id, up_attempt) = locator(title, "CodeQL ")?;
                check(
                    run["event"] == "workflow_run" || run["event"] == "workflow_dispatch",
                    "invalid landing event or CodeQL locator",
                )?;
                let codeql = self.attempts(repo, up_id, up_attempt)?;
                let Some(selected) = self.codeql_select(repo, &codeql)? else {
                    check(
                        run["event"] == "workflow_run",
                        "recovery requires an eligible dependency merge",
                    )?;
                    return Ok(None);
                };
                source["codeql_run"] = json!(up_id);
                source["codeql_attempt"] = json!(up_attempt);
                (selected, None)
            };
            let mut evidence = source.clone();
            evidence["jobs"] = json!(self.jobs(repo, id, attempt)?);
            if let Some((check_run, pr)) = extras {
                evidence["pr_check"] = check_run;
                evidence["pull_request"] = pr;
                evidence["commit"] =
                    self.get(repo, &format!("commits/{}", field(&selected, "sha")?))?;
            }
            let mut receipt = source;
            receipt
                .as_object_mut()
                .ok_or("invalid source")?
                .extend(selected.as_object().ok_or("invalid landing")?.clone());
            Ok(Some(Landing { receipt, evidence }))
        }

        fn preview_origin(
            &mut self,
            repo: &str,
            workflow: &str,
            selected: &str,
            release: &Value,
        ) -> Result<(Value, Option<Value>), String> {
            let body = release["body"].as_str().unwrap_or_default();
            if !body.contains("Dependency landing") {
                return Ok((self.successful(repo, "dev", workflow, selected)?, None));
            }
            let prefix = format!("Preview of {selected}\n\nDependency landing\n");
            let stored = codec::json(
                body.strip_prefix(&prefix)
                    .ok_or("invalid landing preview notes")?
                    .as_bytes(),
            )?;
            let id = integer(&stored, "id")?;
            let attempt = integer(&stored, "attempt")?;
            check(id > 0 && attempt > 0, "invalid preview attempt")?;
            let run = self.attempts(repo, id, attempt)?;
            let landing = self
                .landing(repo, &run)?
                .ok_or("preview notes disagree with dependency landing")?;
            check(
                landing.receipt["sha"] == selected
                    && format!("{prefix}{}", sorted_json(&landing.receipt)?) == body,
                "preview notes disagree with dependency landing",
            )?;
            Ok((run, Some(landing.evidence)))
        }
    }

    // The shell job consumes these entries in the order also emitted on stdout.
    #[derive(Debug, PartialEq, Eq)]
    pub struct Plan(Vec<(&'static str, String)>);
    impl Plan {
        fn complete(tag: &str, sha: &str) -> Self {
            Self(vec![
                ("mode", "complete".into()),
                ("sha", sha.into()),
                ("tag", tag.into()),
            ])
        }
        fn ignored() -> Self {
            Self(vec![("mode", "complete".into())])
        }
        pub fn write(&self, mut stdout: impl Write, output: &Path) -> Result<(), String> {
            let pairs = self
                .0
                .iter()
                .map(|(k, v)| {
                    Ok(format!(
                        "{}: {}",
                        sorted_json(&json!(k))?,
                        sorted_json(&json!(v))?
                    ))
                })
                .collect::<Result<Vec<_>, String>>()?;
            writeln!(stdout, "{{{}}}", pairs.join(", ")).map_err(|e| e.to_string())?;
            let mut output = BufWriter::new(
                OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(output)
                    .map_err(|e| e.to_string())?,
            );
            for (key, value) in &self.0 {
                writeln!(output, "{key}={value}").map_err(|e| e.to_string())?;
            }
            output.flush().map_err(|e| e.to_string())
        }
    }
    fn sorted_json(value: &Value) -> Result<String, String> {
        let raw = serde_json::to_string(value).map_err(|e| e.to_string())?;
        let mut output = String::new();
        let mut quoted = false;
        let mut escaped = false;
        for ch in raw.chars() {
            if !ch.is_ascii() || ch == '\u{7f}' {
                use std::fmt::Write;
                for word in ch.encode_utf16(&mut [0u16; 2]) {
                    write!(output, "\\u{word:04x}").unwrap();
                }
            } else {
                output.push(ch);
                if !quoted && matches!(ch, ',' | ':') {
                    output.push(' ');
                }
                if ch == '"' && !escaped {
                    quoted = !quoted;
                }
                escaped = quoted && ch == '\\' && !escaped;
            }
        }
        Ok(output)
    }
    impl<C: Commands> Github<'_, C> {
        pub fn plan(
            &mut self,
            repo: &str,
            event: &Value,
            event_name: &str,
            workflow_sha: &str,
        ) -> Result<Plan, String> {
            let run = &event["workflow_run"];
            let route = promotion(
                json!({"kind":"event","repository":repo,"event_name":event_name,
                "event":{"repository":event["repository"],"ref":event["ref"],"workflow_run":{"head_branch":run["head_branch"]}}}),
            )?;
            let landing = if route == "dev"
                && matches!(
                    run["event"].as_str(),
                    Some("workflow_dispatch" | "workflow_run")
                ) {
                let pub_config = self.config(repo, workflow_sha)?;
                let check_config = &pub_config["check"];
                let selected = run["path"]
                    == format!(".github/workflows/{}", field(check_config, "file")?)
                    || check_config["pr_check_landings"] == true
                        && run["path"] == ".github/workflows/dependency-landing.yml";
                check(
                    super::landing_workflow(
                        pub_config["kind"] == "copier",
                        check_config["dependency_landings"] == true,
                        selected,
                        same_repo(run, repo),
                        run["status"] == "completed",
                        run["conclusion"] == "success",
                    ),
                    "unexpected landing workflow",
                )?;
                let Some(receipt) = self.landing(repo, run)? else {
                    return Ok(Plan::ignored());
                };
                Some(receipt)
            } else {
                None
            };
            let fixed = match &landing {
                Some(binding) => field(&binding.receipt, "sha")?,
                None if route == "dispatch" => workflow_sha,
                None => field(run, "head_sha")?,
            };
            let source_config = self.config(repo, fixed)?;
            let mut config = source_config.clone();
            check(
                matches!(config["kind"].as_str(), Some("binary" | "copier")),
                "unsupported release product",
            )?;
            let floor = field(&config, "version")?.to_owned();
            check(
                delivery::version_numbers(&floor.split('.').collect::<Vec<_>>()),
                "invalid release version",
            )?;
            let rolling = promotion(json!({"kind":"version-policy","config":config}))? == true;
            let latest = if rolling { self.latest(repo)? } else { None };
            if rolling {
                config["version"] = json!(template_run::next_version_from(
                    floor,
                    latest.as_ref().map(|(tag, _)| &tag[1..])
                )?);
            }
            let version = field(&config, "version")?;
            let workflow = field(&config["check"], "file")?;
            let checked_main = if matches!(route.as_str(), Some("dev" | "main")) {
                let evidence = landing.as_ref().map(|v| &v.evidence);
                if evidence.is_some() {
                    check(
                        route == "dev" && config["kind"] == "copier",
                        "unconfigured landing release",
                    )?;
                }
                checked_run(
                    run,
                    repo,
                    field(run, "head_branch")?,
                    workflow,
                    fixed,
                    evidence,
                )?;
                if let Some(done) = self.complete(repo, &latest, fixed)? {
                    return Ok(done);
                }
                if route == "dev" {
                    if evidence.is_some() {
                        check(
                            config["check"]["dependency_landings"] == true,
                            "source did not configure landing releases",
                        )?;
                    }
                    check(sha(fixed), "invalid source commit")?;
                    self.contains(repo, fixed, "dev")?;
                    let tag = format!("v{version}");
                    let refs = self.get(repo, &format!("git/matching-refs/tags/{tag}"))?;
                    if promotion(json!({"kind":"tag","tag":tag,"refs":refs}))? == true {
                        let release = self.get(repo, &format!("releases/tags/{tag}"))?;
                        if promotion(json!({"kind":"explicit","release":release,"tag":tag}))?
                            == true
                        {
                            let revision = self.reference(repo, &format!("tags/{tag}"))?;
                            self.contains(repo, &revision, "main")?;
                            return Ok(Plan::complete(&tag, &revision));
                        }
                    }
                    let check_run = evidence
                        .and_then(|item| item.get("pr_check"))
                        .unwrap_or(run);
                    let number = integer(check_run, "run_number")?;
                    let mut result = Plan(vec![
                        ("mode", "preview".into()),
                        ("sha", fixed.into()),
                        ("tag", format!("{tag}-alpha.{number}")),
                    ]);
                    if let Some(binding) = landing {
                        result.0.push(("landing", sorted_json(&binding.receipt)?));
                    }
                    return Ok(result);
                }
                Some(fixed)
            } else {
                None
            };
            let consumer = &config["consumer"];
            let downstream = field(consumer, "repository")?;
            let branch = field(consumer, "branch")?;
            let consumer_workflow = field(consumer, "workflow")?;
            let adopted = self.reference(downstream, &format!("heads/{branch}"))?;
            let accepted = self.successful(downstream, branch, consumer_workflow, &adopted)?;
            checked_run(
                &accepted,
                downstream,
                branch,
                consumer_workflow,
                &adopted,
                None,
            )?;
            let jobs = self.jobs(
                downstream,
                integer(&accepted, "id")?,
                integer(&accepted, "run_attempt")?,
            )?;
            template_run::acceptance(json!({"jobs":jobs,"sha":accepted["head_sha"],"required_jobs":consumer["jobs"],"step":consumer["step"]}).to_string().as_bytes())?;
            let selection = self.consumer_pin(&config, repo, &adopted, rolling)?;
            let tag = selection[0].as_str().ok_or("invalid consumer tag")?;
            let checksums = &selection[1];
            let selected = self.reference(repo, &format!("tags/{tag}"))?;
            if let Some(done) = self.complete(repo, &latest, &selected)? {
                return Ok(done);
            }
            if route == "dispatch" {
                check(
                    self.config(repo, &selected)? == source_config,
                    "adopted preview has a different release config",
                )?;
            }
            let landing_enabled =
                config["kind"] == "copier" && config["check"]["dependency_landings"] == true;
            let release = if landing_enabled {
                self.public_preview(repo, tag, checksums)?
            } else {
                Value::Null
            };
            let (origin, evidence) = self.preview_origin(repo, workflow, &selected, &release)?;
            let development = self.compare(repo, &selected, "dev")?;
            let main = self.compare(repo, "main", &selected)?;
            let mut request = json!({"kind":"adopted","checked_main":checked_main,"selected":selected,"tag":tag,"version":version,
                "repository":repo,"workflow":workflow,"origin":origin,"development":development,"main":main});
            if let Some(binding) = evidence {
                request["landing"] = binding;
            }
            promotion(request)?;
            if !landing_enabled {
                self.public_preview(repo, tag, checksums)?;
            }
            Ok(Plan(vec![
                ("mode", "stable".into()),
                ("sha", selected),
                ("tag", format!("v{version}")),
                ("preview", tag.into()),
                ("consumer", downstream.into()),
                ("adopted", adopted),
                ("proof", field(&accepted, "html_url")?.into()),
            ]))
        }
    }
    pub fn run() -> Result<(), String> {
        let env = |key| std::env::var(key).map_err(|_| format!("missing {key}"));
        let repository = env("GITHUB_REPOSITORY")?;
        let event = codec::json(&fs::read(env("GITHUB_EVENT_PATH")?).map_err(|e| e.to_string())?)?;
        let mut commands = crate::publication::content::roadmap_commands()?;
        let result = Github {
            commands: &mut commands,
        }
        .plan(
            &repository,
            &event,
            &env("GITHUB_EVENT_NAME")?,
            &env("GITHUB_SHA")?,
        )?;
        result.write(std::io::stdout().lock(), Path::new(&env("GITHUB_OUTPUT")?))
    }
}

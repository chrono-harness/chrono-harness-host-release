//! Classify the exact Dependabot update observed by the read-only workflow.
use super::{delivery, version_order};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub fn invoked(args: &[String]) -> (yes: bool)
    ensures yes == (args.len() == 1 && args@[0]@ == "classify-compatible-update"@),
{
    args.len() == 1 && super::same_text(args[0].as_str(), "classify-compatible-update")
}

/// Preserve the workflow's failure status and the original diagnostic.
pub fn command_result(result: Result<(), String>) -> (out: (i32, Option<String>))
    ensures match result {
        Ok(()) => out.0 == 0 && out.1.is_none(),
        Err(reason) => out.0 == 1 && out.1.is_some() && out.1.unwrap()@ == reason@,
    },
{
    match result {
        Ok(()) => (0, None),
        Err(reason) => (1, Some(reason)),
    }
}

pub fn metadata(eco: &str, group: &str, unchanged: bool, kind: &str) -> (valid: bool)
    ensures valid == ((eco@ == "cargo"@ || eco@ == "npm_and_yarn"@)
        && group@ == ""@ && unchanged
        && (kind@ == "direct:production"@ || kind@ == "direct:development"@)),
{
    (eco == "cargo" || eco == "npm_and_yarn") && group == "" && unchanged
        && (kind == "direct:production" || kind == "direct:development")
}

pub fn version(old: &[&str], new: &[&str], kind: &str) -> (yes: bool)
    ensures yes == (
        old.len() == 3 && new.len() == 3
        && (forall|i:int| 0 <= i < 3 ==> delivery::decimal(old@[i].spec_bytes(), true))
        && (forall|i:int| 0 <= i < 3 ==> delivery::decimal(new@[i].spec_bytes(), true))
        && delivery::decimal(old@[0].spec_bytes(), false)
        && old@[0].spec_bytes() == new@[0].spec_bytes()
        && ((version_order::earlier(old@[1].spec_bytes(), new@[1].spec_bytes())
                && kind@ == "version-update:semver-minor"@)
            || (old@[1].spec_bytes() == new@[1].spec_bytes()
                && version_order::earlier(old@[2].spec_bytes(), new@[2].spec_bytes())
                && kind@ == "version-update:semver-patch"@))),
{
    if !delivery::version_numbers(old) || !delivery::version_numbers(new)
        || !delivery::decimal_text(old[0].as_bytes(), false)
        || version_order::compare(old[0].as_bytes(), new[0].as_bytes()) != 0 {
        return false;
    }
    let minor = version_order::compare(old[1].as_bytes(), new[1].as_bytes());
    if minor == 0 {
        version_order::compare(old[2].as_bytes(), new[2].as_bytes()) == -1
            && kind == "version-update:semver-patch"
    } else {
        minor == -1 && kind == "version-update:semver-minor"
    }
}

pub fn origin(single: bool, head: &str, observed: &str, branch: bool, login: &str, signed: bool) -> (ok: bool)
    ensures ok == (single && head@ == observed@ && branch && login@ == "dependabot[bot]"@ && signed),
{
    single && head == observed && branch && login == "dependabot[bot]" && signed
}

pub fn message(count: usize, name: &str, dependency: &str, from: &str, old: &str, to: &str,
               new: &str, entries: usize, grouped: bool) -> (ok: bool)
    ensures ok == (count == 1 && name@ == dependency@ && from@ == old@ && to@ == new@
        && entries == 1 && !grouped),
{
    count == 1 && name == dependency && from == old && to == new && entries == 1 && !grouped
}

pub fn directory(base: &str, target: &str, path: &str, actual: &str, qualified: &str,
                 matching_ref: bool, nonempty: bool, complete: bool) -> (ok: bool)
    ensures ok == (nonempty && complete && base@ != ""@ && base@ == target@
        && (path@ == actual@ || path@ == qualified@) && matching_ref),
{
    nonempty && complete && base != "" && base == target
        && (path == actual || path == qualified) && matching_ref
}

pub fn file(eco: &str, status: &str, same_directory: bool, name: &str) -> (ok: bool)
    ensures ok == (status@ == "modified"@ && same_directory &&
        ((eco@ == "cargo"@ && (name@ == "Cargo.toml"@ || name@ == "Cargo.lock"@))
            || (eco@ == "npm_and_yarn"@ && (name@ == "package.json"@ || name@ == "package-lock.json"@)))),
{
    status == "modified" && same_directory &&
        ((eco == "cargo" && (name == "Cargo.toml" || name == "Cargo.lock"))
            || (eco == "npm_and_yarn" && (name == "package.json" || name == "package-lock.json")))
}

pub fn output(eligible: bool) -> (line: Option<&'static str>)
    ensures line.is_some() == eligible, eligible ==> line.unwrap()@ == "eligible=true"@,
{
    if eligible { Some("eligible=true") } else { None }
}
} // verus!

#[cfg(not(verus_keep_ghost))]
pub mod host {
    use crate::publication::{Commands, content::landing_commands};
    use serde_json::Value;
    use std::{env, fs, io::Write, path::PathBuf};

    pub const NOTICE: &str = "::notice::Leave this update open for agent review. Check the signed commit, versions and changed files.";

    // The signed release summary may use either a bare package or a Markdown link.
    // verus-boundary 5e2bff08dccba602e056996f843d2c4196cc00cac99f0daf9ab428b4fafe242a Decode the signed Dependabot message into dependency and version fields.
    fn bump(line: &str) -> Option<(&str, &str, &str)> {
        let text = line.strip_prefix("Bumps ")?.strip_suffix('.')?;
        let (prefix, to) = text.rsplit_once(" to ")?;
        let (subject, from) = prefix.rsplit_once(" from ")?;
        let word = |s: &str| !s.is_empty() && !s.chars().any(char::is_whitespace);
        if !word(from) || !word(to) {
            return None;
        }
        if let Some((name, link)) = subject.strip_prefix('[').and_then(|s| s.split_once("](")) {
            if !name.is_empty() && !name.contains(']') && link.strip_suffix(')').is_some_and(word) {
                return Some((name, from, to));
            }
        }
        word(subject).then_some((subject, from, to))
    }

    // verus-boundary b2f7ad4cf8c4b00cbda051b70b1532932868ca44232af6ee354c67f0aa819cb9 Split the dependency path into the API file fields.
    fn split_file(path: &str) -> (&str, &str) {
        path.rsplit_once('/').unwrap_or(("", path))
    }

    // verus-boundary 9fd5ea22fa8693e7d23e07d25648d9613f6227af918527c1db7cccabd052308a Extract the signed GitHub and Dependabot fields for metadata, version, origin and message.
    pub fn admit(pull: &Value, commit: &Value, updates: &Value) -> bool {
        let Some([update]) = updates.as_array().map(Vec::as_slice) else {
            return false;
        };
        let field = |key: &str| update[key].as_str().unwrap_or_default();
        let eco = field("packageEcosystem");
        let Some(group) = update["dependencyGroup"].as_str() else {
            return false;
        };
        let old = field("prevVersion");
        let new = field("newVersion");
        if !super::metadata(
            eco,
            group,
            update["maintainerChanges"] == false,
            field("dependencyType"),
        ) || !super::version(
            &old.split('.').collect::<Vec<_>>(),
            &new.split('.').collect::<Vec<_>>(),
            field("updateType"),
        ) {
            return false;
        }
        let head = &pull["head"];
        let signed = &commit["commit"];
        let branch = head["ref"].as_str().unwrap_or_default();
        let Some(sha) = head["sha"].as_str() else {
            return false;
        };
        if !super::origin(
            pull["commits"] == 1,
            sha,
            commit["sha"].as_str().unwrap_or_default(),
            branch.starts_with(&format!("dependabot/{eco}/")),
            commit["author"]["login"].as_str().unwrap_or_default(),
            signed["verification"]["verified"] == true,
        ) {
            return false;
        }
        let dependency = field("dependencyName");
        let path = field("directory");
        if dependency.is_empty() || !path.starts_with('/') {
            return false;
        }
        let message = signed["message"].as_str().unwrap_or_default();
        let mut bumps = message.split('\n').filter_map(bump);
        let Some((name, from, to)) = bumps.next() else {
            return false;
        };
        if !super::message(
            1 + bumps.take(1).count(),
            name,
            dependency,
            from,
            old,
            to,
            new,
            message.matches("\n- dependency-name: ").count(),
            message.contains("dependency-group:"),
        ) {
            return false;
        }
        let Some(files) = commit["files"].as_array() else {
            return false;
        };
        let Some(first) = files.first().and_then(|f| f["filename"].as_str()) else {
            return false;
        };
        let base = pull["base"]["ref"].as_str().unwrap_or_default();
        let (parent, _) = split_file(first);
        let actual = format!("/{parent}");
        let qualified = format!("{}/{base}", actual.trim_end_matches('/'));
        let prefix = format!("dependabot/{eco}{}/", path.trim_end_matches('/'));
        if !super::directory(
            base,
            field("targetBranch"),
            path,
            &actual,
            &qualified,
            branch.starts_with(&prefix),
            !files.is_empty(),
            pull["changed_files"] == files.len(),
        ) {
            return false;
        }
        files.iter().all(|f| {
            let filename = f["filename"].as_str().unwrap_or_default();
            let (dir, name) = split_file(filename);
            super::file(
                eco,
                f["status"].as_str().unwrap_or_default(),
                dir == parent && (!parent.is_empty() || filename == name),
                name,
            )
        })
    }

    // verus-boundary 3e5af54846a4017c6a1976b57407f42b4f736e1ddf016f9f668f31103e22d0d6 Decode GitHub update inputs and render the admission result.
    pub fn classify(
        repo: &str,
        pull: &Value,
        updates: &Value,
        commands: &mut impl Commands,
        output: impl FnOnce() -> Result<PathBuf, String>,
        stdout: &mut impl Write,
    ) -> Result<(), String> {
        let sha = pull["head"]["sha"]
            .as_str()
            .ok_or("missing pull_request.head.sha")?;
        let reply =
            commands.execute("gh", &["api".into(), format!("repos/{repo}/commits/{sha}")])?;
        if reply.exit != 0 {
            return Err(format!("gh api exited with status {}", reply.exit));
        }
        let commit: Value = serde_json::from_slice(&reply.stdout).map_err(|e| e.to_string())?;
        match super::output(admit(pull, &commit, updates)) {
            Some(line) => {
                let mut file = fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(output()?)
                    .map_err(|e| e.to_string())?;
                writeln!(file, "{line}")
            }
            None => writeln!(stdout, "{NOTICE}"),
        }
        .map_err(|e| e.to_string())
    }

    // verus-boundary 8c52050bbd9c4a379f5c7f50ad6afbb321788c128f0cfd907253c05a9e836dda Decode GitHub update inputs and render the admission result.
    pub fn run() -> Result<(), String> {
        let read = |key| env::var(key).map_err(|e| format!("{key}: {e}"));
        let event = fs::read(read("GITHUB_EVENT_PATH")?).map_err(|e| e.to_string())?;
        let event: Value = serde_json::from_slice(&event).map_err(|e| e.to_string())?;
        let pull = event.get("pull_request").ok_or("missing pull_request")?;
        let updates = serde_json::from_str(&read("UPDATES")?).map_err(|e| e.to_string())?;
        classify(
            &read("GITHUB_REPOSITORY")?,
            pull,
            &updates,
            &mut landing_commands()?,
            || read("GITHUB_OUTPUT").map(PathBuf::from),
            &mut std::io::stdout(),
        )
    }
}

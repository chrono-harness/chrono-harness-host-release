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

pub open spec fn compatible_version(old: &[&str], new: &[&str], kind: &str) -> bool {
    old.len() == 3 && new.len() == 3
    && (forall|i:int| 0 <= i < 3 ==> delivery::decimal(old@[i].spec_bytes(), true))
    && (forall|i:int| 0 <= i < 3 ==> delivery::decimal(new@[i].spec_bytes(), true))
    && delivery::decimal(old@[0].spec_bytes(), false)
    && old@[0].spec_bytes() == new@[0].spec_bytes()
    && ((version_order::earlier(old@[1].spec_bytes(), new@[1].spec_bytes())
            && kind@ == "version-update:semver-minor"@)
        || (old@[1].spec_bytes() == new@[1].spec_bytes()
            && version_order::earlier(old@[2].spec_bytes(), new@[2].spec_bytes())
            && kind@ == "version-update:semver-patch"@))
}

pub fn version(old: &[&str], new: &[&str], kind: &str) -> (yes: bool)
    ensures yes == compatible_version(old,new,kind),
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

/// File names and statuses are projected from one GitHub response. The
/// first path fixes the directory; every entry, including the first, counts.
pub(crate) struct Change<'a> {
    pub path: &'a str,
    pub parent: &'a str,
    pub name: &'a str,
    pub status: &'a str,
}

pub(crate) open spec fn allowed_file(eco: &str, parent: &str, row: &Change) -> bool {
    row.status@ == "modified"@ && row.parent@ == parent@
        && (parent@ != ""@ || row.path@ == row.name@)
        && ((eco@ == "cargo"@ && (row.name@ == "Cargo.toml"@ || row.name@ == "Cargo.lock"@))
            || (eco@ == "npm_and_yarn"@ && (row.name@ == "package.json"@ || row.name@ == "package-lock.json"@)))
}

#[verifier::prophetic]
pub(crate) open spec fn observed_file<'a,T,F>(eco: &str, parent: &str, item: &'a T, decode: F, ok: bool) -> bool
    where F: Fn(&'a T) -> Change<'a>
{
    exists|row:Change<'a>| #[trigger] decode.ensures((item,),row)
        && allowed_file(eco,parent,&row) == ok
}

#[verifier::prophetic]
pub(crate) open spec fn accepted_prefix<'a,T,F>(eco: &str, parent: &str, files: &'a [T], decode: F, n: int) -> bool
    where F: Fn(&'a T) -> Change<'a>
{
    0 <= n <= files.len() && forall|i:int| 0 <= i < n
        ==> observed_file(eco,parent,&files[i],decode,true)
}

/// The native adapter supplies decoded fields and split version components.
/// Keep declarations and observations separate, including their counts.
pub(crate) struct Update<'a> {
    pub eco: &'a str,
    pub group: &'a str,
    pub unchanged: bool,
    pub kind: &'a str,
    pub old: &'a str,
    pub new: &'a str,
    pub previous: &'a [&'a str],
    pub next: &'a [&'a str],
    pub level: &'a str,
    pub dependency: &'a str,
    pub path: &'a str,
    pub target: &'a str,
}

pub(crate) struct Commit<'a> {
    pub single: bool,
    pub head: &'a str,
    pub observed: &'a str,
    pub branch: bool,
    pub login: &'a str,
    pub signed: bool,
    pub bumps: usize,
    pub name: &'a str,
    pub from: &'a str,
    pub to: &'a str,
    pub entries: usize,
    pub grouped: bool,
    pub base: &'a str,
    pub actual: &'a str,
    pub qualified: &'a str,
    pub matching_ref: bool,
    pub parent: &'a str,
    pub expected: Option<u64>,
}

pub(crate) open spec fn matches_update(u: &Update, c: &Commit, count: usize) -> bool {
    (u.eco@ == "cargo"@ || u.eco@ == "npm_and_yarn"@) && u.group@ == ""@ && u.unchanged
        && (u.kind@ == "direct:production"@ || u.kind@ == "direct:development"@)
        && compatible_version(u.previous,u.next,u.level)
        && c.single && c.head@ == c.observed@ && c.branch && c.login@ == "dependabot[bot]"@ && c.signed
        && u.dependency@.len() > 0 && u.path.spec_bytes().len() > 0 && u.path.spec_bytes()[0] == 47
        && c.bumps == 1 && c.name@ == u.dependency@ && c.from@ == u.old@ && c.to@ == u.new@
        && c.entries == 1 && !c.grouped && c.base@ != ""@ && c.base@ == u.target@
        && (u.path@ == c.actual@ || u.path@ == c.qualified@) && c.matching_ref
        && count > 0 && c.expected.is_some() && c.expected.unwrap() as int == count as int
}

/// Decode files on demand, stopping at the first disallowed change.
pub(crate) fn eligible<'a,T,F>(u: &Update, c: &Commit, files: &'a [T], decode: F) -> (ok: bool)
    where F: Fn(&'a T) -> Change<'a>
    requires forall|i:int| 0 <= i < files.len() ==> #[trigger] decode.requires((&files[i],)),
    ensures
        ok ==> matches_update(u,c,files.len()) && accepted_prefix(u.eco,c.parent,files,decode,files.len() as int),
        !ok && matches_update(u,c,files.len()) ==> exists|i:int| 0 <= i < files.len()
            && #[trigger] accepted_prefix(u.eco,c.parent,files,decode,i)
            && observed_file(u.eco,c.parent,&files[i],decode,false),
{
    let path = u.path.as_bytes();
    if !(metadata(u.eco,u.group,u.unchanged,u.kind)
        && version(u.previous,u.next,u.level)
        && origin(c.single,c.head,c.observed,c.branch,c.login,c.signed)
        && !u.dependency.is_empty() && path.len() > 0 && path[0] == 47
        && message(c.bumps,c.name,u.dependency,c.from,u.old,c.to,u.new,c.entries,c.grouped)
        && directory(c.base,u.target,u.path,c.actual,c.qualified,c.matching_ref,
            files.len() > 0,c.expected == Some(files.len() as u64))) {
        return false;
    }
    let mut i = 0;
    while i < files.len()
        invariant i <= files.len(), matches_update(u,c,files.len()),
            accepted_prefix(u.eco,c.parent,files,decode,i as int),
            forall|j:int| 0 <= j < files.len() ==> #[trigger] decode.requires((&files[j],)),
        decreases files.len() - i,
    {
        let row = decode(&files[i]);
        let same = row.parent == c.parent && (c.parent != "" || row.path == row.name);
        let valid = file(u.eco,row.status,same,row.name);
        assert(decode.ensures((&files[i as int],),row));
        assert(allowed_file(u.eco,c.parent,&row) == valid);
        assert(observed_file(u.eco,c.parent,&files[i as int],decode,valid));
        if !valid { return false; }
        i += 1;
    }
    true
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

    // verus-boundary cec3da2c601cd833781cf9ff894c429b52f975990f2f851bcb375678ae92929d Decode the GitHub response, signed message and Dependabot fields for eligible.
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
        let head = &pull["head"];
        let signed = &commit["commit"];
        let branch = head["ref"].as_str().unwrap_or_default();
        let Some(sha) = head["sha"].as_str() else {
            return false;
        };
        let path = field("directory");
        let message = signed["message"].as_str().unwrap_or_default();
        let mut bumps = message.split('\n').filter_map(bump);
        let Some((name, from, to)) = bumps.next() else {
            return false;
        };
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
        super::eligible(
            &super::Update {
                eco,
                group,
                unchanged: update["maintainerChanges"] == false,
                kind: field("dependencyType"),
                old,
                new,
                previous: &old.split('.').collect::<Vec<_>>(),
                next: &new.split('.').collect::<Vec<_>>(),
                level: field("updateType"),
                dependency: field("dependencyName"),
                path,
                target: field("targetBranch"),
            },
            &super::Commit {
                single: pull["commits"] == 1,
                head: sha,
                observed: commit["sha"].as_str().unwrap_or_default(),
                branch: branch.starts_with(&format!("dependabot/{eco}/")),
                login: commit["author"]["login"].as_str().unwrap_or_default(),
                signed: signed["verification"]["verified"] == true,
                bumps: 1 + bumps.take(1).count(),
                name,
                from,
                to,
                entries: message.matches("\n- dependency-name: ").count(),
                grouped: message.contains("dependency-group:"),
                base,
                actual: &actual,
                qualified: &qualified,
                matching_ref: branch.starts_with(&prefix),
                parent,
                expected: pull["changed_files"].as_u64(),
            },
            files,
            |f| {
                let path = f["filename"].as_str().unwrap_or_default();
                let (parent, name) = split_file(path);
                super::Change {
                    path,
                    parent,
                    name,
                    status: f["status"].as_str().unwrap_or_default(),
                }
            },
        )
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

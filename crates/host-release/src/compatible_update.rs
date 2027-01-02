//! Classify the exact Dependabot update observed by the read-only workflow.
use super::{delivery, version_order};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub(crate) trait BumpSyntax {
    spec fn edge_spec<'a>(&self, text: &'a str, mark: &str, suffix: bool) -> Option<&'a str>;
    spec fn split_spec<'a>(&self, text: &'a str, mark: &str, right: bool)
        -> Option<(&'a str, &'a str)>;
    spec fn whitespace_spec(&self, text: &str) -> bool;

    fn edge<'a>(&self, text: &'a str, mark: &str, suffix: bool) -> (out: Option<&'a str>)
        ensures out == self.edge_spec(text, mark, suffix);
    fn split<'a>(&self, text: &'a str, mark: &str, right: bool)
        -> (out: Option<(&'a str, &'a str)>)
        ensures out == self.split_spec(text, mark, right);
    fn whitespace(&self, text: &str) -> (out: bool)
        ensures out == self.whitespace_spec(text);
}

pub(crate) open spec fn word_spec<S: BumpSyntax>(syntax: &S, text: &str) -> bool {
    text@.len() > 0 && !syntax.whitespace_spec(text)
}

fn word<S: BumpSyntax>(syntax: &S, text: &str) -> (out: bool)
    ensures out == word_spec(syntax, text),
{
    !text.is_empty() && !syntax.whitespace(text)
}

pub(crate) open spec fn link_name<'a, S: BumpSyntax>(syntax: &S, subject: &'a str) -> Option<&'a str> {
    match syntax.edge_spec(subject, "[", false) {
        Some(text) => match syntax.split_spec(text, "](", false) {
            Some((name, link)) => if name@.len() != 0 && syntax.split_spec(name, "]", false).is_none()
                && (syntax.edge_spec(link, ")", true) matches Some(url) && word_spec(syntax, url))
            { Some(name) } else { None },
            None => None,
        },
        None => None,
    }
}

fn markdown_name<'a, S: BumpSyntax>(syntax: &S, subject: &'a str) -> (out: Option<&'a str>)
    ensures out == link_name(syntax, subject),
{
    let text = syntax.edge(subject, "[", false)?;
    let (name, link) = syntax.split(text, "](", false)?;
    if name.is_empty() || syntax.split(name, "]", false).is_some() { return None; }
    let url = syntax.edge(link, ")", true)?;
    if word(syntax, url) { Some(name) } else { None }
}

pub(crate) open spec fn bump_spec<'a, S: BumpSyntax>(syntax: &S, line: &'a str)
    -> Option<(&'a str, &'a str, &'a str)>
{
    let start = syntax.edge_spec(line, "Bumps ", false);
    let text = if start.is_some() { syntax.edge_spec(start.unwrap(), ".", true) } else { None };
    let to = if text.is_some() { syntax.split_spec(text.unwrap(), " to ", true) } else { None };
    let from = if to.is_some() { syntax.split_spec(to.unwrap().0, " from ", true) } else { None };
    match (from, to) {
        (Some((subject, from)), Some((_, to))) if word_spec(syntax, from) && word_spec(syntax, to) => {
            match link_name(syntax, subject) {
                Some(name) => Some((name, from, to)),
                None => if word_spec(syntax, subject) { Some((subject, from, to)) } else { None },
            }
        },
        _ => None,
    }
}

pub(crate) fn parse_bump<'a, S: BumpSyntax>(syntax: &S, line: &'a str)
    -> (out: Option<(&'a str, &'a str, &'a str)>)
    ensures out == bump_spec(syntax, line),
{
    let start = syntax.edge(line, "Bumps ", false)?;
    let text = syntax.edge(start, ".", true)?;
    let (prefix, to) = syntax.split(text, " to ", true)?;
    let (subject, from) = syntax.split(prefix, " from ", true)?;
    if !word(syntax, from) || !word(syntax, to) { return None; }
    if let Some(name) = markdown_name(syntax, subject) {
        return Some((name, from, to));
    }
    if word(syntax, subject) { Some((subject, from, to)) } else { None }
}

/// The event and pull request must exist before updates or repository are read.
pub(crate) fn update_inputs<T, U, R, P, D>(read: R, pull_request: P, decode: D)
    -> (out: Result<(String, T, U), String>)
    where R: Fn(&'static str) -> Result<String, String>,
        P: FnOnce(String) -> Result<T, String>, D: FnOnce(String) -> Result<U, String>,
    requires
        read.requires(("GITHUB_EVENT_PATH",)),
        forall|p: String| #[trigger] read.ensures(("GITHUB_EVENT_PATH",), Ok(p))
            ==> pull_request.requires((p,)),
        forall|p: String,t: T| read.ensures(("GITHUB_EVENT_PATH",), Ok(p))
            && #[trigger] pull_request.ensures((p,), Ok(t)) ==> read.requires(("UPDATES",)),
        forall|p: String,t: T,u: String|
            #![trigger pull_request.ensures((p,), Ok(t)), read.ensures(("UPDATES",), Ok(u))]
            read.ensures(("GITHUB_EVENT_PATH",), Ok(p)) && pull_request.ensures((p,), Ok(t))
                && read.ensures(("UPDATES",), Ok(u)) ==> decode.requires((u,)),
        forall|u: String,v: U| read.ensures(("UPDATES",), Ok(u))
            && #[trigger] decode.ensures((u,), Ok(v)) ==> read.requires(("GITHUB_REPOSITORY",)),
    ensures
        out matches Ok((repo, pull, updates)) ==> read.ensures(("GITHUB_REPOSITORY",), Ok(repo))
            && (exists|p: String| #[trigger] read.ensures(("GITHUB_EVENT_PATH",), Ok(p))
                && pull_request.ensures((p,), Ok(pull)))
            && (exists|u: String| #[trigger] read.ensures(("UPDATES",), Ok(u))
                && decode.ensures((u,), Ok(updates))),
        out matches Err(error) ==> (
            read.ensures(("GITHUB_EVENT_PATH",), Err(error))
            || exists|p: String| #[trigger] read.ensures(("GITHUB_EVENT_PATH",), Ok(p))
                && (pull_request.ensures((p,), Err(error))
                    || exists|t: T| #[trigger] pull_request.ensures((p,), Ok(t))
                        && (read.ensures(("UPDATES",), Err(error))
                            || exists|u: String| #[trigger] read.ensures(("UPDATES",), Ok(u))
                                && (decode.ensures((u,), Err(error))
                                    || exists|v: U| #[trigger] decode.ensures((u,), Ok(v))
                                        && read.ensures(("GITHUB_REPOSITORY",), Err(error)))))
        ),
{
    let event_result = read("GITHUB_EVENT_PATH");
    assert(read.ensures(("GITHUB_EVENT_PATH",), event_result));
    let event = event_result?;
    let pull_result = pull_request(event);
    assert(pull_request.ensures((event,), pull_result));
    let pull = pull_result?;
    let raw = read("UPDATES");
    assert(read.ensures(("UPDATES",), raw));
    let raw_updates = raw?;
    let updates = decode(raw_updates)?;
    let repo = read("GITHUB_REPOSITORY")?;
    Ok((repo, pull, updates))
}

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

    struct Syntax;

    impl super::BumpSyntax for Syntax {
        // verus-boundary 808032f2b1a1a5ad8b5d61b2f19d722987eb4968fbe4c0c6174464dcfab2de54 Observe a standard string prefix or suffix.
        fn edge<'a>(&self, text: &'a str, mark: &str, suffix: bool) -> Option<&'a str> {
            if suffix {
                text.strip_suffix(mark)
            } else {
                text.strip_prefix(mark)
            }
        }

        // verus-boundary 83345f5a7301af8e7dda2c9606b9e861b529a543f024844c1aa25a66d837cabc Observe the exact leftmost or rightmost delimiter.
        fn split<'a>(&self, text: &'a str, mark: &str, right: bool) -> Option<(&'a str, &'a str)> {
            if right {
                text.rsplit_once(mark)
            } else {
                text.split_once(mark)
            }
        }

        // verus-boundary 24dbfddf26e21d11e84aacb7ff913241b87a514a65ffe9c3f5fd211bc5f3a5ea Use the standard Unicode whitespace classification.
        fn whitespace(&self, text: &str) -> bool {
            text.chars().any(char::is_whitespace)
        }
    }

    // The signed release summary may use either a bare package or a Markdown link.
    // verus-boundary f6912ac4bd7657dfdbddeebfa6fa785c38b4b284119e64aef63708d1de66f87f Decode the signed Dependabot message into dependency and version fields.
    fn bump(line: &str) -> Option<(&str, &str, &str)> {
        super::parse_bump(&Syntax, line)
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

    // verus-boundary 2e4507a3367484a2061643b080024f2fed5155f061319aa8ad3a32a9df38fd2d Decode GitHub update inputs and render the admission result.
    pub fn run() -> Result<(), String> {
        let read = |key| env::var(key).map_err(|e| format!("{key}: {e}"));
        let (repo, pull, updates) = super::update_inputs(
            read,
            |path| {
                let bytes = fs::read(path).map_err(|e| e.to_string())?;
                let event: Value = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
                match event {
                    Value::Object(mut object) => object.remove("pull_request"),
                    _ => None,
                }
                .ok_or_else(|| "missing pull_request".to_owned())
            },
            |raw: String| serde_json::from_str(&raw).map_err(|e| e.to_string()),
        )?;
        classify(
            &repo,
            &pull,
            &updates,
            &mut landing_commands()?,
            || read("GITHUB_OUTPUT").map(PathBuf::from),
            &mut std::io::stdout(),
        )
    }
}

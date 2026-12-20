//! Stream lightweight source tags from a fixed protected branch, newest first.
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeSet,
    fs,
    io::{Read, Write},
    path::Path,
    process::Command,
};

#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::delivery as policy;

#[cfg(verus_keep_ghost)]
use super::{delivery as policy, same_text};
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::same_text;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

verus! {
pub fn deeper_history(depth: u64, shallow: bool) -> (next: Result<Option<u64>, ()>)
    ensures
        (next == Ok(None)) == !shallow,
        next.is_err() == (shallow && depth * 2 > u64::MAX),
        shallow && depth * 2 <= u64::MAX ==> next == Ok(Some((depth * 2) as u64)),
{
    if !shallow { Ok(None) }
    else if depth > u64::MAX / 2 { Err(()) }
    else { Ok(Some(depth * 2)) }
}

pub enum SourceTag { Other, Mismatch, Match }

/// Classify the literal source claim from one advertised tag before walking the branch.
pub fn source_tag(source: &str, target: &str, peeled: bool) -> (result: SourceTag)
    ensures
        (result is Other) == (source.spec_bytes().len() != 40 || !policy::lower_hex(source.spec_bytes())),
        (result is Match) == (source.spec_bytes().len() == 40 && policy::lower_hex(source.spec_bytes()) && !peeled && source@ == target@),
        (result is Mismatch) == (source.spec_bytes().len() == 40 && policy::lower_hex(source.spec_bytes()) && (peeled || source@ != target@)),
{
    if source.as_bytes().len() != 40 || policy::hex_content(source.as_bytes()).is_none() {
        SourceTag::Other
    } else if peeled || !same_text(source,target) {
        SourceTag::Mismatch
    } else {
        SourceTag::Match
    }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0907a3df0125ba2c1028584d5f36a5cab4fa7c8e58624acabd09c8475328bb77 Read tag and commit observations from Git output at the selected revision.
fn output(cmd: &mut Command) -> Result<String, String> {
    let result = cmd.output().map_err(|err| format!("{cmd:?}: {err}"))?;
    if !result.status.success() {
        return Err(format!(
            "{cmd:?}: {}: {}",
            result.status,
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    String::from_utf8(result.stdout).map_err(|err| err.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 30924328767009f913cbe67949dc6d857f9e4fd8f63088cdf415c61044f73606 Read tag and commit observations from Git output at the selected revision.
fn source_tags(endpoint: &str, prefix: &str) -> Result<BTreeSet<String>, String> {
    let prefix = format!("refs/tags/{prefix}");
    let listing = output(Command::new("git").args([
        "-c",
        "protocol.version=2",
        "ls-remote",
        "--tags",
        endpoint,
        &format!("{prefix}*"),
    ]))?;
    let mut sources = BTreeSet::new();
    for line in listing.lines() {
        let (target, reference) = line.split_once('\t').ok_or("malformed git tag listing")?;
        let Some(name) = reference.strip_prefix(&prefix) else {
            continue;
        };
        let peeled = name.strip_suffix("^{}");
        let source = peeled.unwrap_or(name);
        match source_tag(source, target, peeled.is_some()) {
            SourceTag::Other => (),
            SourceTag::Mismatch => {
                return Err(format!("tag differs from its source: {reference}"));
            }
            SourceTag::Match => {
                sources.insert(source.to_owned());
            }
        }
    }
    Ok(sources)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 93a0c1bd810b32980badf8fcb31a57ece5304ffa83736c5e95add36faeef50cb Read tag and commit observations from Git output at the selected revision.
fn git_at(path: &Path, args: &[&str]) -> Result<String, String> {
    let mut cmd = Command::new("git");
    cmd.env_remove("GIT_DIR")
        .env_remove("GIT_COMMON_DIR")
        .env_remove("GIT_WORK_TREE")
        .arg("-C")
        .arg(path)
        .args(args);
    output(&mut cmd)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9eda4e32728fd293650214a18c708623cbcfdc75cb20abf31d4839ed3fdf0610 Stream Git first-parent history and deepen a shallow fetch through deeper_history.
fn write_history(
    endpoint: &str,
    tip: &str,
    mut sources: BTreeSet<String>,
    input: &mut impl Read,
    writer: &mut impl Write,
) -> Result<(), String> {
    let history = tempfile::tempdir().map_err(|err| err.to_string())?;
    let path = history.path();
    git_at(path, &["init", "--bare", "--quiet"])?;
    let mut depth = 128u64;
    loop {
        git_at(
            path,
            &[
                "fetch",
                "--quiet",
                "--no-tags",
                "--filter=tree:0",
                &format!("--depth={depth}"),
                endpoint,
                tip,
            ],
        )?;
        let chain = git_at(path, &["rev-list", "--first-parent", tip])?;
        for oid in chain.lines() {
            if sources.remove(oid) {
                writeln!(writer, "{oid}")
                    .and_then(|_| writer.flush())
                    .map_err(|err| err.to_string())?;
                if sources.is_empty() {
                    return Ok(());
                }
                let mut next = [0u8];
                match input.read_exact(&mut next) {
                    Err(err) if err.kind() == std::io::ErrorKind::UnexpectedEof => return Ok(()),
                    Err(err) => return Err(err.to_string()),
                    Ok(()) if next == [b'\n'] => (),
                    Ok(()) => return Err("expected a newline to request the next source".into()),
                }
            }
        }
        if sources.is_empty() {
            return Ok(());
        }
        let shallow = match fs::read_to_string(path.join("shallow")) {
            Ok(text) => text,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(err) => return Err(err.to_string()),
        };
        let last = chain
            .lines()
            .next_back()
            .ok_or("empty first-parent history")?;
        match deeper_history(depth, shallow.lines().any(|oid| oid == last)) {
            Ok(Some(next)) => depth = next,
            Ok(None) => return Ok(()),
            Err(()) => return Err("git history depth overflow".into()),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1733c21c7042e2e082d3f2e85fb16a8d7e7a6ac5959cc95c57255a97c303b8e6 Supply Git, command arguments and the history output writer.
pub fn run(args: &[String], writer: &mut impl Write) -> Result<(), String> {
    let [repository, branch, prefix] = args else {
        return Err(
            "usage: chrono-host-release source-tag-history OWNER/REPO BRANCH TAG_PREFIX".into(),
        );
    };
    let Some((owner, name)) = repository.split_once('/') else {
        return Err("invalid GitHub repository".into());
    };
    if ![owner, name]
        .iter()
        .all(|part| policy::name(part.as_bytes()))
    {
        return Err("invalid GitHub repository".into());
    }
    // Validate both literals as Git refs before using the prefix in a ref pattern.
    output(Command::new("git").args([
        "check-ref-format",
        &format!("refs/tags/{prefix}{}", "0".repeat(40)),
    ]))?;
    output(Command::new("git").args(["check-ref-format", &format!("refs/heads/{branch}")]))?;
    let endpoint = format!("https://github.com/{repository}.git");
    let sources = source_tags(&endpoint, prefix)?;
    if sources.is_empty() {
        return Ok(());
    }
    let branch_path: String = branch
        .bytes()
        .map(|byte| {
            if byte.is_ascii_alphanumeric() || b"-._~".contains(&byte) {
                char::from(byte).to_string()
            } else {
                format!("%{byte:02X}")
            }
        })
        .collect();
    let raw = output(
        Command::new("gh").args(["api", &format!("repos/{repository}/branches/{branch_path}")]),
    )?;
    let branch_info: serde_json::Value =
        serde_json::from_str(&raw).map_err(|err| err.to_string())?;
    let tip = branch_info["commit"]["sha"]
        .as_str()
        .ok_or("missing branch tip")?;
    if branch_info["protected"] != true
        || tip.len() != 40
        || !policy::valid_release_oid(tip.as_bytes())
    {
        return Err("expected a protected branch with a fixed commit".into());
    }
    write_history(
        &endpoint,
        tip,
        sources,
        &mut std::io::stdin().lock(),
        writer,
    )
}

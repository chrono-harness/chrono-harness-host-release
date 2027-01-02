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
pub(crate) fn history_environment() -> (keys: [&'static str; 3])
    ensures keys[0]@ == "GIT_DIR"@, keys[1]@ == "GIT_COMMON_DIR"@, keys[2]@ == "GIT_WORK_TREE"@,
{
    ["GIT_DIR", "GIT_COMMON_DIR", "GIT_WORK_TREE"]
}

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

/// The adapter supplies set membership and byte I/O. The trace exists only in
/// the proof and records attempts, including the original error on failure.
#[cfg(verus_keep_ghost)]
pub(crate) enum Event {
    Line(Seq<char>, Result<(), String>),
    Request(Result<Option<u8>, String>),
}

pub(crate) trait History {
    spec fn pending(&self) -> Set<Seq<char>>;
    spec fn trace(&self) -> Seq<Event>;

    fn take(&mut self, oid: &str) -> (found: bool)
        ensures
            found == old(self).pending().contains(oid@),
            final(self).pending() == old(self).pending().remove(oid@),
            final(self).trace() == old(self).trace();

    fn exhausted(&self) -> (done: bool)
        ensures done == (self.pending() == Set::<Seq<char>>::empty());

    fn line(&mut self, oid: &str) -> (result: Result<(), String>)
        ensures
            final(self).pending() == old(self).pending(),
            final(self).trace() == old(self).trace().push(Event::Line(oid@, result));

    fn request(&mut self) -> (result: Result<Option<u8>, String>)
        ensures
            final(self).pending() == old(self).pending(),
            final(self).trace() == old(self).trace().push(Event::Request(result));
}

pub(crate) open spec fn remaining(start: Set<Seq<char>>, rows: Seq<&str>, n: int) -> Set<Seq<char>>
    decreases n,
{
    if n <= 0 || n > rows.len() { start }
    else { remaining(start, rows, n - 1).remove(rows[n - 1]@) }
}

/// Only a matching source followed by a newline permits another observation.
pub(crate) open spec fn continued(start: Set<Seq<char>>, rows: Seq<&str>, log: Seq<Event>, n: int) -> Seq<Event>
    decreases n,
{
    if n <= 0 || n > rows.len() { log } else {
        let prefix = continued(start, rows, log, n - 1);
        let key = rows[n - 1]@;
        if remaining(start, rows, n - 1).contains(key) {
            prefix.push(Event::Line(key, Ok(()))).push(Event::Request(Ok(Some(10))))
        } else { prefix }
    }
}

pub(crate) open spec fn stopped(before: Set<Seq<char>>, log: Seq<Event>, key: Seq<char>,
    after: Seq<Event>, result: Result<bool, String>) -> bool
{
    let sent = log.push(Event::Line(key, Ok(())));
    let last = before.remove(key) == Set::<Seq<char>>::empty();
    before.contains(key) && match result {
        Ok(false) => if last { after == sent } else { after == sent.push(Event::Request(Ok(None))) },
        Ok(true) => false,
        Err(e) => after == log.push(Event::Line(key, Err(e)))
            || (!last && (after == sent.push(Event::Request(Err(e)))
                || (e@ == "expected a newline to request the next source"@
                    && exists|b:u8| b != 10 && after == #[trigger] sent.push(Event::Request(Ok(Some(b))))))),
    }
}

/// Read another byte only after the complete line is flushed, and only if a
/// different source could still be found. True means scan the next row.
fn advance<H: History>(stream: &mut H, oid: &str) -> (out: Result<bool, String>)
    ensures
        final(stream).pending() == old(stream).pending().remove(oid@),
        out == Ok(true) && old(stream).pending() != Set::<Seq<char>>::empty()
            ==> final(stream).pending() != Set::<Seq<char>>::empty(),
        out == Ok(true) ==> final(stream).trace() == (if old(stream).pending().contains(oid@) {
            old(stream).trace().push(Event::Line(oid@, Ok(()))).push(Event::Request(Ok(Some(10))))
        } else { old(stream).trace() }),
        out != Ok(true) ==> stopped(old(stream).pending(), old(stream).trace(), oid@, final(stream).trace(), out),
{
    if !stream.take(oid) {
        assert(stream.pending() =~= old(stream).pending());
        return Ok(true);
    }
    stream.line(oid)?;
    if stream.exhausted() { return Ok(false); }
    match stream.request()? {
        None => Ok(false),
        Some(10) => Ok(true),
        Some(_) => Err("expected a newline to request the next source".to_string()),
    }
}

/// A deeper fetch repeats the newest prefix. Keep the same pending set for
/// every page, so each source can be emitted only on its first encounter.
pub(crate) fn scan<H: History>(stream: &mut H, rows: &[&str]) -> (out: Result<bool, String>)
    ensures
        out == Ok(true) ==> final(stream).pending() != Set::<Seq<char>>::empty()
            && final(stream).pending() == remaining(old(stream).pending(), rows@, rows.len() as int)
            && final(stream).trace() == continued(old(stream).pending(), rows@, old(stream).trace(), rows.len() as int),
        out != Ok(true) ==> (old(stream).pending() == Set::<Seq<char>>::empty() && out == Ok(false)
            && final(stream).trace() == old(stream).trace() && final(stream).pending() == old(stream).pending())
            || exists|i:int| 0 <= i < rows.len()
                && final(stream).pending() == remaining(old(stream).pending(), rows@, i + 1)
                && stopped(remaining(old(stream).pending(), rows@, i),
                    continued(old(stream).pending(), rows@, old(stream).trace(), i),
                    (#[trigger] rows@[i])@, final(stream).trace(), out),
{
    if stream.exhausted() { return Ok(false); }
    let mut i = 0usize;
    while i < rows.len()
        invariant
            i <= rows.len(), stream.pending() != Set::<Seq<char>>::empty(),
            stream.pending() == remaining(old(stream).pending(), rows@, i as int),
            stream.trace() == continued(old(stream).pending(), rows@, old(stream).trace(), i as int),
        decreases rows.len() - i,
    {
        let step = advance(stream, rows[i]);
        assert(stream.pending() == remaining(old(stream).pending(), rows@, i + 1));
        if !step? { return Ok(false); }
        i += 1;
    }
    Ok(true)
}

fn at_boundary(last: &str, ids: &[&str]) -> (shallow: bool)
    ensures shallow == (exists|j:int| 0 <= j < ids.len() && (#[trigger] ids@[j])@ == last@),
{
    let mut i = 0usize;
    while i < ids.len()
        invariant
            i <= ids.len(),
            forall|j:int| 0 <= j < i ==> (#[trigger] ids@[j])@ != last@,
        decreases ids.len() - i,
    {
        if same_text(ids[i], last) { return true; }
        i += 1;
    }
    false
}

/// A missing shallow file ends the search. A boundary on an unrelated parent
/// does not shorten this chain. Preserve read errors even for an empty page.
pub(crate) fn next_page(depth: u64, rows: &[&str], boundary: Result<Option<&[&str]>, String>)
    -> (out: Result<Option<u64>, String>)
    ensures match boundary {
        Err(e) => out == Err(e),
        Ok(None) => out == Ok(None),
        Ok(Some(ids)) => if rows.len() == 0 {
            out is Err && out->Err_0@ == "empty first-parent history"@
        } else if exists|j:int| 0 <= j < ids.len() && (#[trigger] ids@[j])@ == rows@.last()@ {
            if depth * 2 > u64::MAX { out is Err && out->Err_0@ == "git history depth overflow"@ }
            else { out == Ok(Some((depth * 2) as u64)) }
        } else { out == Ok(None) },
    },
{
    let ids = match boundary? { None => return Ok(None), Some(ids) => ids };
    if rows.is_empty() { return Err("empty first-parent history".to_string()); }
    let last = rows[rows.len() - 1];
    match deeper_history(depth, at_boundary(last, ids)) {
        Ok(next) => Ok(next),
        Err(()) => Err("git history depth overflow".to_string()),
    }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ebcc976df78596fc163010b03fca6b765b2712c3c928eeb0481405f42f480e37 Read tag and commit observations from Git output at the selected revision.
fn output(cmd: &mut Command) -> Result<String, String> {
    let result = cmd.output().map_err(|err| format!("{cmd:?}: {err}"))?;
    let bytes = crate::delivery::command_output(
        Ok((result.status.code().unwrap_or(-1), result.stdout)),
        |_| {
            format!(
                "{cmd:?}: {}: {}",
                result.status,
                String::from_utf8_lossy(&result.stderr)
            )
        },
    )?;
    String::from_utf8(bytes).map_err(|err| err.to_string())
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
// verus-boundary 5ee9374710b07d9cba100a646e82180b9bd320c33bd0533208b6e4d180bed66a Read tag and commit observations from Git output at the selected revision.
fn git_at(path: &Path, args: &[&str]) -> Result<String, String> {
    let mut cmd = Command::new("git");
    for key in history_environment() {
        cmd.env_remove(key);
    }
    cmd.arg("-C").arg(path).args(args);
    output(&mut cmd)
}

#[cfg(not(verus_keep_ghost))]
struct Stream<'a, R, W> {
    sources: BTreeSet<String>,
    input: &'a mut R,
    writer: &'a mut W,
}

#[cfg(not(verus_keep_ghost))]
impl<R: Read, W: Write> History for Stream<'_, R, W> {
    // verus-boundary 1ea28c1bf110b995b38fb28dc0938039c3c3daea3bfa1790e20db7aaa46e712c Observe membership by removing the exact borrowed Git object ID from the native set.
    fn take(&mut self, oid: &str) -> bool {
        self.sources.remove(oid)
    }

    // verus-boundary 7afabd3a90648657204096454bd1e2d08784659223c23f25b89ac6e019ff0514 Observe the remaining native tag set without consuming stdin.
    fn exhausted(&self) -> bool {
        self.sources.is_empty()
    }

    // verus-boundary 6fd231616d391bb885cb848ea2ec44eb171c72a9ab355cf0aa8bacfb95eb25ed Write and flush one complete line to the reader before waiting for input.
    fn line(&mut self, oid: &str) -> Result<(), String> {
        writeln!(self.writer, "{oid}")
            .and_then(|_| self.writer.flush())
            .map_err(|err| err.to_string())
    }

    // verus-boundary 0b745b3eb2c2cd730010ce446fc84a23d2219052d841390d57ddd9a958b50a19 Preserve a single byte, closed input or the original reader error.
    fn request(&mut self) -> Result<Option<u8>, String> {
        let mut next = [0u8];
        match self.input.read_exact(&mut next) {
            Err(err) if err.kind() == std::io::ErrorKind::UnexpectedEof => Ok(None),
            Err(err) => Err(err.to_string()),
            Ok(()) => Ok(Some(next[0])),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fa59c38261a9789018d9247bcfa11252554367a1fb1cd6d898d0815fdd57604f Read first-parent pages at the pinned Git tip and observe shallow file availability.
fn write_history(
    endpoint: &str,
    tip: &str,
    sources: BTreeSet<String>,
    input: &mut impl Read,
    writer: &mut impl Write,
) -> Result<(), String> {
    let history = tempfile::tempdir().map_err(|err| err.to_string())?;
    let path = history.path();
    git_at(path, &["init", "--bare", "--quiet"])?;
    let mut depth = 128u64;
    let mut stream = Stream {
        sources,
        input,
        writer,
    };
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
        let rows: Vec<_> = chain.lines().collect();
        if !scan(&mut stream, &rows)? {
            return Ok(());
        }
        let shallow = fs::read_to_string(path.join("shallow"));
        let ids: Vec<_>;
        let boundary = match &shallow {
            Ok(text) => {
                ids = text.lines().collect();
                Ok(Some(ids.as_slice()))
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(err) => Err(err.to_string()),
        };
        match next_page(depth, &rows, boundary)? {
            Some(next) => depth = next,
            None => return Ok(()),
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

//! 只采集已登记失败目录和原生失败标记；两者共用有限内容容量。
#[cfg(not(verus_keep_ghost))]
use crate::files::{no_symlink_parents, relative_path};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
};

#[cfg(verus_keep_ghost)]
use super::roadmap;
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::roadmap;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {
pub const BOUND: u64 = 64 * 1024 * 1024;

/// The caller uses a single-line protocol marker. The first match selects the entire remainder of that line.
pub(crate) open spec fn marker_value(stream: Seq<u8>, marker: Seq<u8>, value: Seq<u8>) -> bool {
    exists|i: int, end: int| roadmap::first_at(stream, marker, i)
        && i + marker.len() <= end <= stream.len()
        && (end == stream.len() || stream[end] == 10)
        && (forall|j: int| i + marker.len() <= j < end ==> stream[j] != 10)
        && value == #[trigger] stream.subrange(i + marker.len(), end)
}

fn line_value<'a>(stream: &'a [u8], marker: &[u8]) -> (value: Option<&'a [u8]>)
    requires marker.len() > 0,
    ensures match value {
        Some(v) => marker_value(stream@, marker@, v@),
        None => forall|i: int| !roadmap::marker_at(stream@, marker@, i),
    },
{
    let Some(index) = roadmap::first_marker(stream, marker) else { return None; };
    assert(roadmap::marker_at(stream@, marker@, index as int));
    assert(index + marker.len() <= stream.len());
    let start = index + marker.len();
    let mut end = start;
    while end < stream.len() && stream[end] != 10
        invariant start <= end <= stream.len(),
            forall|j: int| start <= j < end ==> stream@[j] != 10,
        decreases stream.len() - end,
    { end += 1; }
    let value = slice_subrange(stream, start, end);
    assert(roadmap::first_at(stream@, marker@, index as int));
    assert(value@ == stream@.subrange(index + marker.len(), end as int));
    assert(marker_value(stream@, marker@, value@)) by {
        assert(exists|i: int, e: int| i == index && e == end
            && roadmap::first_at(stream@, marker@, i)
            && i + marker.len() <= e <= stream.len()
            && (e == stream.len() || stream@[e] == 10)
            && (forall|j: int| i + marker.len() <= j < e ==> stream@[j] != 10)
            && value@ == #[trigger] stream@.subrange(i + marker.len(), e));
    }
    Some(value)
}

pub(crate) fn marked_directory<'a>(stdout: &'a [u8], stderr: &'a [u8], marker: &[u8]) -> (value: Option<&'a [u8]>)
    requires marker.len() > 0,
    ensures match value {
        Some(v) => marker_value(stdout@, marker@, v@)
            || ((forall|i: int| !roadmap::marker_at(stdout@, marker@, i))
                && marker_value(stderr@, marker@, v@)),
        None => (forall|i: int| !roadmap::marker_at(stdout@, marker@, i))
            && (forall|i: int| !roadmap::marker_at(stderr@, marker@, i)),
    },
{
    match line_value(stdout, marker) {
        Some(value) => Some(value),
        None => line_value(stderr, marker),
    }
}

pub(crate) fn bytes_after_copy(bound: u64, used: u64, size: u64) -> (total: Option<u64>)
    ensures
        total.is_some() == (used as int + size as int <= bound as int),
        total.is_some() ==> total.unwrap() as int == used as int + size as int,
{
    if used > bound || size > bound - used { None } else { Some(used + size) }
}

#[derive(Clone, Copy)]
pub(crate) struct FileIdentity {
    pub dev: u64,
    pub ino: u64,
    pub len: u64,
    pub mtime: i64,
    pub mtime_nsec: i64,
}

/// The second metadata observation belongs to the opened file after its bounded read.
pub(crate) fn read_observed<F: Copy, B, R, M>(input: F, limit: u64, read: R, observe: M)
    -> (out: Result<(B, FileIdentity), String>)
    where R: FnOnce(F, u64) -> Result<B, String>,
        M: FnOnce(F) -> Result<FileIdentity, String>,
    requires
        read.requires((input, limit)),
        forall|bytes: B| #[trigger] read.ensures((input, limit), Ok(bytes))
            ==> observe.requires((input,)),
    ensures match out {
        Ok((bytes, actual)) => read.ensures((input, limit), Ok(bytes))
            && observe.ensures((input,), Ok(actual)),
        Err(e) => read.ensures((input, limit), Err(e))
            || exists|bytes: B| #[trigger] read.ensures((input, limit), Ok(bytes))
                && observe.ensures((input,), Err(e)),
    },
{
    let readback = read(input, limit);
    assert(read.ensures((input, limit), readback));
    let bytes = readback?;
    assert(read.ensures((input, limit), Ok(bytes)));
    let actual = observe(input);
    assert(observe.ensures((input,), actual));
    Ok((bytes, actual?))
}

/// The caller has reserved the observed file size and supplies the actual write and flush.
pub(crate) fn publish_observed<'a, E, F>(
    before: FileIdentity,
    after: FileIdentity,
    bytes: &'a [u8],
    used: &mut u64,
    total: u64,
    publish: F,
) -> (out: Result<bool, E>)
    where F: FnOnce(&'a [u8]) -> Result<(), E>,
    requires total as int == *old(used) as int + before.len as int,
        before == after && bytes.len() == before.len ==> publish.requires((bytes,)),
    ensures
        out matches Ok(false) <==> before != after || bytes.len() != before.len,
        out matches Ok(true) ==> publish.ensures((bytes,), Ok(())),
        match out { Err(e) => publish.ensures((bytes,), Err(e)), Ok(_) => true },
        *final(used) as int == *old(used) as int + (if out matches Ok(true) { bytes.len() as int } else { 0 }),
{
    if bytes.len() as u64 != before.len || before.dev != after.dev || before.ino != after.ino
        || before.len != after.len || before.mtime != after.mtime
        || before.mtime_nsec != after.mtime_nsec
    {
        return Ok(false);
    }
    publish(bytes)?;
    *used = total;
    Ok(true)
}

pub(crate) fn nested_eligible(absolute: bool, directory: bool, parent_is_temp: bool, native_name: bool) -> (eligible: bool)
    ensures eligible == (absolute && directory && parent_is_temp && native_name),
{ absolute && directory && parent_is_temp && native_name }

pub(crate) fn group_status(sources_available: bool, all_files_retained: bool) -> (label: &'static str)
    ensures label@ == (if sources_available && all_files_retained { "retained"@ } else { "partial"@ }),
{ if sources_available && all_files_retained { "retained" } else { "partial" } }

/// A depth-first walk pops from the back. Keep every older sibling below
/// the newly observed entries and visit those entries in ascending order.
pub(crate) fn schedule_children<T>(pending: &mut Vec<T>, mut entries: Vec<T>)
    ensures
        final(pending).len() == old(pending).len() + entries.len(),
        forall|i:int| 0 <= i < old(pending).len() ==> final(pending)@[i] == old(pending)@[i],
        forall|i:int| 0 <= i < entries.len()
            ==> final(pending)@[final(pending).len() - 1 - i] == entries@[i],
{
    let ghost sorted = entries@;
    let ghost base = pending@;
    while entries.len() > 0
        invariant
            pending.len() + entries.len() == base.len() + sorted.len(),
            entries.len() <= sorted.len(),
            forall|i:int| 0 <= i < entries.len() ==> entries@[i] == sorted[i],
            forall|i:int| 0 <= i < base.len() ==> pending@[i] == base[i],
            forall|i:int| entries.len() <= i < sorted.len()
                ==> pending@[base.len() + sorted.len() - 1 - i] == sorted[i],
        decreases entries.len(),
    {
        let child = entries.pop().unwrap();
        pending.push(child);
    }
}

/// Keep the three attempts in order, including their failure records.
/// Each copy receives the state (including remaining space) of its predecessor.
pub(crate) fn primary_files<S,T,F>(state: S, copy: F) -> (out: (S, Vec<T>))
    where F: Fn(S,&'static str) -> (S,T)
    requires
        copy.requires((state,"stdout")),
        forall|s:S| #[trigger] copy.requires((s,"stderr")),
        forall|s:S| #[trigger] copy.requires((s,"process.json")),
    ensures
        out.1.len() == 3,
        exists|a:S,b:S| #[trigger] copy.ensures((state,"stdout"),(a,out.1@[0]))
            && #[trigger] copy.ensures((a,"stderr"),(b,out.1@[1]))
            && copy.ensures((b,"process.json"),(out.0,out.1@[2])),
{
    let (a, first) = copy(state,"stdout");
    let (b, second) = copy(a,"stderr");
    let (last, process) = copy(b,"process.json");
    let mut files = Vec::new();
    files.push(first);
    files.push(second);
    files.push(process);
    assert(copy.ensures((state,"stdout"),(a,files@[0])));
    assert(copy.ensures((a,"stderr"),(b,files@[1])));
    assert(copy.ensures((b,"process.json"),(last,files@[2])));
    (last,files)
}

/// Absent directories are legitimate. For a file, only a retained copy
/// counts, including when it is empty.
pub(crate) open spec fn acceptable(source: bool, status: &str) -> bool {
    if source { status@ == "observed"@ || status@ == "absent"@ }
    else { status@ == "retained"@ }
}

#[verifier::prophetic]
pub(crate) open spec fn reported<'a,T,F>(row: &'a T, read: F, source: bool, ok: bool) -> bool
    where F: Fn(&'a T) -> &'a str
{
    exists|status:&str| #[trigger] read.ensures((row,),status) && acceptable(source,status) == ok
}

#[verifier::prophetic]
pub(crate) open spec fn checked_reports<'a,T,F>(rows: &'a [T], read: F, source: bool, n: int) -> bool
    where F: Fn(&'a T) -> &'a str
{
    0 <= n <= rows.len() && forall|i:int| 0 <= i < n ==> reported(&rows[i],read,source,true)
}

#[verifier::prophetic]
pub(crate) open spec fn incomplete<'a,T,F>(rows: &'a [T], read: F, source: bool) -> bool
    where F: Fn(&'a T) -> &'a str
{
    exists|i:int| 0 <= i < rows.len() && #[trigger] checked_reports(rows,read,source,i)
        && reported(&rows[i],read,source,false)
}

fn complete<'a,T,F>(rows: &'a [T], read: &F, source: bool) -> (ok: bool)
    where F: Fn(&'a T) -> &'a str
    requires forall|i:int| 0 <= i < rows.len() ==> #[trigger] read.requires((&rows[i],)),
    ensures if ok { checked_reports(rows,*read,source,rows.len() as int) }
        else { incomplete(rows,*read,source) },
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), checked_reports(rows,*read,source,i as int),
            forall|j:int| 0 <= j < rows.len() ==> #[trigger] read.requires((&rows[j],)),
        decreases rows.len() - i,
    {
        let status = read(&rows[i]);
        let ok = if source { status == "observed" || status == "absent" } else { status == "retained" };
        assert(read.ensures((&rows[i as int],),status));
        assert(reported(&rows[i as int],*read,source,ok));
        if !ok { return false; }
        i += 1;
    }
    true
}

pub(crate) fn report_status<'a,T,F>(sources: &'a [T], files: &'a [T], read: F) -> (status: &'static str)
    where F: Fn(&'a T) -> &'a str
    requires
        forall|i:int| 0 <= i < sources.len() ==> #[trigger] read.requires((&sources[i],)),
        forall|i:int| 0 <= i < files.len() ==> #[trigger] read.requires((&files[i],)),
    ensures
        (status@ == "retained"@ && checked_reports(sources,read,true,sources.len() as int)
            && checked_reports(files,read,false,files.len() as int))
        || (status@ == "partial"@ && (incomplete(sources,read,true) || incomplete(files,read,false))),
{
    group_status(complete(sources,&read,true),complete(files,&read,false))
}
}

#[cfg(not(verus_keep_ghost))]
impl From<&fs::Metadata> for FileIdentity {
    // verus-boundary 7342757a06f65bec83cd43f46f8d629e49e4fe2dacd261fd27d4467f3bd7e915 Convert the configured evidence description to native file paths.
    fn from(meta: &fs::Metadata) -> Self {
        Self {
            dev: meta.dev(),
            ino: meta.ino(),
            len: meta.len(),
            mtime: meta.mtime(),
            mtime_nsec: meta.mtime_nsec(),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub struct Retained {
    pub nested: Option<Value>,
    pub registered: Option<Value>,
    pub failures: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
struct Collector<'a> {
    output: &'a Path,
    used: u64,
    failures: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
impl Collector<'_> {
    // verus-boundary 07a2ea6d47ef3f29e86f621f889ca71d3ad25a6aed1399d46b411a5279b2afed Read native file metadata and stream the reserved bytes through publish_observed.
    fn file(&mut self, root: &Path, file: &Path, destination: &str) -> Value {
        let relative = match file.strip_prefix(root).ok().and_then(Path::to_str) {
            Some(relative) => relative,
            None => {
                self.failures
                    .push("failure evidence has no root-relative UTF-8 path".into());
                return json!({"status":"unavailable","reason":"invalid retained path"});
            }
        };
        let mut record = json!({"source":relative,"status":"omitted"});
        let result = (|| -> Result<(), String> {
            let metadata = fs::symlink_metadata(file).map_err(|e| e.to_string())?;
            if !metadata.is_file() || no_symlink_parents(root, relative).is_err() {
                record["reason"] = json!("not a regular retained file");
                return Ok(());
            }
            let Some(total) = bytes_after_copy(BOUND, self.used, metadata.len()) else {
                record["reason"] = json!("bounded evidence limit");
                record["bytes"] = json!(metadata.len());
                return Ok(());
            };
            let remaining = BOUND - self.used;
            let input = File::open(file).map_err(|e| e.to_string())?;
            let (raw, after) = read_observed(
                &input,
                remaining + 1,
                |file, limit| {
                    let mut raw = Vec::new();
                    file.take(limit)
                        .read_to_end(&mut raw)
                        .map_err(|e| e.to_string())?;
                    Ok(raw)
                },
                |file| {
                    file.metadata()
                        .map(|metadata| FileIdentity::from(&metadata))
                        .map_err(|e| e.to_string())
                },
            )?;
            let copied = publish_observed(
                FileIdentity::from(&metadata),
                after,
                &raw,
                &mut self.used,
                total,
                |bytes| {
                    relative_path(destination)?;
                    let target = crate::files::prepare_publication(self.output, destination)?;
                    let mut target = OpenOptions::new()
                        .write(true)
                        .create_new(true)
                        .open(target)
                        .map_err(|e| e.to_string())?;
                    target
                        .write_all(bytes)
                        .and_then(|()| target.flush())
                        .map_err(|e| e.to_string())?;
                    Ok::<(), String>(())
                },
            )?;
            if !copied {
                record["reason"] = json!("source changed during retention");
                record["bytes"] = json!(raw.len());
                return Ok(());
            }
            record = json!({"source":relative,"status":"retained","path":destination,"bytes":raw.len(),"sha256":crate::files::sha256(&raw)});
            Ok(())
        })();
        if let Err(failure) = result {
            record["status"] = json!("unavailable");
            record["reason"] = json!(&failure);
            self.failures.push(failure);
        }
        record
    }

    // verus-boundary 0b08c5170663f4cc6b3fc038908d5006f4678ba0c7e8e8258b8535f65a970db7 Supply sorted filesystem entries to schedule_children and report path and read errors.
    fn tree(&mut self, root: &Path, start: &Path, prefix: &str) -> Vec<Value> {
        let mut pending = vec![start.to_owned()];
        let mut records = Vec::new();
        while let Some(current) = pending.pop() {
            let relative = match current.strip_prefix(root).ok().and_then(Path::to_str) {
                Some(relative) => relative,
                None => {
                    self.failures.push("non UTF-8 failure evidence path".into());
                    records.push(json!({"source":current.strip_prefix(root).unwrap_or(&current).to_string_lossy(),"status":"unavailable","reason":"non UTF-8 failure evidence path"}));
                    continue;
                }
            };
            if let Err(failure) = no_symlink_parents(root, relative) {
                self.failures.push(failure.clone());
                records.push(json!({"source":relative,"status":"unavailable","reason":failure}));
                continue;
            }
            match fs::symlink_metadata(&current) {
                Ok(metadata) if metadata.is_dir() => {
                    match fs::read_dir(&current).and_then(|entries| {
                        entries
                            .map(|e| e.map(|e| e.path()))
                            .collect::<Result<Vec<_>, _>>()
                    }) {
                        Ok(mut entries) => {
                            entries.sort();
                            schedule_children(&mut pending, entries);
                        }
                        Err(failure) => {
                            self.failures.push(failure.to_string());
                            records.push(json!({"source":relative,"status":"unavailable","reason":failure.to_string()}));
                        }
                    }
                }
                Ok(_) => records.push(self.file(root, &current, &format!("{prefix}/{relative}"))),
                Err(failure) => {
                    self.failures.push(failure.to_string());
                    records.push(json!({"source":relative,"status":"unavailable","reason":failure.to_string()}));
                }
            }
        }
        records
    }
}

/// 非 UTF-8 业务输出仍是原字节；仅标记中的路径要求 UTF-8。
#[cfg(not(verus_keep_ghost))]
// verus-boundary b8a4f1421b44cf52ee628a1dd530ba890d930952cbb941be0013a012b485ccff Walk the registered filesystem sources and use nested_eligible and report_status to report retention.
pub fn retain(
    root: &Path,
    output: &Path,
    phase: &str,
    directories: &[String],
    stdout: &[u8],
    stderr: &[u8],
) -> Retained {
    let mut collector = Collector {
        output,
        used: 0,
        failures: Vec::new(),
    };
    let marker = b"original native publication process evidence: ";
    let source = marked_directory(stdout, stderr, marker);
    let nested = source.map(|source| {
        let result = (|| -> Result<PathBuf, String> {
            let source = PathBuf::from(std::str::from_utf8(source).map_err(|e|e.to_string())?.trim());
            let metadata = fs::symlink_metadata(&source).map_err(|e|e.to_string())?;
            let temp = fs::canonicalize(std::env::temp_dir()).map_err(|e|e.to_string())?;
            let resolved = fs::canonicalize(&source).map_err(|e|e.to_string())?;
            if !nested_eligible(
                source.is_absolute(),
                metadata.is_dir(),
                resolved.parent() == Some(temp.as_path()),
                resolved.file_name().and_then(|s|s.to_str()).is_some_and(|s|s.starts_with("chrono-native-publication-failure-")),
            ) {
                return Err("retained directory is outside the native fixture boundary".into());
            }
            Ok(resolved)
        })();
        match result {
            Ok(source) => {
                let prefix = format!("failure-evidence/{phase}");
                let (state, mut files) = primary_files(&mut collector, |state, name| {
                    let file = state.file(&source,&source.join(name),&format!("{prefix}/{name}"));
                    (state,file)
                });
                let preparation = source.join("state/collection/preparation");
                match fs::symlink_metadata(&preparation) {
                    Ok(metadata) if metadata.is_dir() => files.extend(state.tree(&source,&preparation,&prefix)),
                    Ok(_) => files.push(json!({"source":"state/collection/preparation","status":"omitted","reason":"not a regular retained directory"})),
                    Err(failure) if failure.kind()==std::io::ErrorKind::NotFound => {},
                    Err(failure) => {
                        state.failures.push(failure.to_string());
                        files.push(json!({"source":"state/collection/preparation","status":"unavailable","reason":failure.to_string()}));
                    }
                }
                let status = report_status(&[], &files, |f| f["status"].as_str().unwrap_or_default());
                json!({"status":status,"source":source.file_name().and_then(|s|s.to_str()),"files":files,"bytes":state.used,"bound_bytes":BOUND})
            }
            Err(failure) => {
                collector.failures.push(failure.clone());
                json!({"status":"unavailable","reason":failure})
            }
        }
    });
    let registered = if directories.is_empty() {
        None
    } else {
        let before = collector.used;
        let mut sources = Vec::new();
        let mut files = Vec::new();
        for directory in directories {
            let relative = directory.trim_end_matches('/');
            match no_symlink_parents(root,relative).and_then(|path| match fs::symlink_metadata(&path) {
                Ok(metadata)=>Ok(Some((path,metadata))),
                Err(failure) if failure.kind()==std::io::ErrorKind::NotFound=>Ok(None),
                Err(failure)=>Err(failure.to_string()),
            }) {
                Ok(None)=>sources.push(json!({"source":directory,"status":"absent"})),
                Ok(Some((path,metadata))) if metadata.is_dir()=>{
                    sources.push(json!({"source":directory,"status":"observed"}));files.extend(collector.tree(root,&path,&format!("failure-evidence/registered/{phase}")));
                }
                Ok(Some(_))=>sources.push(json!({"source":directory,"status":"unavailable","reason":"not a regular directory"})),
                Err(failure)=>{collector.failures.push(failure.clone());sources.push(json!({"source":directory,"status":"unavailable","reason":failure}));}
            }
        }
        let status = report_status(&sources, &files, |f| {
            f["status"].as_str().unwrap_or_default()
        });
        Some(
            json!({"status":status,"sources":sources,"files":files,"bytes":collector.used-before,"bound_bytes":BOUND-before}),
        )
    };
    Retained {
        nested,
        registered,
        failures: collector.failures,
    }
}

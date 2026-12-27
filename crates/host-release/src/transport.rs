//! 发布单执行物的流式 tar。数据容量由文件系统承载，不经过 JSON 字节数组。
#[cfg(verus_keep_ghost)]
use super::{delivery, executable_entry, executable_file, same_executable};
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::{delivery, executable_entry, executable_file, same_executable};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
/// Receipt sizes are unsigned. Check the entire JSON integer before narrowing
/// a mode, even when its low bits alone would make an executable.
pub(crate) open spec fn identity_error(hash:Option<&str>, size:Option<u64>, mode:Option<u64>)
    -> Option<&'static str>
{
    if hash.is_none() || hash.unwrap().spec_bytes().len() != 64
        || !delivery::lower_hex(hash.unwrap().spec_bytes()) {
        Some("E_RELEASE_TRANSPORT: invalid executable digest")
    } else if size.is_none() {
        Some("E_RELEASE_TRANSPORT: invalid executable size")
    } else if mode.is_none() || mode.unwrap() > 4095 {
        Some("E_RELEASE_TRANSPORT: invalid executable mode")
    } else if (mode.unwrap() as u32) & 73 == 0 {
        Some("E_RELEASE_TRANSPORT: missing executable mode")
    } else { None }
}

pub(crate) fn decode_executable(hash:Option<&str>, size:Option<u64>, mode:Option<u64>)
    -> (out:Result<ExecutableIdentity,String>)
    ensures match identity_error(hash,size,mode) {
        Some(reason) => out matches Err(e) && e@ == reason@,
        None => out matches Ok(id) && id.sha256@ == hash.unwrap()@
            && Some(id.size) == size && Some(id.mode as u64) == mode,
    },
{
    let sha256 = match hash {
        Some(s) if delivery::valid_digest(s) => s.to_string(),
        _ => return Err("E_RELEASE_TRANSPORT: invalid executable digest".to_string()),
    };
    let Some(size) = size else { return Err("E_RELEASE_TRANSPORT: invalid executable size".to_string()); };
    let mode = match mode {
        Some(m) if m <= 0o7777 => m as u32,
        _ => return Err("E_RELEASE_TRANSPORT: invalid executable mode".to_string()),
    };
    if !executable_file(true,mode) {
        return Err("E_RELEASE_TRANSPORT: missing executable mode".to_string());
    }
    Ok(ExecutableIdentity { sha256, size, mode })
}

/// Bind the raw tar header to the declared executable before copying any bytes.
pub fn admit_member(name: &[u8], regular: bool, size: u64, mode: u32,
    declared_size: u64, declared_mode: u32) -> (out: Result<(), String>)
    ensures out.is_ok() == (regular
        && name@ == seq![101u8,120,101,99,117,116,97,98,108,101]
        && size == declared_size && mode == declared_mode && mode <= 4095 && mode & 73 != 0),
        out matches Err(e) ==> e@ == "E_RELEASE_TRANSPORT: invalid executable archive member/path/mode"@,
{
    if executable_entry(name, regular, size, mode, declared_size, declared_mode)
        && executable_file(true, mode) {
        Ok(())
    } else {
        Err("E_RELEASE_TRANSPORT: invalid executable archive member/path/mode".to_string())
    }
}

/// The next header is only read after consuming the first entry. Its error
/// takes precedence over any mismatch in the copied executable.
pub fn single_member<T,C,N>(first: Option<Result<T,String>>, copy: C, end: N,
    hash: &str, size: u64, mode: u32) -> (out: Result<(String,u64,u32),String>)
    where C: FnOnce(T) -> Result<(String,u64,u32),String>, N: FnOnce() -> Result<bool,String>,
    requires
        forall|entry:T| first == Some(Ok::<T,String>(entry)) ==> copy.requires((entry,)),
        forall|entry:T, bytes:(String,u64,u32)| first == Some(Ok::<T,String>(entry))
            && copy.ensures((entry,),Ok(bytes)) ==> end.requires(()),
    ensures match first {
        None => out matches Err(e) && e@ == "E_RELEASE_TRANSPORT: missing executable entry"@,
        Some(Err(e)) => out == Err(e),
        Some(Ok(entry)) => exists|read:Result<(String,u64,u32),String>|
            #[trigger] copy.ensures((entry,),read) && match read {
                Err(e) => out == Err(e),
                Ok(bytes) => exists|tail:Result<bool,String>| #[trigger] end.ensures((),tail)
                    && match tail {
                        Err(e) => out == Err(e),
                        Ok(false) => out matches Err(e)
                            && e@ == "E_RELEASE_TRANSPORT: multiple executable archive entries"@,
                        Ok(true) => if bytes.0@ == hash@ && bytes.1 == size && bytes.2 == mode {
                            out == Ok(bytes)
                        } else { out matches Err(e)
                            && e@ == "E_RELEASE_TRANSPORT: transported executable identity mismatch"@ },
                    },
            },
    },
{
    let Some(entry) = first else {
        return Err("E_RELEASE_TRANSPORT: missing executable entry".to_string());
    };
    let bytes = copy(entry?)?;
    if !end()? {
        return Err("E_RELEASE_TRANSPORT: multiple executable archive entries".to_string());
    }
    if !same_executable(&bytes.0, bytes.1, bytes.2, hash, size, mode) {
        return Err("E_RELEASE_TRANSPORT: transported executable identity mismatch".to_string());
    }
    Ok(bytes)
}

/// Inspect the next member once. A tar reader failure keeps its original value.
pub fn archive_finished<T, E>(next: Option<Result<T, E>>) -> (end: Result<bool, E>)
    ensures end == match next {
        None => Ok(true),
        Some(Ok(_)) => Ok(false),
        Some(Err(failure)) => Err(failure),
    },
{
    match next {
        None => Ok(true),
        Some(Ok(_)) => Ok(false),
        Some(Err(failure)) => Err(failure),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe as policy;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs::{self, File, OpenOptions},
    io::Write,
    os::unix::fs::PermissionsExt,
    path::Path,
};

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Eq, PartialEq))]
pub struct ExecutableIdentity {
    pub sha256: String,
    pub size: u64,
    pub mode: u32,
}

#[cfg(not(verus_keep_ghost))]
impl ExecutableIdentity {
    // verus-boundary 43c2df1df6fbb0895fbbee8970c3bdf173f784ad30e38c79278d2cbc00aef88f Project the three JSON fields for decode_executable.
    pub fn from_receipt(value: &Value) -> Result<Self, String> {
        decode_executable(
            value["sha256"].as_str(),
            value["size"].as_u64(),
            value["mode"].as_u64(),
        )
    }

    // verus-boundary 6dd6c3ce07778e64df167f98e4665bc21b0254e6ff12b8e1e4f56250d4ec9e5a Decode or serialize executable and transport receipt fields.
    pub fn receipt(&self, path: &str) -> Value {
        json!({"path": path, "sha256": self.sha256, "size": self.size,
            "mode": self.mode, "error": null})
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Eq, PartialEq))]
pub struct ArchiveIdentity {
    pub sha256: String,
    pub size: u64,
}

#[cfg(not(verus_keep_ghost))]
impl ArchiveIdentity {
    // verus-boundary d2b16c4fb8f29252466cd3c4a94d562ca274c3f301fdccae2fcdd86d69e04beb Decode or serialize executable and transport receipt fields.
    pub fn receipt(&self) -> Value {
        json!({"path": "executable.tar", "sha256": self.sha256, "size": self.size})
    }
}

pub struct PackedExecutable {
    pub executable: ExecutableIdentity,
    pub archive: ArchiveIdentity,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 195c27b14c3ad164239415d6165eed3c5a2b4fbbbfd7893563081e87fb7bfa98 Render an archive transport error.
fn error(message: impl std::fmt::Display) -> String {
    format!("E_RELEASE_TRANSPORT: {message}")
}

/// 调用方提供自己的源码／clone 根与登记路径；不扫描或推断资产。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4eade3301fe64a1511eb7313cc158b6177d2f1890ff590f5447d0cf9f8e785c5 Read the filesystem identity of the source executable.
pub fn observe(root: &Path, relative: &str) -> Result<ExecutableIdentity, String> {
    let path = crate::files::no_symlink_parents(root, relative)?;
    let metadata = fs::symlink_metadata(&path).map_err(error)?;
    let mode = metadata.permissions().mode() & 0o7777;
    if !policy::executable_file(metadata.is_file(), mode) {
        return Err(error(format!("not a regular executable: {relative}")));
    }
    let (sha256, size) = crate::files::file_identity(&path)?;
    Ok(ExecutableIdentity { sha256, size, mode })
}

/// archive 可以位于源码根外，必须不存在。失败的部分原件由发布单元保管。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 489ddcce3d3d0dfc1c4fc3695e10698b6090c7128eeb611aacb204dea303431d Write the executable and metadata to the native archive.
pub fn pack(root: &Path, relative: &str, archive: &Path) -> Result<PackedExecutable, String> {
    let executable = observe(root, relative)?;
    let source = crate::files::no_symlink_parents(root, relative)?;
    let mut input = File::open(source).map_err(error)?;
    let metadata = input.metadata().map_err(error)?;
    if !policy::executable_entry(
        b"executable",
        metadata.is_file(),
        metadata.len(),
        metadata.permissions().mode() & 0o7777,
        executable.size,
        executable.mode,
    ) {
        return Err(error("source metadata changed before archiving"));
    }
    let output = OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(archive)
        .map_err(error)?;
    let mut builder = tar::Builder::new(output);
    let mut header = tar::Header::new_gnu();
    header.set_uid(0);
    header.set_gid(0);
    header.set_mtime(0);
    header.set_entry_type(tar::EntryType::Regular);
    header.set_mode(executable.mode);
    header.set_size(executable.size);
    header.set_cksum();
    builder
        .append_data(&mut header, "executable", &mut input)
        .map_err(error)?;
    let mut output = builder.into_inner().map_err(error)?;
    output.flush().map_err(error)?;
    drop(output);
    let (sha256, size) = crate::files::file_identity(archive)?;
    Ok(PackedExecutable {
        executable,
        archive: ArchiveIdentity { sha256, size },
    })
}

/// 先核完整归档，再流式核单一文件，最后原子替换登记的消费路径。
/// 原生 artifact/run/attempt 和 receipt 由上层在调用前核对。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7b64822ad73c73830932980dd6f960d2c4de55f38021c336c2b5b72981d69877 Supply tar entries, streamed bytes and the final header to admit_member and single_member.
fn read_archive(
    archive: &Path,
    expected_archive: &ArchiveIdentity,
    expected: &ExecutableIdentity,
    output: &mut impl Write,
) -> Result<ExecutableIdentity, String> {
    if !fs::symlink_metadata(archive).map_err(error)?.is_file() {
        return Err(error("archive is not a regular file"));
    }
    let (sha256, size) = crate::files::file_identity(archive)?;
    if !policy::same_content(
        &sha256,
        size,
        &expected_archive.sha256,
        expected_archive.size,
    ) {
        return Err(error("selected executable archive mismatch"));
    }
    let mut package = tar::Archive::new(File::open(archive).map_err(error)?);
    let mut entries = package.entries().map_err(error)?;
    let (sha256, size, mode) = single_member(
        entries.next().map(|value| value.map_err(error)),
        |mut entry| {
            let mode = entry.header().mode().map_err(error)?;
            admit_member(
                entry.path_bytes().as_ref(),
                entry.header().entry_type().is_file(),
                entry.size(),
                mode,
                expected.size,
                expected.mode,
            )?;
            let (sha256, size) = crate::files::copy_hashed(&mut entry, output)?;
            Ok((sha256, size, mode))
        },
        || archive_finished(entries.next()).map_err(error),
        &expected.sha256,
        expected.size,
        expected.mode,
    )?;
    Ok(ExecutableIdentity { sha256, size, mode })
}

/// collector 只流式核归档内容，不暂存或执行工具。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3da8546e10fc394f46a4f4617b94c2fc26e6d5452b498ef8f7cd1a2df86f39af Read archive bytes and install or validate the extracted executable.
pub fn validate(
    archive: &Path,
    expected_archive: &ArchiveIdentity,
    expected: &ExecutableIdentity,
) -> Result<ExecutableIdentity, String> {
    read_archive(archive, expected_archive, expected, &mut std::io::sink())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9a42bbaadd6d7e6e0fede757735ef763ac006b754abfa60698d6fe962a1cbca9 Read archive bytes and install or validate the extracted executable.
pub fn import(
    archive: &Path,
    expected_archive: &ArchiveIdentity,
    expected: &ExecutableIdentity,
    root: &Path,
    relative: &str,
) -> Result<ExecutableIdentity, String> {
    let destination = crate::files::prepare_publication(root, relative)?;
    let parent = destination
        .parent()
        .ok_or_else(|| error("missing destination parent"))?;
    let mut temporary = tempfile::NamedTempFile::new_in(parent).map_err(error)?;
    let identity = read_archive(archive, expected_archive, expected, temporary.as_file_mut())?;
    temporary.as_file_mut().flush().map_err(error)?;
    temporary
        .as_file()
        .set_permissions(fs::Permissions::from_mode(identity.mode))
        .map_err(error)?;
    let actual_mode = temporary
        .as_file()
        .metadata()
        .map_err(error)?
        .permissions()
        .mode()
        & 0o7777;
    if !policy::same_executable(
        &identity.sha256,
        identity.size,
        actual_mode,
        &expected.sha256,
        expected.size,
        expected.mode,
    ) {
        return Err(error("transported executable identity mismatch"));
    }
    crate::files::no_symlink_parents(root, relative)?;
    temporary.persist(destination).map_err(error)?;
    Ok(identity)
}

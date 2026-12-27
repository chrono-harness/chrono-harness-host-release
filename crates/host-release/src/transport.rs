//! 发布单执行物的流式 tar。数据容量由文件系统承载，不经过 JSON 字节数组。
#[cfg(verus_keep_ghost)]
use super::{delivery, executable_entry, executable_file, same_content, same_executable};
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::{
    delivery, executable_entry, executable_file, same_content, same_executable,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
/// Reopen the observed path, and admit only that handle with the expected
/// length and permission bits. No archive is opened in this step.
pub(crate) fn reopen_source<'a,P:Copy,I,O,R>(root:P, relative:&'a str, observe:O, reopen:R)
    -> (out:Result<(I,ExecutableIdentity),String>)
    where O:FnOnce(P,&'a str)->Result<ExecutableIdentity,String>,
        R:FnOnce(P,&'a str)->Result<(I,bool,u64,u32),String>,
    requires forall|id:ExecutableIdentity| #[trigger] observe.ensures((root,relative),Ok(id))
            ==> reopen.requires((root,relative)),
        observe.requires((root,relative)),
    ensures (out matches Err(e) && observe.ensures((root,relative),Err(e)))
        || exists|id:ExecutableIdentity| #[trigger] observe.ensures((root,relative),Ok(id)) && (
            (out matches Err(e) && reopen.ensures((root,relative),Err(e)))
            || exists|file:(I,bool,u64,u32)| #[trigger] reopen.ensures((root,relative),Ok(file))
                && if file.1 && file.2 == id.size && file.3 & 4095 == id.mode {
                    out == Ok((file.0,id))
                } else {
                    out matches Err(e) && e@ == "E_RELEASE_TRANSPORT: source metadata changed before archiving"@
                }
        ),
{
    let id = observe(root,relative)?;
    let (input,regular,len,raw_mode) = reopen(root,relative)?;
    let name = [b'e',b'x',b'e',b'c',b'u',b't',b'a',b'b',b'l',b'e'];
    assert(name@ =~= seq![101u8,120,101,99,117,116,97,98,108,101]);
    if !executable_entry(&name,regular,len,raw_mode & 0o7777,id.size,id.mode) {
        return Err("E_RELEASE_TRANSPORT: source metadata changed before archiving".to_string());
    }
    Ok((input,id))
}

/// Preserve the first failure. Only identify the archive after finishing
/// the tar and flushing the same exclusively created output.
pub(crate) fn write_archive<P:Copy,I,T,C,A,F,H>(path:P,
    checked:Result<(I,ExecutableIdentity),String>, create:C, append:A, flush:F, identify:H)
    -> (out:Result<PackedExecutable,String>)
    where C:FnOnce(P,bool)->Result<T,String>,
        A:FnOnce(&T,&I,&'static str,u64,u32)->Result<(),String>,
        F:FnOnce(T)->Result<(),String>, H:FnOnce(P)->Result<(String,u64),String>,
    requires match checked {
        Err(_) => true,
        Ok((input,id)) => create.requires((path,true))
            && forall|f:T| #[trigger] create.ensures((path,true),Ok(f)) ==> (
                append.requires((&f,&input,"executable",id.size,id.mode))
                && (append.ensures((&f,&input,"executable",id.size,id.mode),Ok(())) ==>
                    flush.requires((f,)) && (flush.ensures((f,),Ok(())) ==> identify.requires((path,))))
            ),
    },
    ensures match checked {
        Err(e) => out == Err(e),
        Ok((input,id)) => (out matches Err(e) && create.ensures((path,true),Err(e)))
            || exists|f:T| #[trigger] create.ensures((path,true),Ok(f)) && (
                (out matches Err(e) && append.ensures((&f,&input,"executable",id.size,id.mode),Err(e)))
                || (append.ensures((&f,&input,"executable",id.size,id.mode),Ok(())) && (
                    (out matches Err(e) && flush.ensures((f,),Err(e)))
                    || (flush.ensures((f,),Ok(())) && match out {
                        Err(e) => identify.ensures((path,),Err(e)),
                        Ok(p) => p.executable == id
                            && identify.ensures((path,),Ok((p.archive.sha256,p.archive.size))),
                    })
                ))
            ),
    },
{
    let (input,executable) = checked?;
    let output = create(path,true)?;
    append(&output,&input,"executable",executable.size,executable.mode)?;
    flush(output)?;
    let (sha256,size) = identify(path)?;
    Ok(PackedExecutable { executable, archive:ArchiveIdentity { sha256,size } })
}

/// Inspect the selected file before opening the tar reader. The size in
/// the receipt covers the whole archive, including padding and end markers.
pub(crate) fn check_archive<'a,P:Copy,O,U>(path:P, regular:Result<bool,String>,
    declared:&ArchiveIdentity, expected:&'a ExecutableIdentity, observe:O, unpack:U)
    -> (out:Result<ExecutableIdentity,String>)
    where O:FnOnce(P)->Result<(String,u64),String>,
          U:FnOnce(P,&'a ExecutableIdentity)->Result<(String,u64,u32),String>,
    requires regular == Ok(true) ==> observe.requires((path,)),
        forall|a:(String,u64)| regular == Ok(true) && #[trigger] observe.ensures((path,),Ok(a))
            && a.0@ == declared.sha256@ && a.1 == declared.size ==> unpack.requires((path,expected)),
    ensures match regular {
        Err(e) => out == Err(e),
        Ok(false) => out matches Err(e) && e@ == "E_RELEASE_TRANSPORT: archive is not a regular file"@,
        Ok(true) => (out matches Err(e) && observe.ensures((path,),Err(e)))
            || exists|a:(String,u64)| #[trigger] observe.ensures((path,),Ok(a)) && (
                if a.0@ != declared.sha256@ || a.1 != declared.size {
                    out matches Err(e) && e@ == "E_RELEASE_TRANSPORT: selected executable archive mismatch"@
                } else { match out {
                    Err(e) => unpack.ensures((path,expected),Err(e)),
                    Ok(id) => unpack.ensures((path,expected),Ok((id.sha256,id.size,id.mode))),
                } }),
    },
{
    if !regular? {
        return Err("E_RELEASE_TRANSPORT: archive is not a regular file".to_string());
    }
    let (digest,length) = observe(path)?;
    if !same_content(&digest,length,&declared.sha256,declared.size) {
        return Err("E_RELEASE_TRANSPORT: selected executable archive mismatch".to_string());
    }
    let (sha256,size,mode) = unpack(path,expected)?;
    Ok(ExecutableIdentity { sha256,size,mode })
}

/// The tar name borrows the entry. Finish admission before moving that
/// entry into the stream reader, and keep the mode from its header.
pub(crate) fn copy_admitted<T,C>(entry:T, admitted:Result<(),String>, mode:u32, copy:C)
    -> (out:Result<(String,u64,u32),String>)
    where C:FnOnce(T)->Result<(String,u64),String>,
    requires admitted.is_ok() ==> copy.requires((entry,)),
    ensures match admitted {
        Err(e) => out == Err(e),
        Ok(()) => match out {
            Err(e) => copy.ensures((entry,),Err(e)),
            Ok(bytes) => bytes.2 == mode && copy.ensures((entry,),Ok((bytes.0,bytes.1))),
        },
    },
{
    admitted?;
    let (hash,length) = copy(entry)?;
    Ok((hash,length,mode))
}

pub(crate) open spec fn installed(id:ExecutableIdentity, raw:u32, expected:&ExecutableIdentity) -> bool {
    id.sha256@ == expected.sha256@ && id.size == expected.size && raw & 4095 == expected.mode
}

/// Keep the temporary file private until the stream, permissions and
/// destination have all been checked. Only persist can replace the target.
pub(crate) fn finish_import<'a,T,D,F,S,M,R,P>(read:Result<ExecutableIdentity,String>,
    expected:&ExecutableIdentity, temp:T, destination:D, relative:&'a str,
    flush:F, set:S, mode:M, recheck:R, persist:P) -> (out:Result<ExecutableIdentity,String>)
    where F:FnOnce(&T)->Result<(),String>, S:FnOnce(&T,u32)->Result<(),String>,
        M:FnOnce(&T)->Result<u32,String>, R:FnOnce(&'a str)->Result<(),String>,
        P:FnOnce(T,D)->Result<(),String>,
    requires read.is_ok() ==> flush.requires((&temp,)),
        read.is_ok() && flush.ensures((&temp,),Ok(())) ==> set.requires((&temp,read.unwrap().mode)),
        read matches Ok(id) && flush.ensures((&temp,),Ok(())) && set.ensures((&temp,id.mode),Ok(()))
            ==> mode.requires((&temp,)),
        forall|raw:u32| read matches Ok(id) && flush.ensures((&temp,),Ok(()))
            && set.ensures((&temp,id.mode),Ok(())) && #[trigger] mode.ensures((&temp,),Ok(raw))
            && installed(id,raw,expected) ==> recheck.requires((relative,)),
        forall|raw:u32| read matches Ok(id) && flush.ensures((&temp,),Ok(()))
            && set.ensures((&temp,id.mode),Ok(())) && #[trigger] mode.ensures((&temp,),Ok(raw))
            && installed(id,raw,expected) && recheck.ensures((relative,),Ok(()))
            ==> persist.requires((temp,destination)),
    ensures match read {
        Err(e) => out == Err(e),
        Ok(id) => (out matches Err(e) && flush.ensures((&temp,),Err(e)))
            || (flush.ensures((&temp,),Ok(())) && (
                (out matches Err(e) && set.ensures((&temp,id.mode),Err(e)))
                || (set.ensures((&temp,id.mode),Ok(())) && (
                    (out matches Err(e) && mode.ensures((&temp,),Err(e)))
                    || exists|raw:u32| #[trigger] mode.ensures((&temp,),Ok(raw)) && (
                        if !installed(id,raw,expected) {
                            out matches Err(e) && e@ == "E_RELEASE_TRANSPORT: transported executable identity mismatch"@
                        } else {
                            (out matches Err(e) && recheck.ensures((relative,),Err(e)))
                            || (recheck.ensures((relative,),Ok(())) && match out {
                                Err(e) => persist.ensures((temp,destination),Err(e)),
                                Ok(value) => value == id && persist.ensures((temp,destination),Ok(())),
                            })
                        }
                    )
                ))
            )),
    },
{
    let id = read?;
    flush(&temp)?;
    set(&temp,id.mode)?;
    let actual = mode(&temp)? & 0o7777;
    if !same_executable(&id.sha256,id.size,actual,&expected.sha256,expected.size,expected.mode) {
        return Err("E_RELEASE_TRANSPORT: transported executable identity mismatch".to_string());
    }
    recheck(relative)?;
    persist(temp,destination)?;
    Ok(id)
}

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
// verus-boundary 792bd808707ace58b0fde50994d94a1eff5a0014a1b5549bc4563ed77cf685b0 Supply the observed source, handle metadata, exclusive file creation, tar stream, flush and digest to reopen_source and write_archive.
pub fn pack(root: &Path, relative: &str, archive: &Path) -> Result<PackedExecutable, String> {
    let checked = reopen_source(root, relative, observe, |root, relative| {
        let source = crate::files::no_symlink_parents(root, relative)?;
        let input = File::open(source).map_err(error)?;
        let metadata = input.metadata().map_err(error)?;
        Ok((
            input,
            metadata.is_file(),
            metadata.len(),
            metadata.permissions().mode(),
        ))
    });
    write_archive(
        archive,
        checked,
        |path, exclusive| {
            OpenOptions::new()
                .create_new(exclusive)
                .write(true)
                .open(path)
                .map_err(error)
        },
        |output, mut input, name, size, mode| {
            let mut builder = tar::Builder::new(output);
            let mut header = tar::Header::new_gnu();
            header.set_uid(0);
            header.set_gid(0);
            header.set_mtime(0);
            header.set_entry_type(tar::EntryType::Regular);
            header.set_mode(mode);
            header.set_size(size);
            header.set_cksum();
            builder
                .append_data(&mut header, name, &mut input)
                .map_err(error)?;
            builder.into_inner().map_err(error)?;
            Ok(())
        },
        |mut output| output.flush().map_err(error),
        crate::files::file_identity,
    )
}

/// 先核完整归档，再流式核单一文件，最后原子替换登记的消费路径。
/// 原生 artifact/run/attempt 和 receipt 由上层在调用前核对。
#[cfg(not(verus_keep_ghost))]
// verus-boundary e33df170ba204db1ebee70da7905dc733ef11b8d5208c6954388d337f077813a Provide file metadata, tar fields and streaming IO to the archive and member checks.
fn read_archive(
    archive: &Path,
    expected_archive: &ArchiveIdentity,
    expected: &ExecutableIdentity,
    output: &mut impl Write,
) -> Result<ExecutableIdentity, String> {
    check_archive(
        archive,
        fs::symlink_metadata(archive)
            .map(|m| m.is_file())
            .map_err(error),
        expected_archive,
        expected,
        crate::files::file_identity,
        |path, declared| {
            let mut package = tar::Archive::new(File::open(path).map_err(error)?);
            let mut entries = package.entries().map_err(error)?;
            single_member(
                entries.next().map(|value| value.map_err(error)),
                |entry| {
                    let mode = entry.header().mode().map_err(error)?;
                    let admitted = admit_member(
                        entry.path_bytes().as_ref(),
                        entry.header().entry_type().is_file(),
                        entry.size(),
                        mode,
                        declared.size,
                        declared.mode,
                    );
                    copy_admitted(entry, admitted, mode, |mut member| {
                        crate::files::copy_hashed(&mut member, output)
                    })
                },
                || archive_finished(entries.next()).map_err(error),
                &declared.sha256,
                declared.size,
                declared.mode,
            )
        },
    )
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
// verus-boundary 80e608cfa0fcc815576c88ae6bafe9d640057adc064679895666cb34d49d5e7e Prepare the destination and supply temporary file operations and the path recheck to finish_import.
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
    let read = read_archive(archive, expected_archive, expected, temporary.as_file_mut());
    finish_import(
        read,
        expected,
        temporary,
        destination,
        relative,
        |file| file.as_file().flush().map_err(error),
        |file, mode| {
            file.as_file()
                .set_permissions(fs::Permissions::from_mode(mode))
                .map_err(error)
        },
        |file| {
            file.as_file()
                .metadata()
                .map(|m| m.permissions().mode())
                .map_err(error)
        },
        |path| crate::files::no_symlink_parents(root, path).map(|_| ()),
        |file, target| file.persist(target).map(|_| ()).map_err(error),
    )
}

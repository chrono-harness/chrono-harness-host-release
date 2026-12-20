//! Release stream and executable identities use the original file bytes.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub enum PathIssue<E> { Symlink, Metadata(E) }

/// None represents NotFound, which permits creating an output later.
pub fn check_component<E>(metadata: Result<Option<bool>, E>) -> (out: Result<(), PathIssue<E>>)
    ensures
        out.is_ok() == (metadata == Ok(None) || metadata == Ok(Some(false))),
        (out == Err(PathIssue::Symlink)) == (metadata == Ok(Some(true))),
        forall|e:E| (out == Err(PathIssue::Metadata(e))) == (metadata == Err(e)),
{
    match metadata {
        Ok(Some(true)) => Err(PathIssue::Symlink),
        Err(e) => Err(PathIssue::Metadata(e)),
        _ => Ok(()),
    }
}
pub open spec fn acceptable_at(p: Seq<u8>, i: int) -> bool {
    p[i] != 0 && p[i] != 10 && p[i] != 13 && p[i] != 92
    && !(p[i] == 46 && i + 1 < p.len() && p[i+1] == 46
        && (i == 0 || p[i-1] == 47) && (i+2 == p.len() || p[i+2] == 47))
}

pub fn safe_relative(p: &[u8]) -> (ok: bool)
    ensures ok == (p.len() > 0 && p@[0] != 47
        && !(p@[0] == 46 && (p.len() == 1 || p@[1] == 47))
        && forall|i:int| 0 <= i < p.len() ==> acceptable_at(p@, i)),
{
    if p.len() == 0 || p[0] == 47 || (p[0] == 46 && (p.len() == 1 || p[1] == 47)) {
        return false;
    }
    let mut i = 0;
    while i < p.len()
        invariant i <= p.len(),
            forall|j:int| 0 <= j < i ==> acceptable_at(p@, j),
        decreases p.len() - i,
    {
        let c = p[i];
        if c == 0 || c == 10 || c == 13 || c == 92
            || (c == 46 && i + 1 < p.len() && p[i+1] == 46 && (i == 0 || p[i-1] == 47)
                && (i+2 == p.len() || p[i+2] == 47)) {
            assert(!acceptable_at(p@, i as int));
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) open spec fn hex_digit(value: int) -> int {
    if value < 10 { 48 + value } else { 87 + value }
}

fn digit(value: u8) -> (ascii: u8)
    requires value < 16,
    ensures ascii as int == hex_digit(value as int),
{
    if value < 10 { 48u8 + value } else { 97u8 + (value - 10) }
}

/// Encode the 32 digest bytes in wire order, including leading zeroes.
pub(crate) fn digest_ascii(digest: &[u8; 32]) -> (ascii: [u8; 64])
    ensures forall|i: int| 0 <= i < 32 ==>
        #[trigger] ascii@[2*i] as int == hex_digit(digest@[i] as int / 16)
        && ascii@[2*i+1] as int == hex_digit(digest@[i] as int % 16),
{
    let mut ascii = [0u8; 64];
    let mut i: usize = 0;
    while i < 32
        invariant i <= 32,
            forall|j: int| 0 <= j < i ==>
                #[trigger] ascii@[2*j] as int == hex_digit(digest@[j] as int / 16)
                && ascii@[2*j+1] as int == hex_digit(digest@[j] as int % 16),
        decreases 32 - i,
    {
        let ghost previous = ascii@;
        ascii[2*i] = digit(digest[i] / 16);
        ascii[2*i+1] = digit(digest[i] % 16);
        assert forall|j: int| 0 <= j <= i implies
            #[trigger] ascii@[2*j] as int == hex_digit(digest@[j] as int / 16)
            && ascii@[2*j+1] as int == hex_digit(digest@[j] as int % 16) by {
            if j < i {
                assert(ascii@[2*j] == previous[2*j]);
                assert(ascii@[2*j+1] == previous[2*j+1]);
            }
        }
        i += 1;
    }
    ascii
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 277595aabf8ec7ef3a0116e77ccd3d862b90d5feeee3b9b906e0c711b3e71dab Convert the proven hexadecimal digits to a UTF-8 string.
fn digest_text(digest: [u8; 32]) -> String {
    String::from_utf8(digest_ascii(&digest).to_vec()).expect("lowercase hex is ASCII")
}

#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    io::{Read, Write},
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 96916c8fe014f3194c007f586fc58c48837e889374f5b9ce0ffd5083a8aea69a Compute SHA-256 with the sha2 library.
pub fn sha256(data: &[u8]) -> String {
    digest_text(Sha256::digest(data).into())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 13d9eb4dd222c032aa6b8a954485d3e11c095323189a6eed0bcf9d95305ff9e2 Stream input through the external digest and output writer.
pub fn copy_hashed(mut input: impl Read, mut output: impl Write) -> Result<(String, u64), String> {
    let mut buffer = [0; 65536];
    let mut hash = Sha256::new();
    let mut total = 0u64;
    loop {
        let n = input.read(&mut buffer).map_err(|e| e.to_string())?;
        if n == 0 {
            break;
        }
        output.write_all(&buffer[..n]).map_err(|e| e.to_string())?;
        hash.update(&buffer[..n]);
        total = total.checked_add(n as u64).ok_or("stream size overflow")?;
    }
    Ok((digest_text(hash.finalize().into()), total))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 80a0bb1ea9ab7c8a3c21d196c5904a1f890e4ae831e194d04952f979be112358 Open the file and observe its byte count and digest.
pub fn file_identity(path: &Path) -> Result<(String, u64), String> {
    copy_hashed(
        fs::File::open(path).map_err(|e| e.to_string())?,
        std::io::sink(),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7cf3c36a6be5a53ebd9c8f12c7996a9df642d0bba4cff632a735369ac889b9b0 Resolve the configured program against OS paths.
pub fn resolve_program(
    root: &Path,
    program: &str,
    search: Option<&str>,
) -> Result<PathBuf, String> {
    let root = std::path::absolute(root).map_err(|e| e.to_string())?;
    let error = || format!("executable not found: {program}");
    if program.contains('/') {
        let candidate = root.join(program);
        return candidate.is_file().then_some(candidate).ok_or_else(error);
    }
    let path = search
        .map(std::ffi::OsString::from)
        .or_else(|| std::env::var_os("PATH"))
        .ok_or("PATH is missing")?;
    std::env::split_paths(&path)
        .map(|dir| root.join(dir).join(program))
        .find(|candidate| candidate.is_file())
        .ok_or_else(error)
}
/// Check the runner wire's lexical relative path before using native host filesystem APIs.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8f651f58afcd845dfc473398197a49bfa224e6ecc6ab3909b61bad38aff48276 Map the safe_relative byte verdict to a path diagnostic.
pub fn relative_path(relative: &str) -> Result<(), String> {
    if !safe_relative(relative.as_bytes()) {
        return Err(format!("invalid relative path: {relative:?}"));
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary c95adaf1e053aac6bf8dd7b1c79c503ba87be1f05d5f9f2081fe188d24bd4106 Inspect path components using filesystem symlink metadata.
pub fn no_symlink_parents(root: &Path, relative: &str) -> Result<PathBuf, String> {
    relative_path(relative)?;
    let mut path = root.to_owned();
    for part in Path::new(relative).components() {
        path.push(part);
        let observation = match fs::symlink_metadata(&path) {
            Ok(m) => Ok(Some(m.file_type().is_symlink())),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e),
        };
        match check_component(observation) {
            Err(PathIssue::Symlink) => {
                return Err(format!("symlink path is not allowed: {}", path.display()));
            }
            Ok(()) => {}
            Err(PathIssue::Metadata(e)) => return Err(e.to_string()),
        }
    }
    Ok(path)
}

/// Prepare one release output, accepting only physical directories and regular destinations.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1cdbff31a374c003aeade29b70a4af1439f9014ab4842ea613aa983cd4d533b0 Prepare the destination on disk after the path and symlink checks.
pub fn prepare_publication(root: &Path, relative: &str) -> Result<PathBuf, String> {
    let target = no_symlink_parents(root, relative)?;
    match fs::symlink_metadata(&target) {
        Ok(m) if !m.is_file() => {
            return Err(format!(
                "publication target is not a file: {}",
                target.display()
            ));
        }
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e.to_string()),
        _ => {}
    }
    fs::create_dir_all(target.parent().ok_or("missing publication parent")?)
        .map_err(|e| e.to_string())?;
    no_symlink_parents(root, relative)
}

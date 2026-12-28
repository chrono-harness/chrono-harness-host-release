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
#[verifier::prophetic]
pub open spec fn traversed<S,E,F>(first: S, state: S, count: nat, step: F, path: Seq<S>) -> bool
    where F: Fn(S, usize) -> (S, Result<Option<bool>, E>),
{
    path.len() == count + 1 && path[0] == first && path[count as int] == state
        && forall|i:int| 0 <= i < count ==> (
            #[trigger] step.ensures((path[i],i as usize), (path[i+1], Ok(None)))
            || step.ensures((path[i],i as usize), (path[i+1], Ok(Some(false)))))
}

/// Carry the actual prefix forward. Only successful or missing components
/// admit the next observation. A failure retains its own prefix and cause.
pub(crate) fn walk_components<S, E, F>(initial: S, count: usize, step: F)
    -> (out: Result<S, (S, PathIssue<E>)>)
    where F: Fn(S, usize) -> (S, Result<Option<bool>, E>),
    requires forall|s: S, i: usize| i < count ==> step.requires((s, i)),
    ensures
        out.is_ok() ==> exists|path: Seq<S>| #[trigger] traversed::<S,E,F>(initial, out->Ok_0, count as nat, step, path),
        out.is_err() ==> exists|prev: S, i: usize, path: Seq<S>| i < count
            && #[trigger] traversed::<S,E,F>(initial, prev, i as nat, step, path)
            && step.ensures((prev,i), (out->Err_0.0, match out->Err_0.1 {
                PathIssue::Symlink => Ok(Some(true)),
                PathIssue::Metadata(e) => Err(e),
            })),
{
    let mut state = initial;
    let mut i = 0;
    let ghost mut path = seq![initial];
    while i < count
        invariant i <= count, traversed::<S,E,F>(initial, state, i as nat, step, path),
            forall|s: S, j: usize| j < count ==> step.requires((s, j)),
        decreases count - i,
    {
        let ghost prev = state;
        let (next, observation) = step(state, i);
        match check_component(observation) {
            Err(why) => {
                assert(traversed::<S,E,F>(initial, prev, i as nat, step, path));
                assert(step.ensures((prev, i), (next, match why {
                    PathIssue::Symlink => Ok(Some(true)),
                    PathIssue::Metadata(e) => Err(e),
                })));
                return Err((next, why));
            },
            Ok(()) => {
                proof {
                    let more = path.push(next);
                    assert forall|j:int| 0 <= j <= i implies (
                        #[trigger] step.ensures((more[j],j as usize), (more[j+1], Ok(None)))
                        || step.ensures((more[j],j as usize), (more[j+1], Ok(Some(false))))) by {
                        if j < i {
                            assert(step.ensures((path[j],j as usize), (path[j+1], Ok(None)))
                                || step.ensures((path[j],j as usize), (path[j+1], Ok(Some(false)))));
                        }
                    }
                    path = more;
                }
                state = next;
            },
        }
        i += 1;
    }
    let result: Result<S, (S, PathIssue<E>)> = Ok(state);
    assert(traversed::<S,E,F>(initial, result->Ok_0, count as nat, step, path));
    assert(exists|p: Seq<S>| #[trigger] traversed::<S,E,F>(initial, result->Ok_0, count as nat, step, p));
    result
}

/// Complete the first walk before touching the destination. A missing
/// file or a regular file admits parent creation, but neither authorizes
/// publication until the second walk returns its own checked path.
pub(crate) fn prepare_target<'a,R:Copy,P,W,M,N,A,C,V>(
    root:R, relative:&'a str, walk:W, metadata:M, not_file:N, parent:A, create:C, recheck:V,
) -> (out:Result<P,String>)
    where W:FnOnce(R,&'a str)->Result<P,String>,
        M:FnOnce(&P)->Result<Option<bool>,String>, N:FnOnce(P)->String,
        A:FnOnce(P)->Option<P>, C:FnOnce(P)->Result<(),String>,
        V:FnOnce(R,&'a str)->Result<P,String>,
    requires
        walk.requires((root,relative)),
        forall|p:P| #[trigger] walk.ensures((root,relative),Ok(p)) ==> (
            metadata.requires((&p,))
            && (metadata.ensures((&p,),Ok(Some(false))) ==> not_file.requires((p,)))
            && ((metadata.ensures((&p,),Ok(None)) || metadata.ensures((&p,),Ok(Some(true)))) ==> (
                parent.requires((p,))
                && forall|dir:P| #[trigger] parent.ensures((p,),Some(dir)) ==> (
                    create.requires((dir,))
                    && (create.ensures((dir,),Ok(())) ==> recheck.requires((root,relative)))
                )
            ))
        ),
    ensures
        (out matches Err(e) && walk.ensures((root,relative),Err(e)))
        || exists|p:P| #[trigger] walk.ensures((root,relative),Ok(p)) && (
            (out matches Err(e) && metadata.ensures((&p,),Err(e)))
            || (metadata.ensures((&p,),Ok(Some(false))) && (out matches Err(e) && not_file.ensures((p,),e)))
            || ((metadata.ensures((&p,),Ok(None)) || metadata.ensures((&p,),Ok(Some(true)))) && (
                (parent.ensures((p,),None) && (out matches Err(e) && e@ == "missing publication parent"@))
                || exists|dir:P| #[trigger] parent.ensures((p,),Some(dir)) && (
                    (out matches Err(e) && create.ensures((dir,),Err(e)))
                    || (create.ensures((dir,),Ok(())) && recheck.ensures((root,relative),out))
                )
            ))
        ),
{
    let target = walk(root,relative)?;
    if let Some(false) = metadata(&target)? {
        return Err(not_file(target));
    }
    let Some(dir) = parent(target) else {
        return Err("missing publication parent".to_string());
    };
    create(dir)?;
    recheck(root,relative)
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
// verus-boundary effda15ea8720e94225d31f8374c323bce3fdc004809f5a60aa719b58dd3eaac Supply native component order and symlink metadata to walk_components and render the first path error.
pub fn no_symlink_parents(root: &Path, relative: &str) -> Result<PathBuf, String> {
    relative_path(relative)?;
    let parts = Path::new(relative).components();
    let count = parts.clone().count();
    let result = walk_components(
        (root.to_owned(), parts),
        count,
        |(mut path, mut parts), _| {
            let part = parts
                .next()
                .expect("counted component of an immutable path");
            path.push(part);
            let observation = match fs::symlink_metadata(&path) {
                Ok(m) => Ok(Some(m.file_type().is_symlink())),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
                Err(e) => Err(e),
            };
            ((path, parts), observation)
        },
    );
    match result {
        Ok((path, _)) => Ok(path),
        Err(((path, _), PathIssue::Symlink)) => {
            Err(format!("symlink path is not allowed: {}", path.display()))
        }
        Err((_, PathIssue::Metadata(e))) => Err(e.to_string()),
    }
}

/// Prepare one release output, accepting only physical directories and regular destinations.
#[cfg(not(verus_keep_ghost))]
// verus-boundary b546a90dfbc1fa5fb896f55869b88a635ef5aa7a54d8bb68cb4ce08b13fa7ced Supply both native path walks, file type or NotFound, parent extraction, directory creation and OS diagnostics to prepare_target.
pub fn prepare_publication(root: &Path, relative: &str) -> Result<PathBuf, String> {
    prepare_target(
        root,
        relative,
        no_symlink_parents,
        |target| match fs::symlink_metadata(target) {
            Ok(m) => Ok(Some(m.is_file())),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e.to_string()),
        },
        |target| format!("publication target is not a file: {}", target.display()),
        |mut target| target.pop().then_some(target),
        |parent| fs::create_dir_all(parent).map_err(|e| e.to_string()),
        no_symlink_parents,
    )
}

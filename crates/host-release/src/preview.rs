//! 自动预发布按固定落地检查及两端登记选择构建和验证。
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::{
    delivery,
    receipt::{Content, Field, bound_source},
    roadmap, same_text, workflow_identity as identity,
};
#[cfg(not(verus_keep_ghost))]
use crate::identity;
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::{
    delivery,
    receipt::{Content, Field, bound_source},
    roadmap, same_text,
};
use vstd::hash_map::StringHashMap;
use vstd::slice::slice_subrange;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub(crate) open spec fn producer_at(body: Seq<u8>, i: int) -> bool {
    0 <= i < body.len() && (i == 0 || body[i-1] == 10)
        && identity::segment(body, i, "Release run: ".spec_bytes())
}

/// Match str::lines: only an LF terminates a line, and only a CR before
/// that LF is stripped. A final bare CR is part of the field.
pub(crate) open spec fn producer_text(body: Seq<u8>, start: int, end: int) -> Seq<u8> {
    body.subrange(start, if end < body.len() && end > start && body[end-1] == 13 {
        end-1
    } else { end })
}

pub(crate) type Producer<'a> = Result<Option<(&'a [u8], &'a [u8])>, &'static str>;

pub(crate) open spec fn parsed_producer(line: Seq<u8>, repo: Seq<u8>, out: Producer) -> bool {
    let host = "Release run: https://github.com/".spec_bytes();
    let path = "/actions/runs/".spec_bytes();
    let sep = "/attempts/".spec_bytes();
    let prefix = identity::segment(line,0,host) && identity::segment(line,host.len() as int,repo)
        && identity::segment(line,(host.len()+repo.len()) as int,path);
    let tail = line.skip((host.len()+repo.len()+path.len()) as int);
    match out {
        Err(e) => e@ == "invalid preview producer link"@
            && (!prefix || forall|i:int| !roadmap::marker_at(tail,sep,i)),
        Ok(None) => false,
        Ok(Some((run,attempt))) => prefix && roadmap::first_at(tail,sep,run.len() as int)
            && run@ == tail.take(run.len() as int)
            && attempt@ == tail.skip((run.len()+sep.len()) as int),
    }
}

/// Keep both fields verbatim. Canonical positive numbers are checked later
/// by the shared promotion reader, after it loads the fixed snapshot.
fn producer_fields<'a>(line: &'a [u8], repo: &[u8]) -> (out: Producer<'a>)
    ensures parsed_producer(line@,repo@,out),
{
    let host = "Release run: https://github.com/".as_bytes();
    let path = "/actions/runs/".as_bytes();
    let sep = "/attempts/".as_bytes();
    let invalid = "invalid preview producer link";
    let length = line.len();
    if !identity::matches_at(line,0,host)
        || !identity::matches_at(line,host.len(),repo)
        || !identity::matches_at(line,host.len()+repo.len(),path) {
        return Err(invalid);
    }
    let start = host.len()+repo.len()+path.len();
    let tail = slice_subrange(line,start,length);
    proof { reveal_strlit("/attempts/"); }
    let Some(i) = roadmap::first_marker(tail,sep) else { return Err(invalid); };
    assert(roadmap::first_at(tail@,sep@,i as int));
    let run = slice_subrange(tail,0,i);
    let attempt = slice_subrange(tail,i+sep.len(),tail.len());
    Ok(Some((run,attempt)))
}

/// Count markers before parsing. Even a malformed first link cannot mask
/// a second marker. No line table or copy of the release body is needed.
pub(crate) fn producer_link<'a>(body: &'a [u8], repo: &[u8]) -> (out: Producer<'a>)
    ensures
        (out == Ok(None) && forall|i:int| !producer_at(body@,i))
        || (out == Err("ambiguous preview producer link") && exists|i:int,j:int|
            i < j && producer_at(body@,i) && producer_at(body@,j))
        || (exists|i:int,end:int| producer_at(body@,i)
            && (forall|j:int| producer_at(body@,j) ==> j == i)
            && i <= end <= body.len() && (end == body.len() || body@[end] == 10)
            && (forall|j:int| i <= j < end ==> body@[j] != 10)
            && parsed_producer(#[trigger] producer_text(body@,i,end),repo@,out)),
{
    let mut found: Option<usize> = None;
    let mut i = 0;
    while i < body.len()
        invariant i <= body.len(),
            found matches Some(k) ==> k < i,
            forall|j:int| 0 <= j < i ==> (#[trigger] producer_at(body@,j) <==> found == Some(j as usize)),
        decreases body.len()-i,
    {
        if (i == 0 || body[i-1] == 10) && identity::matches_at(body,i,"Release run: ".as_bytes()) {
            assert(producer_at(body@,i as int));
            if let Some(k) = found {
                assert(producer_at(body@,k as int));
                return Err("ambiguous preview producer link");
            }
            found = Some(i);
        }
        i += 1;
    }
    let Some(start) = found else { return Ok(None); };
    assert(producer_at(body@,start as int));
    assert forall|j:int| #[trigger] producer_at(body@,j) implies j == start by {};
    let mut end = start;
    while end < body.len() && body[end] != 10
        invariant start <= end <= body.len(),
            forall|j:int| start <= j < end ==> body@[j] != 10,
        decreases body.len()-end,
    { end += 1; }
    let stop = if end < body.len() && end > start && body[end-1] == 13 { end-1 } else { end };
    let line = slice_subrange(body,start,stop);
    assert(line@ == producer_text(body@,start as int,end as int));
    producer_fields(line,repo)
}

/// Compare the actual workflow files, including length and trailing bytes.
/// A failed read must not be reported as a content mismatch.
#[verifier::prophetic]
pub(crate) open spec fn workflow_reads<'a,H:FnOnce(&'a str,&'a str)->Result<Vec<u8>,String>,
    S:FnOnce(&'a str)->Result<Vec<u8>,String>>(at:H, fixed:S, head:&'a str, path:&'a str,
    out:Result<&'a str,String>) -> bool {
    (out matches Err(e) && at.ensures((head,path),Err(e))) ||
    exists|a:Vec<u8>| #[trigger] at.ensures((head,path),Ok(a)) && (
        (out matches Err(e) && fixed.ensures((path,),Err(e))) ||
        exists|b:Vec<u8>| #[trigger] fixed.ensures((path,),Ok(b)) &&
            if a@ == b@ { out == Ok(head) }
            else { out is Err && (out->Err_0)@ == "previous workflow differs from the released source"@ })
}

/// An earlier collector can supply a later successful publication. Only
/// compare files after verifying the publishing run and its branch.
pub(crate) fn retained_workflow<'a,V,H,S>(selected:u64, published:Option<u64>, head:Option<&'a str>,
    branch:Option<&str>, expected:&str, source:&str, path:&'a str, verify:V, at:H, fixed:S)
    -> (out:Result<&'a str,String>)
    where V:FnOnce(u64)->Result<(),String>, H:FnOnce(&'a str,&'a str)->Result<Vec<u8>,String>,
        S:FnOnce(&'a str)->Result<Vec<u8>,String>,
    requires
        published is Some && published.unwrap() >= selected ==> verify.requires((published.unwrap(),)),
        published is Some && published.unwrap() >= selected && verify.ensures((published.unwrap(),),Ok(()))
            && head is Some && delivery::text_pair((branch,expected)) && head.unwrap()@ != source@
            ==> at.requires((head.unwrap(),path)),
        forall|a:Vec<u8>| published is Some && published.unwrap() >= selected
            && verify.ensures((published.unwrap(),),Ok(())) && head is Some
            && delivery::text_pair((branch,expected)) && head.unwrap()@ != source@
            && #[trigger] at.ensures((head.unwrap(),path),Ok(a)) ==> fixed.requires((path,)),
    ensures
        if published is None || published.unwrap() < selected {
            out is Err && (out->Err_0)@ == "previous package attempt exceeds published run"@
        } else {
            (out matches Err(e) && verify.ensures((published.unwrap(),),Err(e))) ||
            (verify.ensures((published.unwrap(),),Ok(())) && match head {
                None => out is Err && (out->Err_0)@ == "missing workflow head"@,
                Some(h) => if !delivery::text_pair((branch,expected)) {
                    out is Err && (out->Err_0)@ == "previous workflow differs from the released source"@
                } else if h@ == source@ { out == Ok(h) }
                else { workflow_reads(at,fixed,h,path,out) },
            })
        },
{
    let n = match published {
        Some(n) if n >= selected => n,
        _ => return Err("previous package attempt exceeds published run".to_string()),
    };
    let checked = verify(n);
    assert(verify.ensures((n,),checked));
    checked?;
    let Some(h) = head else { return Err("missing workflow head".to_string()); };
    let mismatch = "previous workflow differs from the released source";
    if !delivery::text_fields(&[(branch,expected)]) {
        return Err(mismatch.to_string());
    }
    if !same_text(h,source) {
        let first = at(h,path);
        assert(at.ensures((h,path),first));
        let a = first?;
        assert(at.ensures((h,path),Ok(a)));
        let second = fixed(path);
        assert(fixed.ensures((path,),second));
        let b = second?;
        assert(fixed.ensures((path,),Ok(b)));
        if a.len() != b.len() || !identity::matches_at(&a,0,&b) {
            return Err(mismatch.to_string());
        }
        assert(a@ =~= b@);
    }
    Ok(h)
}

/// Map the collector's architecture to the native frontend only after the
/// package suffix matches. Darwin names aarch64 as arm64 on the host.
pub(crate) fn retained_platform<'a>(system: Option<&'a str>, arch: Option<&'a str>, platform: &str)
    -> (out: Option<(&'a str,&'a str)>)
    ensures out == match (system,arch) {
        (Some(s),Some(a)) =>
            if s@ == "Linux"@ && platform@ == "linux-"@ + a@ { Some((s,a)) }
            else if s@ == "Darwin"@ && platform@ == "macos-"@ + a@ {
                Some((s, if a@ == "aarch64"@ { "arm64" } else { a }))
            } else { None },
        _ => None,
    },
{
    let (Some(s),Some(a)) = (system,arch) else { return None; };
    let linux = same_text(s,"Linux");
    let mut expected = if linux { "linux-".to_string() }
        else if same_text(s,"Darwin") { "macos-".to_string() }
        else { return None; };
    expected.push_str(a);
    if !same_text(platform,expected.as_str()) { return None; }
    if !linux && same_text(a,"aarch64") { Some((s,"arm64")) }
    else { Some((s,a)) }
}

/// The public API carries a qualified digest. Keep the original JSON size
/// comparison, including its type, instead of converting numbers to strings.
pub(crate) fn retained_public<T: Field>(state: Option<&str>, size: &T, expected: &T,
    digest: Option<&str>, hash: &str) -> (ok: bool)
    ensures ok == (delivery::text_pair((state,"uploaded")) && size.equals(expected)
        && (digest matches Some(value) && value@ == "sha256:"@ + hash@)),
{
    if !delivery::text_fields(&[(state,"uploaded")]) || !size.agrees(expected) { return false; }
    let mut qualified = "sha256:".to_string();
    qualified.push_str(hash);
    delivery::text_fields(&[(digest,qualified.as_str())])
}

/// Both lists preserve the decoder's order. Only the public name is indexed;
/// the package key is a logical tool ID, not the name of a published file.
pub(crate) struct PublicAsset<'a,T> {
    pub name: Option<&'a str>,
    pub state: Option<&'a str>,
    pub size: &'a T,
    pub digest: Option<&'a str>,
}

pub(crate) struct PackagedAsset<'a,T> {
    pub path: Option<&'a str>,
    pub size: &'a T,
    pub hash: Option<&'a str>,
}

/// Every prior row owns its slot. Every slot names exactly that row.
pub(crate) open spec fn indexed<T>(rows: Seq<PublicAsset<T>>, n:int,
    slots:Map<Seq<char>,usize>) -> bool
{
    &&& 0 <= n <= rows.len()
    &&& forall|j:int| 0 <= j < n ==> (#[trigger] rows[j].name matches Some(name)
        && slots.contains_key(name@) && slots[name@] == j)
    &&& forall|k:Seq<char>| #[trigger] slots.contains_key(k) ==> slots[k] < n
        && (rows[slots[k] as int].name matches Some(name) && name@ == k)
}

pub(crate) open spec fn first_bad_name<T>(rows:Seq<PublicAsset<T>>, error:Seq<char>) -> bool {
    exists|i:int,slots:Map<Seq<char>,usize>| i < rows.len() && #[trigger] indexed(rows,i,slots)
        && match rows[i].name {
            None => error == "missing public asset name"@,
            Some(name) => slots.contains_key(name@) && error == "duplicate public asset"@,
        }
}

pub(crate) fn public_index<T>(rows:&[PublicAsset<T>])
    -> (out:Result<StringHashMap<usize>, &'static str>)
    ensures match out {
        Ok(slots) => slots.well_formed() && indexed(rows@,rows.len() as int,slots@),
        Err(e) => first_bad_name(rows@,e@),
    },
{
    let mut slots = StringHashMap::new();
    let mut i = 0usize;
    while i < rows.len()
        invariant slots.well_formed(), indexed(rows@,i as int,slots@),
        decreases rows.len() - i,
    {
        let Some(name) = rows[i].name else { return Err("missing public asset name"); };
        let ghost prior = slots@;
        if slots.insert(name.to_string(),i).is_some() {
            assert(indexed(rows@,i as int,prior));
            return Err("duplicate public asset");
        }
        assert(!prior.contains_key(name@));
        assert(indexed(rows@,i+1,slots@));
        i += 1;
    }
    Ok(slots)
}

pub(crate) open spec fn matches_asset<T:Field>(a:&PublicAsset<T>, b:&PackagedAsset<T>,
    hash:&str) -> bool
{
    delivery::text_pair((a.state,"uploaded")) && a.size.equals(b.size)
        && (a.digest matches Some(d) && d@ == "sha256:"@ + hash@)
}

pub(crate) open spec fn asset_result<T:Field>(rows:Seq<PublicAsset<T>>, slots:Map<Seq<char>,usize>,
    file:&PackagedAsset<T>, out:Result<(),String>) -> bool
{
    match file.path {
        None => out matches Err(e) && e@ == "missing released file name"@,
        Some(name) => if !slots.contains_key(name@) {
            out matches Err(e) && e@ == "missing public asset: "@ + name@
        } else {
            match file.hash {
                None => out matches Err(e) && e@ == "missing packaged asset digest"@,
                Some(hash) => if matches_asset(&rows[slots[name@] as int],file,hash) {
                    out == Ok(())
                } else {
                    out matches Err(e) && e@ == "public asset differs from previous collector: "@ + name@
                }
            }
        }
    }
}

pub(crate) fn check_asset<T:Field>(rows:&[PublicAsset<T>], slots:&StringHashMap<usize>,
    file:&PackagedAsset<T>) -> (out:Result<(),String>)
    requires slots.well_formed(), indexed(rows@,rows.len() as int,slots@),
    ensures asset_result(rows@,slots@,file,out),
{
    let Some(name) = file.path else { return Err("missing released file name".to_string()); };
    let Some(i) = slots.get(name) else {
        let mut msg = "missing public asset: ".to_string();
        msg.push_str(name);
        return Err(msg);
    };
    let Some(hash) = file.hash else { return Err("missing packaged asset digest".to_string()); };
    let public = &rows[*i];
    if !retained_public(public.state,public.size,file.size,public.digest,hash) {
        let mut msg = "public asset differs from previous collector: ".to_string();
        msg.push_str(name);
        return Err(msg);
    }
    Ok(())
}

pub(crate) open spec fn package_result<T:Field>(rows:Seq<PublicAsset<T>>,
    slots:Map<Seq<char>,usize>, package:Option<&[PackagedAsset<T>]>, out:Result<(),String>) -> bool
{
    match package {
        None => out matches Err(e) && e@ == "missing previous package assets"@,
        Some(files) => match out {
            Ok(()) => forall|i:usize| i < files.len()
                ==> #[trigger] asset_result(rows,slots,&files[i as int],Ok(())),
            Err(e) => exists|i:usize| i < files.len()
                && #[trigger] asset_result(rows,slots,&files[i as int],Err(e))
                && forall|j:usize| j < i ==> #[trigger] asset_result(rows,slots,&files[j as int],Ok(())),
        },
    }
}

/// The entire public index must be valid before the first package lookup.
pub(crate) fn verify_assets<T:Field>(release:Option<&[PublicAsset<T>]>, package:Option<&[PackagedAsset<T>]>)
    -> (out:Result<(),String>)
    ensures match release {
        None => out matches Err(e) && e@ == "missing published assets"@,
        Some(rows) => (out matches Err(e) && first_bad_name(rows@,e@))
            || exists|slots:Map<Seq<char>,usize>| #[trigger] indexed(rows@,rows.len() as int,slots)
                && package_result(rows@,slots,package,out),
    },
{
    let Some(rows) = release else { return Err("missing published assets".to_string()); };
    let slots = match public_index(rows) {
        Err(e) => return Err(e.to_string()),
        Ok(map) => map,
    };
    let Some(files) = package else { return Err("missing previous package assets".to_string()); };
    let check = |_:usize, file:&PackagedAsset<T>| -> (result:Result<(),String>)
        ensures asset_result(rows@,slots@,file,result),
        { check_asset(rows,&slots,file) };
    let result = super::check_rows(files,check);
    proof {
        if result is Err {
            let e = result->Err_0;
            let i = choose|i:usize| i < files.len()
                && #[trigger] check.ensures((i,&files[i as int]),Err(e))
                && forall|j:usize| j < i ==> #[trigger] check.ensures((j,&files[j as int]),Ok(()));
            assert(asset_result(rows@,slots@,&files[i as int],Err(e)));
            assert forall|j:usize| j < i implies #[trigger] asset_result(rows@,slots@,&files[j as int],Ok(())) by {
                assert(check.ensures((j,&files[j as int]),Ok(())));
            }
        } else {
            assert forall|j:usize| j < files.len() implies #[trigger] asset_result(rows@,slots@,&files[j as int],Ok(())) by {
                assert(check.ensures((j,&files[j as int]),Ok(())));
            }
        }
        assert(package_result(rows@,slots@,package,result));
    }
    result
}

/// Compare the original field values, keeping absent or ill-typed values
/// under the same decoder semantics as the receipt reader.
pub(crate) fn retained_fields<T: Field>(pairs: &[(&T,&T)]) -> (ok: bool)
    ensures ok == (forall|i:int| 0 <= i < pairs.len() ==>
        #[trigger] pairs@[i].0.equals(pairs@[i].1)),
{
    let mut i = 0;
    while i < pairs.len()
        invariant i <= pairs.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] pairs@[j].0.equals(pairs@[j].1),
        decreases pairs.len() - i,
    {
        if !pairs[i].0.agrees(pairs[i].1) { return false; }
        i += 1;
    }
    true
}

pub(crate) enum ReceiptError { Inherited, Declared }

pub(crate) fn retained_receipt(inherited: Option<&str>, path: Option<&str>,
    digest: Option<&str>, actual: &str) -> (out: Result<(),ReceiptError>)
    ensures out == if inherited matches Some(pin) && pin@ != actual@ {
            Err(ReceiptError::Inherited)
        } else if delivery::text_pair((path,"receipt.json")) && delivery::text_pair((digest,actual)) {
            Ok(())
        } else { Err(ReceiptError::Declared) },
{
    if let Some(pin) = inherited {
        if !same_text(pin,actual) { return Err(ReceiptError::Inherited); }
    }
    if !delivery::text_fields(&[(path,"receipt.json"),(digest,actual)]) {
        return Err(ReceiptError::Declared);
    }
    Ok(())
}

/// Each requested job contributes its own verified origin. Other units
/// neither change the source cache nor supply any evidence.
#[verifier::prophetic]
pub(crate) open spec fn origin_prefix<'a,C,T,V,F>(rows: Seq<(&'a str,&'a T)>,
    required: Set<Seq<char>>, read:F, path:Seq<C>, n:int, values:Seq<(&'a str,V)>) -> bool
    where F: Fn(C,&'a str,&'a T)->Result<(C,V),String>,
    decreases n,
{
    if n <= 0 { n == 0 && values.len() == 0 }
    else {
        let row = rows[n-1];
        if required.contains(row.0@) {
            values.len() > 0 && values.last().0 == row.0
                && read.ensures((path[n-1],row.0,row.1),Ok((path[n],values.last().1)))
                && origin_prefix(rows,required,read,path.drop_last(),n-1,values.drop_last())
        } else {
            path[n] == path[n-1] && origin_prefix(rows,required,read,path.drop_last(),n-1,values)
        }
    }
}

pub(crate) fn read_origins<'a,C,T,V,N:Names,F>(initial:C, rows:&[(&'a str,&'a T)],
    required:&N, read:F) -> (out:Result<Vec<(&'a str,V)>,String>)
    where F: Fn(C,&'a str,&'a T)->Result<(C,V),String>,
    requires forall|c:C,i:int| 0 <= i < rows.len() && required.keys().contains(rows@[i].0@)
        ==> #[trigger] read.requires((c,rows@[i].0,rows@[i].1)),
    ensures match out {
        Ok(values) => exists|path:Seq<C>| path.len() == rows.len()+1 && path[0] == initial
            && #[trigger] origin_prefix(rows@,required.keys(),read,path,rows.len() as int,values@),
        Err(e) => exists|path:Seq<C>,i:int,values:Seq<(&'a str,V)>|
            0 <= i < rows.len() && path.len() == i+1 && path[0] == initial
            && #[trigger] origin_prefix(rows@,required.keys(),read,path,i,values)
            && required.keys().contains(rows@[i].0@)
            && read.ensures((path[i],rows@[i].0,rows@[i].1),Err(e)),
    },
{
    let mut cache = initial;
    let ghost mut path = seq![initial];
    let mut values:Vec<(&'a str,V)> = Vec::new();
    let mut i = 0usize;
    while i < rows.len()
        invariant i <= rows.len(), path.len() == i+1, path[0] == initial, path[i as int] == cache,
            origin_prefix(rows@,required.keys(),read,path,i as int,values@),
            forall|c:C,j:int| 0 <= j < rows.len() && required.keys().contains(rows@[j].0@)
                ==> #[trigger] read.requires((c,rows@[j].0,rows@[j].1)),
        decreases rows.len() - i,
    {
        let (job,unit) = rows[i];
        let ghost before = cache;
        let ghost prior = values@;
        if required.has(job) {
            let result = read(cache,job,unit);
            assert(read.ensures((before,job,unit),result));
            let (next,value) = match result {
                Err(e) => {
                    assert(read.ensures((path[i as int],job,unit),Err(e)));
                    assert(origin_prefix(rows@,required.keys(),read,path,i as int,values@));
                    return Err(e);
                },
                Ok(pair) => pair,
            };
            assert(read.ensures((before,job,unit),Ok((next,value))));
            cache = next;
            values.push((job,value));
            assert(values@.drop_last() =~= prior);
            assert(values@.last() == (job,value));
        }
        proof {
            let next = path.push(cache);
            assert(next.drop_last() =~= path);
            assert(origin_prefix(rows@,required.keys(),read,next,i+1,values@));
            path = next;
        }
        i += 1;
    }
    let result:Result<Vec<(&'a str,V)>,String> = Ok(values);
    assert(origin_prefix(rows@,required.keys(),read,path,rows.len() as int,result->Ok_0@));
    result
}

pub fn requires_build(platform: bool, current_changed: bool, previous_changed: bool,
    same_contract: bool) -> (required: bool)
    ensures !required == (platform && !current_changed && !previous_changed && same_contract),
{ !platform || current_changed || previous_changed || !same_contract }

pub fn retained_asset(receipt: bool, selection: bool, identity: bool, bytes: bool) -> (ok: bool)
    ensures ok == (receipt && selection && identity && bytes),
{ receipt && selection && identity && bytes }

/// Only query metadata for the platform frontend, at the producer's revision.
pub(crate) fn original_frontend<'a,T,F>(declared:&str, platform:&str,
    commit:&'a str, tree:&'a str, seconds:u64, validate:F) -> (out:Result<T,String>)
    where F:FnOnce(Option<(&'a str,&'a str)>,u64)->Result<T,String>,
    requires declared@ == platform@ ==> validate.requires((Some((commit,tree)),seconds)),
    ensures if declared@ != platform@ {
        out matches Err(e) && e@ == "previous unit consumed another platform frontend"@
    } else { validate.ensures((Some((commit,tree)),seconds),out) },
{
    if !same_text(declared,platform) {
        return Err("previous unit consumed another platform frontend".to_string());
    }
    validate(Some((commit,tree)),seconds)
}

/// Keep the collector's usage, the producer's identity and the packaged
/// content separate. Content is (sha256, size, mode), without the path.
pub(crate) struct OriginalMember<'a,T> {
    pub receipt: Option<&'a str>,
    pub selection: &'a T,
    pub selected: T,
    pub identity: &'a T,
    pub expected: &'a T,
    pub original: Content<'a,T>,
    pub packaged: Content<'a,T>,
}

pub(crate) open spec fn matches_member<T:Field>(m:OriginalMember<T>, actual:&str) -> bool {
    delivery::text_pair((m.receipt,actual)) && m.selection.equals(&m.selected)
        && m.identity.equals(m.expected) && m.original.0.equals(m.packaged.0)
        && m.original.1.equals(m.packaged.1) && m.original.2.equals(m.packaged.2)
}

/// After read_at, check both pins before inspecting a named member or
/// checking consumption. Only deliver the receipt digest for this unit.
pub(crate) fn accept_original<'a,T:Field+'a,V,A,C>(job:&str, inherited:Option<&str>,
    path:Option<&str>, digest:Option<&str>, actual:&'a str, verified:&'a V,
    asset:Option<&'a str>, inspect:A, consume:C) -> (out:Result<&'a str,String>)
    where A:FnOnce(&'a V,&'a str)->OriginalMember<'a,T>, C:FnOnce(&'a V)->Result<(),String>,
    requires
        (inherited matches Some(pin) ==> pin@ == actual@)
            && delivery::text_pair((path,"receipt.json")) && delivery::text_pair((digest,actual))
            ==> match asset {
                Some(name) => inspect.requires((verified,name)),
                None => consume.requires((verified,)),
            },
    ensures
        if inherited matches Some(pin) && pin@ != actual@ {
            out matches Err(e) && e@ == "retained receipt differs from its original collector"@
        } else if !delivery::text_pair((path,"receipt.json")) || !delivery::text_pair((digest,actual)) {
            out matches Err(e) && e@ == "original receipt disagrees with previous collector: "@ + job@
        } else {
            match asset {
                Some(name) => exists|m:OriginalMember<'a,T>| #[trigger] inspect.ensures((verified,name),m)
                    && (if matches_member(m,actual) { out == Ok(actual) } else {
                        out matches Err(e) && e@ == "previous platform member differs from its producer: "@ + name@
                    }),
                None => match out {
                    Ok(value) => value == actual && consume.ensures((verified,),Ok(())),
                    Err(e) => consume.ensures((verified,),Err(e)),
                },
            }
        },
{
    match retained_receipt(inherited,path,digest,actual) {
        Err(ReceiptError::Inherited) => {
            return Err("retained receipt differs from its original collector".to_string());
        },
        Err(ReceiptError::Declared) => {
            let mut message = "original receipt disagrees with previous collector: ".to_string();
            message.push_str(job);
            return Err(message);
        },
        Ok(()) => (),
    }
    if let Some(name) = asset {
        let m = inspect(verified,name);
        assert(inspect.ensures((verified,name),m));
        let ok = retained_asset(
            delivery::text_fields(&[(m.receipt,actual)]),
            m.selection.agrees(&m.selected),
            m.identity.agrees(m.expected),
            m.original.0.agrees(m.packaged.0) && m.original.1.agrees(m.packaged.1)
                && m.original.2.agrees(m.packaged.2),
        );
        assert(ok == matches_member(m,actual));
        if !ok {
            let mut message = "previous platform member differs from its producer: ".to_string();
            message.push_str(name);
            return Err(message);
        }
    } else {
        let result = consume(verified);
        assert(consume.ensures((verified,),result));
        result?;
    }
    Ok(actual)
}

pub fn inherited_origin(selected: bool, preview: bool, job: bool, run: bool) -> (valid: bool)
    ensures valid == (selected && preview && job && run),
{ selected && preview && job && run }

/// Keep the release, collector and receipt pin together (S). The key used
/// to load the producer recipe comes from this same retained record.
pub(crate) struct OriginPin<'a,S> {
    pub source: S,
    pub selected: bool,
    pub channel: &'a identity::Channel,
    pub job: &'a str,
    pub run: &'a str,
    pub commit: &'a str,
    pub tree: &'a str,
}

pub(crate) struct OriginalContext<C> {
    pub value: C,
    pub identity: bool,
    pub commit: bool,
    pub tree: bool,
    pub system: bool,
    pub machine: bool,
}

pub(crate) open spec fn pinned<S>(pin:OriginPin<S>, parent:&str, run:&str) -> bool {
    pin.selected && *pin.channel is Preview && pin.job@ == parent@ && pin.run@ == run@
}

pub(crate) open spec fn bound<C>(row:OriginalContext<C>) -> bool {
    row.identity && row.commit && row.tree && row.system && row.machine
}

/// Check the selected job before touching the filesystem. A direct unit
/// uses the package inputs unchanged. An inherited unit needs its own
/// context, then the recipe at the original commit and tree.
pub(crate) fn unit_source<'a,S,C,R,D,P,H,L>(
    job:&str, selected:&str, run:&str, parent:&str, direct:(S,C,R),
    inherited:Option<OriginPin<'a,S>>, path:P, read:H, load:L)
    -> (out:Result<(D,S,C,R),String>)
    where P:FnOnce()->Result<D,String>, H:FnOnce(&D,&S)->Result<OriginalContext<C>,String>,
          L:FnOnce(&'a str,&'a str)->Result<R,String>,
    requires
        selected@ == job@ ==> path.requires(()),
        forall|d:D,p:OriginPin<'a,S>| selected@ == job@ && path.ensures((),Ok(d))
            && inherited == Some(p) && pinned(p,parent,run)
            ==> #[trigger] read.requires((&d,&p.source)),
        forall|d:D,p:OriginPin<'a,S>,x:OriginalContext<C>| selected@ == job@ && path.ensures((),Ok(d))
            && inherited == Some(p) && pinned(p,parent,run)
            && #[trigger] read.ensures((&d,&p.source),Ok(x)) && bound(x)
            ==> load.requires((p.commit,p.tree)),
    ensures
        if selected@ != job@ {
            out matches Err(e) && e@ == "previous unit selected another job: "@ + job@
        } else {
            (out matches Err(e) && path.ensures((),Err(e))) ||
            exists|d:D| #[trigger] path.ensures((),Ok(d)) && match inherited {
                None => out == Ok((d,direct.0,direct.1,direct.2)),
                Some(p) => if !pinned(p,parent,run) {
                    out matches Err(e) && e@ == "previous collector retained a different original"@
                } else {
                    (out matches Err(e) && read.ensures((&d,&p.source),Err(e))) ||
                    exists|x:OriginalContext<C>| #[trigger] read.ensures((&d,&p.source),Ok(x)) && (
                        if !bound(x) {
                            out matches Err(e) && e@ == "retained producer source or platform differs"@
                        } else {
                            (out matches Err(e) && load.ensures((p.commit,p.tree),Err(e))) ||
                            exists|r:R| #[trigger] load.ensures((p.commit,p.tree),Ok(r))
                                && out == Ok((d,p.source,x.value,r))
                        })
                },
            }
        },
{
    if !same_text(selected,job) {
        let mut message = "previous unit selected another job: ".to_string();
        message.push_str(job);
        return Err(message);
    }
    let result = path();
    assert(path.ensures((),result));
    let d = result?;
    assert(path.ensures((),Ok(d)));
    let Some(p) = inherited else { return Ok((d,direct.0,direct.1,direct.2)); };
    if !inherited_origin(p.selected, matches!(p.channel,identity::Channel::Preview),
        same_text(p.job,parent),same_text(p.run,run)) {
        return Err("previous collector retained a different original".to_string());
    }
    let context = read(&d,&p.source);
    assert(read.ensures((&d,&p.source),context));
    let x = context?;
    assert(read.ensures((&d,&p.source),Ok(x)));
    if !bound_source(x.identity,x.commit,x.tree) || !x.system || !x.machine {
        return Err("retained producer source or platform differs".to_string());
    }
    let recipe = load(p.commit,p.tree);
    assert(load.ensures((p.commit,p.tree),recipe));
    let r = recipe?;
    assert(load.ensures((p.commit,p.tree),Ok(r)));
    Ok((d,p.source,x.value,r))
}

/// A recovered receipt is pinned by its bytes AND its decoded identity.
/// Require exactly the four GitHub lineage keys, just as whole-object
/// equality did. The artifact ID belongs to the selection, not the lineage.
pub(crate) struct RestoredLineage<'a> {
    pub fields: Option<usize>,
    pub kind: Option<&'a str>,
    pub job: Option<&'a str>,
    pub run: Option<&'a str>,
    pub attempt: Option<&'a str>,
}

pub(crate) fn restored_receipt<T:Field>(actual:&str, pin:&str,
    unit:(&T,&T), release:(&T,&T), row:RestoredLineage, job:&str, run:&str, attempt:&str)
    -> (out:Result<(),String>)
    ensures if actual@ == pin@ && unit.0.equals(unit.1) && release.0.equals(release.1)
        && row.fields == Some(4) && delivery::text_pair((row.kind,"github"))
        && delivery::text_pair((row.job,job)) && delivery::text_pair((row.run,run))
        && delivery::text_pair((row.attempt,attempt)) {
        out == Ok(())
    } else { out matches Err(e) && e@ == "restored original differs from the validated preview decision"@ },
{
    if same_text(actual,pin) && unit.0.agrees(unit.1) && release.0.agrees(release.1)
        && row.fields == Some(4) && delivery::text_fields(&[
            (row.kind,"github"), (row.job,job), (row.run,run), (row.attempt,attempt),
        ]) {
        Ok(())
    } else { Err("restored original differs from the validated preview decision".to_string()) }
}

pub(crate) struct RestoredMember<'a,T> {
    pub identity: &'a T,
    pub path: Option<&'a str>,
    pub destination: &'a str,
}

/// Import only a build member at the current plan's destination. Decoding
/// precedes resolving the packaged file, and only a completed copy yields
/// the selected name and the original identity for the consumption record.
pub(crate) fn restore_member<'a,T:'a,E,P,I,D,L,C>(
    asset:Option<&'a str>, suffix:&str, inspect:I, decode:D, locate:L, copy:C,
) -> (out:Result<(&'a str,&'a T),String>)
    where I:FnOnce(&'a str)->RestoredMember<'a,T>, D:FnOnce(&'a T)->Result<E,String>,
        L:FnOnce(String)->Result<P,String>, C:FnOnce(P,&'a str,E)->Result<(),String>,
    requires
        asset matches Some(a) ==> inspect.requires((a,)),
        forall|a:&'a str,m:RestoredMember<'a,T>| asset == Some(a)
            && #[trigger] inspect.ensures((a,),m) && delivery::text_pair((m.path,m.destination))
            ==> decode.requires((m.identity,)),
        forall|a:&'a str,m:RestoredMember<'a,T>,e:E,file:String| asset == Some(a)
            && #[trigger] inspect.ensures((a,),m) && delivery::text_pair((m.path,m.destination))
            && #[trigger] decode.ensures((m.identity,),Ok(e)) && file@ == a@ + "-"@ + suffix@
            ==> #[trigger] locate.requires((file,)),
        forall|a:&'a str,m:RestoredMember<'a,T>,e:E,file:String,p:P| asset == Some(a)
            && #[trigger] inspect.ensures((a,),m) && delivery::text_pair((m.path,m.destination))
            && #[trigger] decode.ensures((m.identity,),Ok(e)) && file@ == a@ + "-"@ + suffix@
            && #[trigger] locate.ensures((file,),Ok(p)) ==> copy.requires((p,m.destination,e)),
    ensures match asset {
        None => out matches Err(e) && e@ == "expected a restored executable"@,
        Some(a) => exists|m:RestoredMember<'a,T>| #[trigger] inspect.ensures((a,),m) && (
            if !delivery::text_pair((m.path,m.destination)) {
                out matches Err(e) && e@ == "restored member path differs from current release plan"@
            } else {
                (out matches Err(e) && decode.ensures((m.identity,),Err(e))) ||
                exists|e:E,file:String| #[trigger] decode.ensures((m.identity,),Ok(e))
                    && #[trigger] file@ == a@ + "-"@ + suffix@ && (
                        (out matches Err(err) && locate.ensures((file,),Err(err))) ||
                        exists|p:P| #[trigger] locate.ensures((file,),Ok(p)) && match out {
                            Err(err) => copy.ensures((p,m.destination,e),Err(err)),
                            Ok(pair) => copy.ensures((p,m.destination,e),Ok(()))
                                && pair == (a,m.identity),
                        })
            }),
    },
{
    let Some(name) = asset else { return Err("expected a restored executable".to_string()); };
    let m = inspect(name);
    assert(inspect.ensures((name,),m));
    if !delivery::text_fields(&[(m.path,m.destination)]) {
        return Err("restored member path differs from current release plan".to_string());
    }
    let parsed = decode(m.identity);
    assert(decode.ensures((m.identity,),parsed));
    let expected = parsed?;
    let mut file = name.to_string();
    file.push_str("-");
    file.push_str(suffix);
    let ghost key = file;
    let found = locate(file);
    assert(locate.ensures((key,),found));
    let path = found?;
    let copied = copy(path,m.destination,expected);
    assert(copy.ensures((path,m.destination,expected),copied));
    copied?;
    Ok((name,m.identity))
}

/// Project the decoded needs in map order. A local call still rejects a
/// non-object. Only a GitHub skip may trigger a frontend or filesystem read.
pub(crate) type Need<'a> = (&'a str,Option<&'a str>);

pub(crate) fn recovery_rows<'a>(github:bool, rows:Option<&'a [Need<'a>]>)
    -> (out:Result<Option<&'a [Need<'a>]>, &'static str>)
    ensures out == match rows {
        None => Err("invalid release needs"),
        Some(r) => if github && exists|i:int| 0 <= i < r.len()
            && delivery::text_pair((r[i].1,"skipped")) { Ok(Some(r)) } else { Ok(None) },
    },
{
    let r = rows.ok_or("invalid release needs")?;
    let mut i = 0;
    while i < r.len()
        invariant rows == Some(r), i <= r.len(),
            forall|j:int| 0 <= j < i ==> !delivery::text_pair((r[j].1,"skipped")),
        decreases r.len()-i,
    {
        if delivery::text_fields(&[(r[i].1,"skipped")]) {
            assert(delivery::text_pair((r[i as int].1,"skipped")));
            return Ok(if needs_recovery(github,true) { Some(r) } else { None });
        }
        i += 1;
    }
    Ok(None)
}

/// The recipe has an exact frontend for every platform. Recover using the
/// first matching platform in registration order, before dependency binding.
pub(crate) fn recovery_consumer<'a>(job:&str, bindings:&[(&'a str,&str,&'a str)])
    -> (out:Result<(&'a str,&'a str), &'static str>)
    ensures match out {
        Ok(pair) => exists|i:int| 0 <= i < bindings.len() && bindings[i].1@ == job@
            && pair == (bindings[i].0,bindings[i].2)
            && forall|j:int| 0 <= j < i ==> bindings[j].1@ != job@,
        Err(e) => e == "unregistered recovery consumer"
            && forall|i:int| 0 <= i < bindings.len() ==> bindings[i].1@ != job@,
    },
{
    let mut i = 0;
    while i < bindings.len()
        invariant i <= bindings.len(),
            forall|j:int| 0 <= j < i ==> bindings[j].1@ != job@,
        decreases bindings.len()-i,
    {
        let (platform,bound,frontend) = bindings[i];
        if same_text(bound,job) {
            assert(bindings[i as int].1@ == job@);
            return Ok((platform,frontend));
        }
        i += 1;
    }
    Err("unregistered recovery consumer")
}

/// Strip only the collection prefix. Hash and decode the same read, with
/// neither operation allowed to mask a path or I/O error.
pub(crate) fn landing_original<'a,T,R,H,D>(path:&'a str, expected:&str, read:R, hash:H, decode:D)
    -> (out:Result<T,String>)
    where R:FnOnce(&'a str,usize)->Result<Vec<u8>,String>,
        H:FnOnce(&Vec<u8>)->String, D:FnOnce(&Vec<u8>)->Result<T,String>,
    requires
        identity::segment(path.spec_bytes(),0,".chrono-harness/state/".spec_bytes())
            ==> read.requires((path,".chrono-harness/state/".spec_bytes().len() as usize)),
        forall|bytes:Vec<u8>| identity::segment(path.spec_bytes(),0,".chrono-harness/state/".spec_bytes())
            && #[trigger] read.ensures((path,".chrono-harness/state/".spec_bytes().len() as usize),Ok(bytes))
            ==> hash.requires((&bytes,)),
        forall|bytes:Vec<u8>,digest:String| identity::segment(path.spec_bytes(),0,".chrono-harness/state/".spec_bytes())
            && #[trigger] read.ensures((path,".chrono-harness/state/".spec_bytes().len() as usize),Ok(bytes))
            && #[trigger] hash.ensures((&bytes,),digest) && digest@ == expected@
            ==> decode.requires((&bytes,)),
    ensures
        if !identity::segment(path.spec_bytes(),0,".chrono-harness/state/".spec_bytes()) {
            out matches Err(e) && e@ == "landing original outside collection state"@
        } else {
            let offset = ".chrono-harness/state/".spec_bytes().len() as usize;
            (out matches Err(e) && read.ensures((path,offset),Err(e))) ||
            exists|bytes:Vec<u8>,digest:String| #[trigger] read.ensures((path,offset),Ok(bytes))
                && #[trigger] hash.ensures((&bytes,),digest)
                && if digest@ != expected@ {
                    out matches Err(e) && e@ == "landing original digest differs: "@ + path@
                } else { decode.ensures((&bytes,),out) }
        },
{
    let prefix = ".chrono-harness/state/".as_bytes();
    if !identity::matches_at(path.as_bytes(),0,prefix) {
        return Err("landing original outside collection state".to_string());
    }
    let result = read(path,prefix.len());
    assert(read.ensures((path,prefix.len()),result));
    let bytes = result?;
    let digest = hash(&bytes);
    assert(hash.ensures((&bytes,),digest));
    if !same_text(digest.as_str(),expected) {
        let mut error = "landing original digest differs: ".to_string();
        error.push_str(path);
        return Err(error);
    }
    decode(&bytes)
}

/// Select the frontend with the actual run and attempt before opening the
/// package. A successful return carries the very bytes whose digest matched.
pub(crate) fn pinned_plan<'a,'b,P,B,S,C,R>(platform:&'a str, frontend:&'a str,
    run:&'a str, attempt:&'a str, select:S, package:C, read:R) -> (out:Result<B,String>)
    where S:FnOnce(&'a str,&'a str,&'a str)->Result<Option<&'b str>,String>,
        C:FnOnce(&'a str)->Result<Option<P>,String>, R:FnOnce(P)->Result<(String,B),String>,
    requires select.requires((frontend,run,attempt)),
        forall|pin:&'b str| #[trigger] select.ensures((frontend,run,attempt),Ok(Some(pin)))
            ==> package.requires((platform,)),
        forall|p:P,pin:&'b str| #[trigger] select.ensures((frontend,run,attempt),Ok(Some(pin)))
            && #[trigger] package.ensures((platform,),Ok(Some(p))) ==> read.requires((p,)),
    ensures
        (out matches Err(e) && select.ensures((frontend,run,attempt),Err(e))) ||
        (select.ensures((frontend,run,attempt),Ok(None)) && (out matches Err(e)
            && e@ == "missing frontend selection digest"@)) ||
        exists|pin:&'b str| #[trigger] select.ensures((frontend,run,attempt),Ok(Some(pin))) && (
            (out matches Err(e) && package.ensures((platform,),Err(e))) ||
            (package.ensures((platform,),Ok(None)) && (out matches Err(e)
                && e@ == "unregistered recovery platform"@)) ||
            exists|p:P| #[trigger] package.ensures((platform,),Ok(Some(p))) && (
                (out matches Err(e) && read.ensures((p,),Err(e))) ||
                exists|digest:String,bytes:B| #[trigger] read.ensures((p,),Ok((digest,bytes)))
                    && if digest@ == pin@ { out == Ok(bytes) }
                        else { out matches Err(e) && e@ == "preview decision differs from selected frontend"@ })),
{
    let chosen = select(frontend,run,attempt);
    assert(select.ensures((frontend,run,attempt),chosen));
    let Some(pin) = chosen? else { return Err("missing frontend selection digest".to_string()); };
    let found = package(platform);
    assert(package.ensures((platform,),found));
    let Some(p) = found? else { return Err("unregistered recovery platform".to_string()); };
    let loaded = read(p);
    assert(read.ensures((p,),loaded));
    let (digest,bytes) = loaded?;
    if !same_text(digest.as_str(),pin) {
        return Err("preview decision differs from selected frontend".to_string());
    }
    Ok(bytes)
}

/// Membership is by job key, irrespective of result. The later receipt
/// selector must still reject a retained job with non-skipped outputs.
pub(crate) open spec fn in_needs(rows:Seq<Need>,job:Seq<char>) -> bool {
    exists|i:int| 0 <= i < rows.len() && #[trigger] rows[i].0@ == job
}

fn need_index(rows:&[Need]) -> (keys:StringHashMap<()>)
    ensures keys.well_formed(), forall|k:Seq<char>| #[trigger] keys@.contains_key(k)
        <==> in_needs(rows@,k),
{
    let mut keys = StringHashMap::new();
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), keys.well_formed(),
            forall|j:int| 0 <= j < i ==> keys@.contains_key(#[trigger] rows@[j].0@),
            forall|k:Seq<char>| #[trigger] keys@.contains_key(k)
                ==> exists|j:int| 0 <= j < i && #[trigger] rows@[j].0@ == k,
        decreases rows.len()-i,
    {
        let name = rows[i].0;
        keys.insert(name.to_string(),());
        assert(rows@[i as int].0@ == name@);
        i += 1;
    }
    keys
}

/// Pop pairs from the end. The adapter reconstitutes a map,
/// so its input order can be reversed to avoid cloning the origin records.
pub(crate) open spec fn scoped_origins<O>(rows:Seq<Need>, all:Seq<(String,O)>)
    -> Seq<(String,O)>
    decreases all.len(),
{
    if all.len() == 0 { Seq::empty() }
    else {
        let tail = scoped_origins(rows,all.drop_last());
        if in_needs(rows,all.last().0@) { seq![all.last()] + tail } else { tail }
    }
}

fn retain_needs<O>(rows:&[Need], mut all:Vec<(String,O)>) -> (out:Vec<(String,O)>)
    ensures out@ == scoped_origins(rows@,all@),
{
    let keys = need_index(rows);
    let ghost initial = all@;
    let mut kept = Vec::new();
    while all.len() > 0
        invariant keys.well_formed(),
            forall|k:Seq<char>| #[trigger] keys@.contains_key(k) <==> in_needs(rows@,k),
            kept@ + scoped_origins(rows@,all@) == scoped_origins(rows@,initial),
        decreases all.len(),
    {
        let ghost before = all@;
        let ghost prior = kept@;
        let pair = all.pop().unwrap();
        assert(all@ =~= before.drop_last());
        assert(pair == before.last());
        if keys.get(pair.0.as_str()).is_some() {
            assert(in_needs(rows@,pair.0@));
            kept.push(pair);
            assert(kept@ =~= prior + seq![pair]);
        }
        assert(kept@ + scoped_origins(rows@,all@) =~= prior + scoped_origins(rows@,before));
    }
    assert(kept@ =~= scoped_origins(rows@,initial));
    kept
}

pub(crate) struct PlanHeader<'a,T> {
    pub schema: Option<&'a str>,
    pub platform: Option<&'a str>,
    pub current: &'a T,
    pub channel: Option<&'a str>,
}

pub(crate) open spec fn applies<T:Field>(h:PlanHeader<T>, platform:&str, release:&T) -> bool {
    delivery::text_pair((h.schema,"chrono-release-preview-plan/v1"))
        && delivery::text_pair((h.platform,platform))
        && h.current.equals(release) && delivery::text_pair((h.channel,"preview"))
}

/// Decode all origins (including unrelated ones) before checking the clock.
/// A bad origin wins over a missing start, but cannot mask a stale plan.
pub(crate) fn recovery_plan<T:Field,O,F>(rows:&[Need], platform:&str, release:&T,
    h:PlanHeader<T>, decode:F, start:Option<u64>) -> (out:Result<(Vec<(String,O)>,u64),String>)
    where F:FnOnce()->Result<Vec<(String,O)>,String>,
    requires applies(h,platform,release) ==> decode.requires(()),
    ensures if !applies(h,platform,release) {
        out matches Err(e) && e@ == "preview decision does not apply to this execution"@
    } else {
        (out matches Err(e) && decode.ensures((),Err(e))) ||
        exists|pairs:Vec<(String,O)>| #[trigger] decode.ensures((),Ok(pairs)) &&
            match start {
                Some(ns) if ns > 0 => out matches Ok((v,s)) && s == ns
                    && v@ == scoped_origins(rows@,pairs@),
                _ => out matches Err(e) && e@ == "missing original recovery start"@,
            }
    },
{
    if !delivery::text_fields(&[(h.schema,"chrono-release-preview-plan/v1"),(h.platform,platform)])
        || !h.current.agrees(release) || !delivery::text_fields(&[(h.channel,"preview")]) {
        return Err("preview decision does not apply to this execution".to_string());
    }
    let result = decode();
    assert(decode.ensures((),result));
    let origins = retain_needs(rows,result?);
    match start {
        Some(ns) if ns > 0 => Ok((origins,ns)),
        _ => Err("missing original recovery start".to_string()),
    }
}

pub fn needs_recovery(github: bool, skipped: bool) -> (needed: bool)
    ensures needed == (github && skipped),
{ github && skipped }

pub fn unaffected(selected_count: usize, files_only: bool) -> (ok: bool)
    ensures ok == (selected_count == 0 && files_only),
{ selected_count == 0 && files_only }

pub fn public_preview(draft: Option<bool>, preview: Option<bool>, tag: bool, target: bool) -> (ok: bool)
    ensures ok == (draft == Some(false) && preview == Some(true) && tag && target),
{ draft == Some(false) && preview == Some(true) && tag && target }

pub fn matching_predecessor(preview: bool, source: &str, base: &str) -> (matches: bool)
    ensures matches == (preview && source@ == base@),
{
    preview && same_text(source, base)
}

/// Observe strings and the project array in the original decoded registry.
pub(crate) trait SnapshotText {
    spec fn text_at(&self, key: Seq<char>) -> Option<&str>;

    fn text(&self, key: &str) -> (out: Option<&str>)
        ensures out == self.text_at(key@);
}

pub(crate) trait SnapshotProjects {
    type Row: SnapshotText;

    spec fn project_rows(&self) -> Option<&[Self::Row]>;

    fn projects(&self) -> (out: Option<&[Self::Row]>)
        ensures out == self.project_rows();
}

/// Each successful prefix extends the same table. A row with a manifest
/// must supply its id even when the manifest was already seen.
pub(crate) open spec fn manifest_prefix<R:SnapshotText>(rows:Seq<R>, n:int)
    -> Result<Map<Seq<char>,Seq<char>>,Seq<char>>
    decreases n,
{
    if n <= 0 || n > rows.len() { Ok(Map::empty()) }
    else {
        match manifest_prefix(rows,n-1) {
            Err(e) => Err(e),
            Ok(owners) => match rows[n-1].text_at("manifest"@) {
                None => Ok(owners),
                Some(manifest) => match rows[n-1].text_at("id"@) {
                    None => Err("missing release project id"@),
                    Some(id) => if owners.contains_key(manifest@) {
                        Err("ambiguous manifest owner: "@ + manifest@)
                    } else { Ok(owners.insert(manifest@,"project:"@ + id@)) },
                },
            },
        }
    }
}

proof fn manifest_prefix_error<R:SnapshotText>(rows:Seq<R>, first:int, end:int, error:Seq<char>)
    requires 0 <= first <= end <= rows.len(), manifest_prefix(rows,first) == Err(error),
    ensures manifest_prefix(rows,end) == Err(error),
    decreases end-first,
{
    if first < end {
        manifest_prefix_error(rows,first,end-1,error);
        assert(manifest_prefix(rows,end) == Err(error));
    }
}

pub(crate) open spec fn manifest_values(model:Map<Seq<char>,Seq<char>>,
    table:Map<Seq<char>,String>) -> bool
{
    &&& table.dom() =~= model.dom()
    &&& forall|key:Seq<char>| #[trigger] table.contains_key(key) ==> table[key]@ == model[key]
}

fn manifest_owners<R:SnapshotText>(rows:&[R]) -> (out:Result<StringHashMap<String>,String>)
    ensures match manifest_prefix(rows@,rows.len() as int) {
        Err(e) => out matches Err(error) && error@ == e,
        Ok(model) => out matches Ok(owners) && owners.well_formed()
            && manifest_values(model,owners@),
    },
{
    let mut owners = StringHashMap::<String>::new();
    let mut i = 0usize;
    while i < rows.len()
        invariant i <= rows.len(), owners.well_formed(),
            manifest_prefix(rows@,i as int) matches Ok(model) && manifest_values(model,owners@),
        decreases rows.len()-i,
    {
        let row = &rows[i];
        let ghost model = manifest_prefix(rows@,i as int)->Ok_0;
        let ghost before = owners@;
        if let Some(manifest) = row.text("manifest") {
            let Some(id) = row.text("id") else {
                let error = "missing release project id".to_string();
                assert(manifest_prefix(rows@,i+1) == Err(error@));
                proof { manifest_prefix_error(rows@,i+1,rows.len() as int,error@); }
                return Err(error);
            };
            let mut owner = "project:".to_string();
            owner.push_str(id);
            if owners.insert(manifest.to_string(),owner).is_some() {
                assert(before.contains_key(manifest@));
                assert(model.contains_key(manifest@));
                let mut error = "ambiguous manifest owner: ".to_string();
                error.push_str(manifest);
                assert(manifest_prefix(rows@,i+1) == Err(error@));
                proof { manifest_prefix_error(rows@,i+1,rows.len() as int,error@); }
                return Err(error);
            }
            assert(!before.contains_key(manifest@));
            assert(!model.contains_key(manifest@));
            proof {
                let after = model.insert(manifest@,"project:"@ + id@);
                assert(manifest_prefix(rows@,i+1) == Ok(after));
                assert(owners@.dom() =~= after.dom());
                assert forall|key:Seq<char>| #[trigger] owners@.contains_key(key)
                    implies owners@[key]@ == after[key] by {
                    if key != manifest@ {
                        assert(before.contains_key(key));
                    }
                }
                assert(manifest_values(after,owners@));
            }
        } else {
            assert(manifest_prefix(rows@,i+1) == Ok(model));
        }
        i += 1;
    }
    Ok(owners)
}

pub(crate) open spec fn snapshot_manifest_model<P:SnapshotProjects>(projects:&P)
    -> Result<Map<Seq<char>,Seq<char>>,Seq<char>>
{
    match projects.project_rows() {
        None => Err("missing release projects"@),
        Some(rows) => manifest_prefix(rows@,rows.len() as int),
    }
}

pub(crate) type SnapshotInputs<T,W> = (StringHashMap<String>,T,W);

/// A validated registry supplies the exact test-owner query. A successful
/// query admits the configured workflow read, then its exact named file.
pub(crate) fn snapshot_inputs<'a,P,C,T,W,O,F,G>(projects:&'a P, seconds:u64,
    config_path:&'a str, test_owners:O, read_config:F, read_workflow:G)
    -> (out:Result<SnapshotInputs<T,W>,String>)
    where P:SnapshotProjects, C:SnapshotText,
        O:FnOnce(&'a P,u64)->Result<T,String>, F:FnOnce(&'a str)->Result<C,String>,
        G:FnOnce(&str)->Result<W,String>,
    requires
        snapshot_manifest_model(projects) is Ok ==> test_owners.requires((projects,seconds)),
        forall|targets:T| snapshot_manifest_model(projects) is Ok
            && #[trigger] test_owners.ensures((projects,seconds),Ok(targets))
            ==> read_config.requires((config_path,)),
        forall|targets:T,config:C| snapshot_manifest_model(projects) is Ok
            && #[trigger] test_owners.ensures((projects,seconds),Ok(targets))
            && #[trigger] read_config.ensures((config_path,),Ok(config))
            ==> match config.text_at("workflow_path"@) {
                None => true,
                Some(path) => read_workflow.requires((path,)),
            },
    ensures match snapshot_manifest_model(projects) {
        Err(e) => out matches Err(error) && error@ == e,
        Ok(model) => (out matches Err(e) && test_owners.ensures((projects,seconds),Err(e)))
            || exists|targets:T| #[trigger] test_owners.ensures((projects,seconds),Ok(targets)) && (
                (out matches Err(e) && read_config.ensures((config_path,),Err(e)))
                || exists|config:C| #[trigger] read_config.ensures((config_path,),Ok(config))
                    && match config.text_at("workflow_path"@) {
                        None => out matches Err(e) && e@ == "missing registered workflow path"@,
                        Some(path) => match out {
                            Err(e) => read_workflow.ensures((path,),Err(e)),
                            Ok((owners,bound,workflow)) => owners.well_formed()
                                && manifest_values(model,owners@) && bound == targets
                                && read_workflow.ensures((path,),Ok(workflow)),
                        },
                    }
            ),
    },
{
    let Some(rows) = projects.projects() else {
        return Err("missing release projects".to_string());
    };
    let owners = manifest_owners(rows)?;
    let targets = test_owners(projects,seconds);
    assert(test_owners.ensures((projects,seconds),targets));
    let targets = targets?;
    let config = read_config(config_path);
    assert(read_config.ensures((config_path,),config));
    let config = config?;
    let Some(path) = config.text("workflow_path") else {
        return Err("missing registered workflow path".to_string());
    };
    let workflow = read_workflow(path);
    assert(read_workflow.ensures((path,),workflow));
    Ok((owners,targets,workflow?))
}

/// The adapter supplies ordered sets of unit IDs and registered job names.
pub(crate) trait Names {
    spec fn keys(&self) -> Set<Seq<char>>;

    fn include(&mut self, key: &str) -> (fresh: bool)
        ensures
            fresh == !old(self).keys().contains(key@),
            final(self).keys() == old(self).keys().insert(key@);

    fn has(&self, key: &str) -> (found: bool)
        ensures found == self.keys().contains(key@);

    fn is_empty(&self) -> (empty: bool)
        ensures empty == (self.keys() == Set::<Seq<char>>::empty());
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize))]
pub(crate) struct Plan<N> {
    pub required: N,
    pub needs_original: N,
}

/// Observe the profile's original operations array and its individual strings.
pub(crate) trait FrontendProfile: SnapshotText {
    type Row;

    spec fn operation_rows(&self) -> Option<&[Self::Row]>;
    spec fn operation_name<'a>(&self, row:&'a Self::Row) -> Option<&'a str>;

    fn operations(&self) -> (out:Option<&[Self::Row]>)
        ensures out == self.operation_rows();
    fn operation<'a>(&self, row:&'a Self::Row) -> (out:Option<&'a str>)
        ensures out == self.operation_name(row);
}

/// The registration view supplies each exact group and the owner of each row.
pub(crate) trait FrontendRegistry {
    type Method;

    spec fn group_at(&self, name:Seq<char>) -> Option<&[Self::Method]>;
    spec fn owner_at<'a>(&self, method:&'a Self::Method) -> &'a str;

    fn group(&self, name:&str) -> (out:Option<&[Self::Method]>)
        ensures out == self.group_at(name@);
    fn owner<'a>(&self, method:&'a Self::Method) -> (out:&'a str)
        ensures out == self.owner_at(method);
}

pub(crate) open spec fn frontend_prefix<'a,P:FrontendProfile,M:FrontendRegistry>(
    profile:&P, registry:&'a M, rows:Seq<P::Row>, n:int)
    -> Result<Seq<&'a M::Method>,Seq<char>>
    decreases n,
{
    if n <= 0 || n > rows.len() { Ok(Seq::empty()) }
    else { match frontend_prefix(profile,registry,rows,n-1) {
        Err(e) => Err(e),
        Ok(ops) => match profile.operation_name(&rows[n-1]) {
            None => Err("invalid frontend operation"@),
            Some(name) => match registry.group_at(name@) {
                Some(group) if group.len() == 1 => Ok(ops.push(&group[0])),
                _ => Err("missing or ambiguous frontend operation"@),
            },
        },
    } }
}

proof fn frontend_prefix_error<P:FrontendProfile,M:FrontendRegistry>(
    profile:&P, registry:&M, rows:Seq<P::Row>, first:int, end:int, error:Seq<char>)
    requires 0 <= first <= end <= rows.len(),
        frontend_prefix(profile,registry,rows,first) == Err(error),
    ensures frontend_prefix(profile,registry,rows,end) == Err(error),
    decreases end-first,
{
    if first < end {
        frontend_prefix_error(profile,registry,rows,first,end-1,error);
        assert(frontend_prefix(profile,registry,rows,end) == Err(error));
    }
}

pub(crate) open spec fn frontend_choices<'a,P:FrontendProfile,M:FrontendRegistry>(
    profile:&P, registry:&'a M) -> Result<Seq<&'a M::Method>,Seq<char>>
{
    match profile.operation_rows() {
        None => Err("missing frontend operations"@),
        Some(rows) => frontend_prefix(profile,registry,rows@,rows.len() as int),
    }
}

pub(crate) open spec fn frontend_owner_keys<M:FrontendRegistry>(
    registry:&M, ops:Seq<&M::Method>) -> Set<Seq<char>>
    decreases ops.len(),
{
    if ops.len() == 0 { Set::empty() }
    else {
        frontend_owner_keys(registry,ops.drop_last()).insert(registry.owner_at(ops.last())@)
    }
}

/// Select only the names declared by the profile. Repeated names keep
/// their positions in the operation list and contribute one set member.
pub(crate) fn select_frontend<'a,P:FrontendProfile,M:FrontendRegistry,S:Names>(
    profile:&P, registry:&'a M, mut owners:S)
    -> (out:Result<(Vec<&'a M::Method>,S),String>)
    requires owners.keys() =~= Set::empty(),
    ensures match frontend_choices(profile,registry) {
        Err(e) => out matches Err(error) && error@ == e,
        Ok(ops) => out matches Ok((bound,owners)) && bound@ == ops
            && owners.keys() == frontend_owner_keys(registry,ops),
    },
{
    let Some(rows) = profile.operations() else {
        return Err("missing frontend operations".to_string());
    };
    let mut operations = Vec::new();
    let mut i = 0usize;
    while i < rows.len()
        invariant i <= rows.len(), operations.len() == i,
            profile.operation_rows() == Some(rows),
            frontend_prefix(profile,registry,rows@,i as int) == Ok(operations@),
            owners.keys() == frontend_owner_keys(registry,operations@),
        decreases rows.len()-i,
    {
        let Some(name) = profile.operation(&rows[i]) else {
            let error = "invalid frontend operation".to_string();
            assert(frontend_prefix(profile,registry,rows@,i+1) == Err(error@));
            proof { frontend_prefix_error(profile,registry,rows@,i+1,rows.len() as int,error@); }
            return Err(error);
        };
        let group = registry.group(name);
        let group = match group {
            Some(group) if group.len() == 1 => group,
            _ => {
                let error = "missing or ambiguous frontend operation".to_string();
                assert(frontend_prefix(profile,registry,rows@,i+1) == Err(error@));
                proof { frontend_prefix_error(profile,registry,rows@,i+1,rows.len() as int,error@); }
                return Err(error);
            },
        };
        let method = &group[0];
        let owner = registry.owner(method);
        let ghost before = operations@;
        owners.include(owner);
        operations.push(method);
        assert(operations@ =~= before.push(method));
        assert(frontend_prefix(profile,registry,rows@,i+1) == Ok(operations@));
        assert(operations@.drop_last() =~= before);
        assert(frontend_owner_keys(registry,operations@)
            == frontend_owner_keys(registry,before).insert(owner@));
        i += 1;
    }
    Ok((operations,owners))
}

pub(crate) open spec fn frontend_paths<P:SnapshotText>(profile:&P)
    -> Result<(&str,&str),Seq<char>>
{
    match profile.text_at("tool_bindings_registry"@) {
        None => Err("missing frontend toolchain registry"@),
        Some(bindings) => match profile.text_at("projects"@) {
            None => Err("missing frontend project registry"@),
            Some(projects) => Ok((projects,bindings)),
        },
    }
}

/// Read the profile and registry, query the original registration, then
/// select methods before reading the bindings used by the contract.
pub(crate) fn snapshot_frontend<P,M,S,T,R,Q,K>(path:&str, seconds:u64, owners:S,
    read:R, register:Q, pack:K) -> (out:Result<(T,S),String>)
    where P:FrontendProfile, M:FrontendRegistry, S:Names,
        R:Fn(&str)->Result<P,String>, Q:FnOnce(&P,u64)->Result<M,String>,
        K:FnOnce(&P,&P,&[&M::Method])->T,
    requires
        owners.keys() =~= Set::empty(),
        read.requires((path,)),
        forall|profile:P| #[trigger] read.ensures((path,),Ok(profile))
            && frontend_paths(&profile) is Ok
            ==> read.requires(((frontend_paths(&profile)->Ok_0).0,)),
        forall|profile:P,projects:P| #[trigger] read.ensures((path,),Ok(profile))
            && frontend_paths(&profile) is Ok
            && #[trigger] read.ensures(((frontend_paths(&profile)->Ok_0).0,),Ok(projects))
            ==> register.requires((&projects,seconds)),
        forall|profile:P,projects:P,methods:M| #[trigger] read.ensures((path,),Ok(profile))
            && frontend_paths(&profile) is Ok
            && #[trigger] read.ensures(((frontend_paths(&profile)->Ok_0).0,),Ok(projects))
            && #[trigger] register.ensures((&projects,seconds),Ok(methods))
            && frontend_choices(&profile,&methods) is Ok
            ==> read.requires(((frontend_paths(&profile)->Ok_0).1,)),
        forall|profile:P,projects:P,methods:M,bound:P,ops:&[&M::Method]|
            #[trigger] read.ensures((path,),Ok(profile))
            && frontend_paths(&profile) is Ok
            && #[trigger] read.ensures(((frontend_paths(&profile)->Ok_0).0,),Ok(projects))
            && #[trigger] register.ensures((&projects,seconds),Ok(methods))
            && #[trigger] read.ensures(((frontend_paths(&profile)->Ok_0).1,),Ok(bound))
            && frontend_choices(&profile,&methods) == Ok(ops@)
            ==> #[trigger] pack.requires((&profile,&bound,ops)),
    ensures
        (out matches Err(e) && read.ensures((path,),Err(e)))
        || exists|profile:P| #[trigger] read.ensures((path,),Ok(profile))
            && match frontend_paths(&profile) {
                Err(e) => out matches Err(error) && error@ == e,
                Ok((registry,bindings)) =>
                    (out matches Err(e) && read.ensures((registry,),Err(e)))
                    || exists|projects:P| #[trigger] read.ensures((registry,),Ok(projects)) && (
                        (out matches Err(e) && register.ensures((&projects,seconds),Err(e)))
                        || exists|methods:M| #[trigger] register.ensures((&projects,seconds),Ok(methods))
                            && match frontend_choices(&profile,&methods) {
                                Err(e) => out matches Err(error) && error@ == e,
                                Ok(ops) => (out matches Err(e) && read.ensures((bindings,),Err(e)))
                                    || exists|bound:P,selected:&[&M::Method]|
                                        out is Ok
                                        && #[trigger] read.ensures((bindings,),Ok(bound))
                                        && selected@ == ops
                                        && #[trigger] pack.ensures((&profile,&bound,selected),(out->Ok_0).0)
                                        && (out->Ok_0).1.keys() == frontend_owner_keys(&methods,ops),
                            }
                    ),
            },
{
    let profile_result = read(path);
    assert(read.ensures((path,),profile_result));
    let profile = profile_result?;
    assert(read.ensures((path,),Ok(profile)));
    let Some(bindings) = profile.text("tool_bindings_registry") else {
        return Err("missing frontend toolchain registry".to_string());
    };
    let Some(registry) = profile.text("projects") else {
        return Err("missing frontend project registry".to_string());
    };
    let projects_result = read(registry);
    assert(read.ensures((registry,),projects_result));
    let projects = projects_result?;
    assert(read.ensures((registry,),Ok(projects)));
    let methods_result = register(&projects,seconds);
    assert(register.ensures((&projects,seconds),methods_result));
    let methods = methods_result?;
    assert(register.ensures((&projects,seconds),Ok(methods)));
    let (operations,owners) = select_frontend(&profile,&methods,owners)?;
    let bindings_result = read(bindings);
    assert(read.ensures((bindings,),bindings_result));
    let bound = bindings_result?;
    assert(read.ensures((bindings,),Ok(bound)));
    let ops = operations.as_slice();
    let packed = pack(&profile,&bound,ops);
    assert(pack.ensures((&profile,&bound,ops),packed));
    assert(frontend_paths(&profile) == Ok((registry,bindings)));
    assert(frontend_choices(&profile,&methods) == Ok(ops@));
    let out = Ok((packed,owners));
    let ghost chosen = ops@;
    assert((out->Ok_0).1.keys() == frontend_owner_keys(&methods,chosen));
    assert(pack.ensures((&profile,&bound,ops),(out->Ok_0).0));
    assert(exists|data:P,selected:&[&M::Method]|
        out is Ok
        && #[trigger] read.ensures((bindings,),Ok(data))
        && selected@ == chosen
        && #[trigger] pack.ensures((&profile,&data,selected),(out->Ok_0).0)
        && (out->Ok_0).1.keys() == frontend_owner_keys(&methods,chosen));
    assert(exists|registered:M| #[trigger] register.ensures((&projects,seconds),Ok(registered))
        && match frontend_choices(&profile,&registered) {
            Err(e) => out matches Err(error) && error@ == e,
            Ok(ops) => (out matches Err(e) && read.ensures((bindings,),Err(e)))
                || exists|data:P,selected:&[&M::Method]|
                    out is Ok
                    && #[trigger] read.ensures((bindings,),Ok(data))
                    && selected@ == ops
                    && #[trigger] pack.ensures((&profile,&data,selected),(out->Ok_0).0)
                    && (out->Ok_0).1.keys() == frontend_owner_keys(&registered,ops),
        });
    out
}

#[verifier::prophetic]
pub(crate) open spec fn frontend_platform_prefix<'a,T,F>(platforms:&[(&'a str,&'a str)],
    read:F, results:Seq<(&'a str,T)>) -> bool
    where F:Fn(&'a str)->Result<T,String>,
{
    &&& results.len() <= platforms.len()
    &&& forall|j:int| 0 <= j < results.len() ==> (#[trigger] results[j]).0 == platforms[j].0
        && read.ensures((platforms[j].1,),Ok(results[j].1))
}

/// Traverse the caller's ordered platform view and preserve its first error.
pub(crate) fn snapshot_frontends<'a,T,F>(platforms:&[(&'a str,&'a str)], read:F)
    -> (out:Result<Vec<(&'a str,T)>,String>)
    where F:Fn(&'a str)->Result<T,String>,
    requires forall|prefix:Seq<(&'a str,T)>| prefix.len() < platforms.len()
        && #[trigger] frontend_platform_prefix(platforms,read,prefix)
        ==> read.requires((platforms[prefix.len() as int].1,)),
    ensures match out {
        Ok(results) => results.len() == platforms.len()
            && frontend_platform_prefix(platforms,read,results@),
        Err(e) => exists|prefix:Seq<(&'a str,T)>| prefix.len() < platforms.len()
            && #[trigger] frontend_platform_prefix(platforms,read,prefix)
            && read.ensures((platforms[prefix.len() as int].1,),Err(e)),
    },
{
    let mut results = Vec::new();
    let mut i = 0usize;
    while i < platforms.len()
        invariant i <= platforms.len(), results.len() == i,
            frontend_platform_prefix(platforms,read,results@),
            forall|prefix:Seq<(&'a str,T)>| prefix.len() < platforms.len()
                && #[trigger] frontend_platform_prefix(platforms,read,prefix)
                ==> read.requires((platforms[prefix.len() as int].1,)),
        decreases platforms.len()-i,
    {
        let (platform,path) = platforms[i];
        assert(read.requires((platforms[i as int].1,)));
        let response = read(path);
        assert(read.ensures((path,),response));
        let value = response?;
        let ghost before = results@;
        results.push((platform,value));
        assert(results@ =~= before.push((platform,value)));
        assert(frontend_platform_prefix(platforms,read,results@));
        i += 1;
    }
    Ok(results)
}

/// A snapshot's frontend applies to every unit. Otherwise only the
/// relevant registry key is queried. A verifier needs a test binding
/// even if its owner is already reached. Only an owner miss needs the
/// intersection with the selected tests.
pub(crate) fn source_affected<'a,B,V,T,S>(frontend:Option<bool>, unit:&'a super::Unit,
    build:B, verify:V, selected:S) -> (out:Result<bool,String>)
    where B:FnOnce(&'a String)->Option<bool>, V:FnOnce(&'a String)->Option<(bool,Option<T>)>,
        S:FnOnce(T)->bool,
    requires
        frontend == Some(false) ==> match unit {
            super::Unit::Build { manifest, .. } => build.requires((manifest,)),
            super::Unit::Verify { operation, .. } => verify.requires((operation,))
                && forall|targets:T| #[trigger] verify.ensures((operation,),Some((false,Some(targets))))
                    ==> selected.requires((targets,)),
        },
    ensures
        match frontend {
            None => out matches Err(e) && e@ == "missing frontend owners"@,
            Some(true) => out == Ok(true),
            Some(false) => match unit {
                super::Unit::Build { manifest, .. } => match out {
                    Ok(hit) => build.ensures((manifest,), Some(hit)),
                    Err(e) => build.ensures((manifest,), None)
                        && e@ == "unregistered release manifest: "@ + manifest@,
                },
                super::Unit::Verify { operation, .. } => {
                    let key = (operation,);
                    match out {
                        Ok(hit) => exists|owner:bool, targets:T|
                            #[trigger] verify.ensures(key, Some((owner,Some(targets))))
                                && (if owner { hit } else { selected.ensures((targets,),hit) }),
                        Err(e) => (verify.ensures(key,None) && e@ == "missing verification action"@)
                            || (e@ == "missing verification test binding"@
                                && exists|owner:bool| #[trigger] verify.ensures(key,Some((owner,None)))),
                    }
                },
            },
        },
{
    match frontend {
        None => return Err("missing frontend owners".to_string()),
        Some(true) => return Ok(true),
        Some(false) => (),
    }
    match unit {
        super::Unit::Build { manifest, .. } => {
            let hit = build(manifest);
            assert(build.ensures((manifest,),hit));
            let Some(hit) = hit else {
                let mut msg = "unregistered release manifest: ".to_string();
                msg.push_str(manifest.as_str());
                return Err(msg);
            };
            Ok(hit)
        },
        super::Unit::Verify { operation, .. } => {
            let binding = verify(operation);
            assert(verify.ensures((operation,),binding));
            let Some((owner,targets)) = binding else {
                return Err("missing verification action".to_string());
            };
            let Some(targets) = targets else {
                return Err("missing verification test binding".to_string());
            };
            Ok(owner || selected(targets))
        },
    }
}

/// Compare the two source views in order. Once either side is affected,
/// comparing contracts would add a fallible read without changing the job.
pub(crate) fn compare<C, P, S>(bound: bool, current: C, previous: P, same: S)
    -> (out: Result<bool, String>)
    where C: FnOnce() -> Result<bool,String>, P: FnOnce() -> Result<bool,String>,
        S: FnOnce() -> Result<bool,String>,
    requires
        bound ==> current.requires(()),
        bound && current.ensures((), Ok(false)) ==> previous.requires(()),
        bound && current.ensures((), Ok(false)) && previous.ensures((), Ok(false))
            ==> same.requires(()),
    ensures
        !bound ==> out == Ok(true),
        bound ==> (
            (current.ensures((), out) && out != Ok(false))
            || (current.ensures((), Ok(false)) && (
                (previous.ensures((), out) && out != Ok(false))
                || (previous.ensures((), Ok(false)) && same.ensures((), match out {
                    Ok(b) => Ok(!b), Err(e) => Err(e),
                }))))),
{
    let now = bound && current()?;
    let before = bound && !now && previous()?;
    let equal = bound && !now && !before && same()?;
    Ok(requires_build(bound, now, before, equal))
}

pub(crate) open spec fn key(unit: &super::Unit) -> Seq<char> {
    match unit {
        super::Unit::Build { id, .. } => id@,
        super::Unit::Verify { id, .. } => id@,
    }
}

pub(crate) open spec fn dependencies(unit: &super::Unit) -> Seq<String> {
    match unit {
        super::Unit::Build { needs, .. } => needs@,
        super::Unit::Verify { needs, .. } => needs@,
    }
}

pub(crate) open spec fn affected(inputs: Seq<String>, direct: Set<Seq<char>>) -> bool {
    exists|i:int| 0 <= i < inputs.len() && direct.contains(#[trigger] inputs[i]@)
}

fn affected_input<N: Names>(inputs: &[String], direct: &N) -> (yes: bool)
    ensures yes == affected(inputs@, direct.keys()),
{
    let mut i = 0;
    while i < inputs.len()
        invariant i <= inputs.len(),
            forall|j:int| 0 <= j < i ==> !direct.keys().contains(#[trigger] inputs@[j]@),
        decreases inputs.len() - i,
    {
        if direct.has(inputs[i].as_str()) {
            assert(direct.keys().contains(inputs@[i as int]@));
            return true;
        }
        i += 1;
    }
    false
}

/// Each completed unit has a successful observation. Keep a ghost sequence
/// so that the first failed read identifies the exact processed prefix.
#[verifier::prophetic]
pub(crate) open spec fn observations<'a,F: Fn(&'a super::Unit) -> Result<bool,String>>(
    units: &'a [super::Unit], read: F, flags: Seq<bool>) -> bool {
    flags.len() <= units.len() && forall|i:int| 0 <= i < flags.len()
        ==> read.ensures((&units[i],),Ok(#[trigger] flags[i]))
}

pub(crate) open spec fn marked(units: Seq<super::Unit>, start: Set<Seq<char>>,
    flags: Seq<bool>) -> Set<Seq<char>>
    decreases flags.len(),
{
    if flags.len() == 0 || flags.len() > units.len() { start }
    else {
        let before = marked(units, start, flags.drop_last());
        if flags.last() { before.insert(key(&units[flags.len()-1])) } else { before }
    }
}

pub(crate) fn mark<'a,N: Names,F: Fn(&'a super::Unit) -> Result<bool,String>>(
    units: &'a [super::Unit], read: F, direct: &mut N) -> (out: Result<(),String>)
    requires forall|i:int| 0 <= i < units.len() ==> #[trigger] read.requires((&units[i],)),
    ensures exists|flags:Seq<bool>| #[trigger] observations(units,read,flags)
        && final(direct).keys() == marked(units@,old(direct).keys(),flags)
        && match out {
            Ok(()) => flags.len() == units.len(),
            Err(e) => flags.len() < units.len() && read.ensures((&units[flags.len() as int],),Err(e)),
        },
{
    let mut i = 0;
    let ghost mut flags = Seq::<bool>::empty();
    while i < units.len()
        invariant i <= units.len(), flags.len() == i, observations(units,read,flags),
            direct.keys() == marked(units@,old(direct).keys(),flags),
            forall|j:int| 0 <= j < units.len() ==> #[trigger] read.requires((&units[j],)),
        decreases units.len() - i,
    {
        let unit = &units[i];
        let changed = read(unit)?;
        if changed { direct.include(unit.id()); }
        proof {
            let next = flags.push(changed);
            assert(next.drop_last() =~= flags);
            assert(observations(units,read,next));
            flags = next;
        }
        i += 1;
    }
    Ok(())
}

pub(crate) open spec fn rebuild(unit: &super::Unit, direct: Set<Seq<char>>) -> bool {
    direct.contains(key(unit)) || affected(dependencies(unit), direct)
}

pub(crate) open spec fn routed(units: Seq<super::Unit>, direct: Set<Seq<char>>,
    start: Set<Seq<char>>, jobs: Seq<&str>, build: bool) -> Set<Seq<char>>
    decreases jobs.len(),
{
    if jobs.len() == 0 || jobs.len() > units.len() { start }
    else {
        let before = routed(units, direct, start, jobs.drop_last(), build);
        if rebuild(&units[jobs.len()-1],direct) == build {
            before.insert(jobs.last()@)
        } else { before }
    }
}

#[verifier::prophetic]
pub(crate) open spec fn bound_jobs<'a,F: Fn(&'a super::Unit) -> Option<&'a str>>(
    units: &'a [super::Unit], lookup: F, jobs: Seq<&'a str>) -> bool {
    jobs.len() <= units.len() && forall|i:int| 0 <= i < jobs.len()
        ==> lookup.ensures((&units[i],),Some(#[trigger] jobs[i]))
}

/// Registered builds have no inputs and verifiers depend only on builds.
/// A verifier can therefore consult the same direct set in either unit order.
pub(crate) fn partition<'a,N: Names,F: Fn(&'a super::Unit) -> Option<&'a str>>(
    units: &'a [super::Unit], lookup: F, direct: &N, build: &mut N, originals: &mut N)
    -> (out: Result<(),String>)
    requires forall|i:int| 0 <= i < units.len() ==> #[trigger] lookup.requires((&units[i],)),
    ensures exists|jobs:Seq<&'a str>| #[trigger] bound_jobs(units,lookup,jobs)
        && final(build).keys() == routed(units@,direct.keys(),old(build).keys(),jobs,true)
        && final(originals).keys() == routed(units@,direct.keys(),old(originals).keys(),jobs,false)
        && match out {
            Ok(()) => jobs.len() == units.len(),
            Err(e) => jobs.len() < units.len() && lookup.ensures((&units[jobs.len() as int],),None)
                && e@ == "missing registered preview job"@,
        },
{
    let mut i = 0;
    let ghost mut jobs = Seq::<&'a str>::empty();
    while i < units.len()
        invariant i <= units.len(), jobs.len() == i, bound_jobs(units,lookup,jobs),
            build.keys() == routed(units@,direct.keys(),old(build).keys(),jobs,true),
            originals.keys() == routed(units@,direct.keys(),old(originals).keys(),jobs,false),
            forall|j:int| 0 <= j < units.len() ==> #[trigger] lookup.requires((&units[j],)),
        decreases units.len() - i,
    {
        let unit = &units[i];
        let job = match lookup(unit) {
            Some(job) => job,
            None => return Err("missing registered preview job".to_string()),
        };
        if direct.has(unit.id()) || affected_input(unit.needs(), direct) {
            build.include(job);
        } else {
            originals.include(job);
        }
        proof {
            let next = jobs.push(job);
            assert(next.drop_last() =~= jobs);
            assert(bound_jobs(units,lookup,next));
            jobs = next;
        }
        i += 1;
    }
    Ok(())
}

/// The lookup uses the complete unit ID. Even if the registry is invalid
/// and repeats a name, only the first matching declaration is read.
pub(crate) fn prior_unit<'a>(units: &'a [super::Unit], id: &str) -> (out: Option<&'a super::Unit>)
    ensures match out {
        None => forall|i:int| 0 <= i < units.len() ==> key(&units@[i]) != id@,
        Some(unit) => exists|i:int| 0 <= i < units.len() && unit == &units@[i]
            && key(&units@[i]) == id@
            && forall|j:int| 0 <= j < i ==> key(&units@[j]) != id@,
    },
{
    let mut i = 0;
    while i < units.len()
        invariant i <= units.len(), forall|j:int| 0 <= j < i ==> key(&units@[j]) != id@,
        decreases units.len() - i,
    {
        if same_text(units[i].id(), id) {
            assert(key(&units@[i as int]) == id@);
            return Some(&units[i]);
        }
        i += 1;
    }
    None
}

pub(crate) type Bridge = Result<Option<(String, bool)>, String>;
#[cfg(verus_keep_ghost)]
pub(crate) type Reads<T> = Seq<(T, Seq<char>, Bridge)>;

pub(crate) trait Landings<T> {
    spec fn history(&self) -> Reads<T>;
    fn read(&mut self, link: &T, head: &str) -> (out: Bridge)
        ensures final(self).history() == old(self).history().push((*link, head@, out));
}

/// Each successful prefix consumes exactly one delta per link. Only a new
/// head with an unaffected delta can advance the predecessor.
pub(crate) open spec fn walked<T>(links: Seq<T>, first: Option<String>, seen: Set<Seq<char>>,
    start: Reads<T>, i: int, head: Option<String>, visited: Set<Seq<char>>, log: Reads<T>) -> bool
    decreases i,
{
    if i == 0 { head == first && visited == seen && log == start }
    else { 0 < i <= links.len() && head is Some && exists|prev:String, prior:Set<Seq<char>>, reads:Reads<T>|
        walked(links, first, seen, start, i-1, Some(prev), prior, reads)
        && !prior.contains(prev@) && visited == #[trigger] prior.insert(prev@)
        && log == #[trigger] reads.push((links[i-1], prev@, Ok(Some((head->Some_0, true))))) }
}

pub(crate) open spec fn stopped<T>(link: T, head: Option<String>, seen: Set<Seq<char>>,
    log: Reads<T>, end: Reads<T>, error: String) -> bool {
    match head {
        None => end == log && error@ == "missing intermediate landing head"@,
        Some(id) => if seen.contains(id@) {
            end == log && error@ == "repeated intermediate landing"@
        } else {
            end == log.push((link, id@, Err(error)))
            || (end == log.push((link, id@, Ok(None))) && error@ == "intermediate landing has no delta"@)
            || (error@ == "intermediate landing has affected consumers"@
                && exists|next:String| end == #[trigger] log.push((link, id@, Ok(Some((next,false))))))
        },
    }
}

pub(crate) fn predecessor<T,N: Names,L: Landings<T>>(links: &[T], first: Option<String>,
    visited: &mut N, landings: &mut L) -> (out: Result<Option<String>,String>)
    ensures match out {
        Ok(head) => walked(links@,first,old(visited).keys(),old(landings).history(),
            links.len() as int,head,final(visited).keys(),final(landings).history()),
        Err(e) => exists|i:int, head:Option<String>, seen:Set<Seq<char>>, log:Reads<T>|
            0 <= i < links.len() && #[trigger] walked(links@,first,old(visited).keys(),
                old(landings).history(),i,head,seen,log)
            && stopped(links@[i],head,seen,log,final(landings).history(),e),
    },
{
    let mut head = first;
    let mut i = 0;
    while i < links.len()
        invariant i <= links.len(),
            walked(links@,first,old(visited).keys(),old(landings).history(),
                i as int,head,visited.keys(),landings.history()),
        decreases links.len() - i,
    {
        let ghost prior = visited.keys();
        let ghost reads = landings.history();
        let candidate = match &head {
            None => return Err("missing intermediate landing head".to_string()),
            Some(value) => value.as_str(),
        };
        if !visited.include(candidate) {
            return Err("repeated intermediate landing".to_string());
        }
        let (next, unaffected) = match landings.read(&links[i], candidate)? {
            None => return Err("intermediate landing has no delta".to_string()),
            Some(pair) => pair,
        };
        if !unaffected {
            return Err("intermediate landing has affected consumers".to_string());
        }
        assert(visited.keys() == prior.insert((head->Some_0)@));
        assert(walked(links@,first,old(visited).keys(),old(landings).history(),
            i as int,Some(head->Some_0),prior,reads));
        assert(landings.history() == reads.push((links@[i as int], (head->Some_0)@, Ok(Some((next,true))))));
        assert(walked(links@,first,old(visited).keys(),old(landings).history(),
            i as int + 1,Some(next),visited.keys(),landings.history()));
        head = Some(next);
        i += 1;
    }
    Ok(head)
}

pub(crate) open spec fn tag_candidate(line: Seq<u8>, suffix: Seq<u8>) -> bool {
    suffix.len() <= line.len()
        && identity::segment(line,line.len()-suffix.len(),suffix)
        && exists|i:int| #[trigger] roadmap::marker_at(line,"-dev.".spec_bytes(),i)
}

/// Choose a tag only when precisely one original line names this preview.
/// Even two copies of the same line leave the predecessor unresolved.
pub(crate) fn prior_tag_index(lines: &[&str], suffix: &str) -> (out: Option<usize>)
    ensures match out {
        Some(k) => k < lines.len()
            && tag_candidate(lines[k as int].spec_bytes(),suffix.spec_bytes())
            && forall|i:int| 0 <= i < lines.len() && i != k ==>
                !tag_candidate(lines[i].spec_bytes(),suffix.spec_bytes()),
        None => (forall|i:int| 0 <= i < lines.len() ==>
                !tag_candidate(lines[i].spec_bytes(),suffix.spec_bytes()))
            || exists|a:int,b:int| 0 <= a < b < lines.len()
                && tag_candidate(lines[a].spec_bytes(),suffix.spec_bytes())
                && tag_candidate(lines[b].spec_bytes(),suffix.spec_bytes()),
    },
{
    let suffix_bytes = suffix.as_bytes();
    let mut first: Option<usize> = None;
    let mut i = 0usize;
    while i < lines.len()
        invariant i <= lines.len(), suffix_bytes@ == suffix.spec_bytes(),
            first matches Some(k) ==> k < i
                && tag_candidate(lines[k as int].spec_bytes(),suffix.spec_bytes()),
            forall|j:int| 0 <= j < i && first != Some(j as usize) ==>
                !tag_candidate(lines[j].spec_bytes(),suffix.spec_bytes()),
        decreases lines.len()-i,
    {
        let line = lines[i].as_bytes();
        let matches = if line.len() < suffix_bytes.len() {
            false
        } else if !identity::matches_at(line,line.len()-suffix_bytes.len(),suffix_bytes) {
            false
        } else {
            let marker = "-dev.".as_bytes();
            proof { reveal_strlit("-dev."); }
            match roadmap::first_marker(line,marker) {
                Some(at) => {
                    assert(roadmap::marker_at(line@,marker@,at as int));
                    assert(exists|j:int| #[trigger] roadmap::marker_at(line@,marker@,j));
                    true
                },
                None => {
                    assert(!(exists|j:int| #[trigger] roadmap::marker_at(line@,marker@,j)));
                    false
                },
            }
        };
        assert(matches == tag_candidate(line@,suffix.spec_bytes()));
        if matches {
            if let Some(k) = first {
                assert(tag_candidate(lines[k as int].spec_bytes(),suffix.spec_bytes()));
                assert(tag_candidate(lines[i as int].spec_bytes(),suffix.spec_bytes()));
                assert(exists|a:int,b:int| 0 <= a < b < lines.len()
                    && tag_candidate(lines[a].spec_bytes(),suffix.spec_bytes())
                    && tag_candidate(lines[b].spec_bytes(),suffix.spec_bytes()));
                return None;
            }
            first = Some(i);
        }
        i += 1;
    }
    first
}

pub(crate) open spec fn missing_attempt(prefix:Seq<u8>, marker:Seq<u8>, dot:Seq<u8>) -> bool {
    exists|i:int| #[trigger] roadmap::first_at(prefix,marker,i)
        && forall|j:int| !#[trigger] roadmap::marker_at(prefix.skip(i+marker.len()),dot,j)
}

pub(crate) open spec fn tag_fields(prefix:Seq<u8>, marker:Seq<u8>, dot:Seq<u8>,
    nonempty:bool, run:Seq<u8>, attempt:Seq<u8>) -> bool
{
    exists|i:int| #[trigger] roadmap::first_at(prefix,marker,i)
        && nonempty == (i > 0)
        && roadmap::first_at(prefix.skip(i+marker.len()),dot,run.len() as int)
        && run == prefix.skip(i+marker.len()).take(run.len() as int)
        && attempt == prefix.skip(i+marker.len()+run.len()+1)
}

/// Split the selected line at its first preview marker and then its first dot.
/// Numeric validation still belongs to identity resolution after the tree read.
pub(crate) fn prior_fields<'a>(line:&'a [u8], suffix:&[u8])
    -> (out:Result<(bool,&'a [u8],&'a [u8]),&'static str>)
    ensures {
        let end = line.len() - suffix.len();
        let prefix = line@.take(end);
        let marker = "-dev.".spec_bytes();
        let dot = ".".spec_bytes();
        let valid = identity::segment(line@,end,suffix@);
        match out {
            Err(e) => (e == "invalid preview tag" &&
                (!valid || forall|i:int| !roadmap::marker_at(prefix,marker,i)))
                || (e == "missing landing identity in preview tag" && valid && missing_attempt(prefix,marker,dot)),
            Ok((nonempty,run,attempt)) => valid && tag_fields(prefix,marker,dot,nonempty,run@,attempt@),
        }
    },
{
    if line.len() < suffix.len() { return Err("invalid preview tag"); }
    let end = line.len()-suffix.len();
    if !identity::matches_at(line,end,suffix) { return Err("invalid preview tag"); }
    let prefix = slice_subrange(line,0,end);
    let marker = "-dev.".as_bytes();
    let dot = ".".as_bytes();
    proof { reveal_strlit("-dev."); reveal_strlit("."); }
    let Some(i) = roadmap::first_marker(prefix,marker) else { return Err("invalid preview tag"); };
    let ids = slice_subrange(prefix,i+marker.len(),end);
    assert(ids@ =~= prefix@.skip(i+marker.len()));
    assert(roadmap::first_at(prefix@,marker@,i as int));
    let Some(j) = roadmap::first_marker(ids,dot) else {
        assert(missing_attempt(prefix@,marker@,dot@));
        assert(prefix@ =~= line@.take(line.len()-suffix.len()));
        assert(missing_attempt(line@.take(line.len()-suffix.len()),"-dev.".spec_bytes(),".".spec_bytes()));
        assert(identity::segment(line@,line.len()-suffix.len(),suffix@));
        return Err("missing landing identity in preview tag");
    };
    let run = slice_subrange(ids,0,j);
    let attempt = slice_subrange(ids,j+1,ids.len());
    assert(attempt@ =~= prefix@.skip(i+marker.len()+run.len()+1));
    assert(run@ =~= prefix@.skip(i+marker.len()).take(run.len() as int));
    assert(roadmap::first_at(ids@,dot@,run.len() as int));
    assert(tag_fields(prefix@,marker@,dot@,i>0,run@,attempt@));
    assert(prefix@ =~= line@.take(line.len()-suffix.len()));
    assert(tag_fields(line@.take(line.len()-suffix.len()),"-dev.".spec_bytes(),".".spec_bytes(),i>0,run@,attempt@));
    assert(identity::segment(line@,line.len()-suffix.len(),suffix@));
    Ok((i>0,run,attempt))
}

pub(crate) fn prior_identity(channel:&identity::Channel, actual:&str, tag:&str, nonempty:bool)
    -> (out:Result<(),&'static str>)
    ensures out == if channel is Preview && actual@ == tag@ && nonempty { Ok(()) }
        else { Err("previous tag differs from its original release recipe") },
{
    if matches!(channel,identity::Channel::Preview) && same_text(actual,tag) && nonempty {
        Ok(())
    } else {
        Err("previous tag differs from its original release recipe")
    }
}

pub(crate) enum PriorStep<I,B> {
    Found(I),
    Advance(B),
    Stop,
}

/// Tag lookup and the optional bridge observe the same head in order.
pub(crate) fn discover_prior<'a,C,I,B,N,P,A>(seen: &mut N, head: &'a str, session: C,
    prior: P, bridge: A) -> (out: Result<(C,PriorStep<I,B>),String>)
    where N: Names,
        P: FnOnce(C,&'a str)->Result<(C,Option<I>),String>,
        A: FnOnce(C,&'a str)->Result<(C,Option<B>),String>,
    requires
        !old(seen).keys().contains(head@) ==> prior.requires((session,head)),
        forall|c:C| !old(seen).keys().contains(head@)
            && #[trigger] prior.ensures((session,head),Ok((c,None))) ==> bridge.requires((c,head)),
    ensures final(seen).keys() == old(seen).keys().insert(head@),
        if old(seen).keys().contains(head@) {
            out matches Err(e) && e@ == "repeated intermediate landing"@
        } else {
            (out matches Err(e) && prior.ensures((session,head),Err(e)))
            || (out matches Ok((c,PriorStep::Found(i))) && prior.ensures((session,head),Ok((c,Some(i)))))
            || exists|c:C| #[trigger] prior.ensures((session,head),Ok((c,None))) && match out {
                Err(e) => bridge.ensures((c,head),Err(e)),
                Ok((end,PriorStep::Advance(b))) => bridge.ensures((c,head),Ok((end,Some(b)))),
                Ok((end,PriorStep::Stop)) => bridge.ensures((c,head),Ok((end,None))),
                _ => false,
            }
        },
{
    if !seen.include(head) {
        return Err("repeated intermediate landing".to_string());
    }
    let tag = prior(session,head);
    assert(prior.ensures((session,head),tag));
    let (session,found) = tag?;
    if let Some(identity) = found {
        return Ok((session,PriorStep::Found(identity)));
    }
    let result = bridge(session,head);
    assert(bridge.ensures((session,head),result));
    let (session,found) = result?;
    Ok((session,match found {
        Some(link) => PriorStep::Advance(link),
        None => PriorStep::Stop,
    }))
}

pub(crate) fn package_for_plan<I,P,N:Names>(previous: Option<I>, package: Option<P>, jobs: &N)
    -> (out: Result<Option<(I,P)>,&'static str>)
    ensures out == match (previous,package) {
        (Some(prior),Some(original)) if jobs.keys() != Set::<Seq<char>>::empty() => Ok(Some((prior,original))),
        (None,Some(_)) => Err("previous package requires a previous release"),
        _ => Ok(None),
    },
{
    match (previous,package) {
        (Some(prior),Some(original)) if !jobs.is_empty() => Ok(Some((prior,original))),
        (None,Some(_)) => Err("previous package requires a previous release"),
        _ => Ok(None),
    }
}

pub(crate) open spec fn platform_needs_original<N:Names>(plan: &Plan<N>) -> bool {
    plan.needs_original.keys() != Set::<Seq<char>>::empty()
}

pub(crate) open spec fn any_platform_needs_original<N:Names>(plans:Seq<(&str,Plan<N>)>) -> bool {
    exists|i:int| 0 <= i < plans.len() && platform_needs_original(&(#[trigger] plans[i]).1)
}

/// Only actual original-job sets from finished plans can request the prior package.
pub(crate) fn prepare_platform_reuse<N:Names,I,T,F>(plans:&[(&str,Plan<N>)], previous:Option<I>, prepare:F)
    -> (out:Result<Option<T>,String>)
    where F:FnOnce(I)->Result<Option<T>,String>,
    requires match previous {
        Some(prior) if any_platform_needs_original(plans@) => prepare.requires((prior,)),
        _ => true,
    },
    ensures match previous {
        Some(prior) if any_platform_needs_original(plans@) => prepare.ensures((prior,),out),
        _ => out == Ok(None),
    },
{
    let Some(prior) = previous else { return Ok(None); };
    let mut i = 0usize;
    while i < plans.len()
        invariant i <= plans.len(), previous == Some(prior),
            any_platform_needs_original(plans@) ==> prepare.requires((prior,)),
            forall|j:int| 0 <= j < i ==> !platform_needs_original(&(#[trigger] plans@[j]).1),
        decreases plans.len()-i,
    {
        if !plans[i].1.needs_original.is_empty() {
            assert(platform_needs_original(&plans@[i as int].1));
            assert(any_platform_needs_original(plans@));
            return prepare(prior);
        }
        i += 1;
    }
    Ok(None)
}

/// The unique completed landing supplies the original run and attempt.
/// An unselected row cannot fail identity extraction or reach a download.
pub(crate) type BridgeRun<'a> = (Option<&'a str>,Option<&'a str>,Option<u64>,Option<u64>);

pub(crate) open spec fn bridge_ids(fields:BridgeRun) -> Result<Option<(u64,u64)>,&'static str> {
    if !delivery::text_pair((fields.0,"completed"))
        || !delivery::text_pair((fields.1,"success")) { Ok(None) }
    else { match (fields.2,fields.3) {
        (None,_) => Err("missing landing run id"),
        (_,None) => Err("missing landing attempt"),
        (Some(run),Some(attempt)) => Ok(Some((run,attempt))),
    }}
}

pub(crate) fn bridge_run<'a,T,F>(count:Option<u64>, rows:Option<&'a [T]>, observe:F)
    -> (out:Result<Option<(&'a T,u64,u64)>,&'static str>)
    where F:FnOnce(&'a T)->BridgeRun<'a>,
    requires match rows {
        Some(values) if count == Some(1u64) && values.len() == 1 => observe.requires((&values[0],)),
        _ => true,
    },
    ensures match rows {
        None => out == Err("missing landing runs"),
        Some(values) => if count != Some(1u64) || values.len() != 1 { out == Ok(None) }
            else { exists|fields:BridgeRun<'a>| #[trigger] observe.ensures((&values[0],),fields)
                && match bridge_ids(fields) {
                    Ok(None) => out == Ok(None),
                    Err(e) => out == Err(e),
                    Ok(Some((run,attempt))) => out == Ok(Some((&values[0],run,attempt))),
                }
            },
    },
{
    let rows = rows.ok_or("missing landing runs")?;
    if !delivery::single_original(count,rows.len()) { return Ok(None); }
    let row = &rows[0];
    let fields = observe(row);
    assert(observe.ensures((row,),fields));
    if !delivery::text_fields(&[(fields.0,"completed"),(fields.1,"success")]) {
        return Ok(None);
    }
    let run = fields.2.ok_or("missing landing run id")?;
    let attempt = fields.3.ok_or("missing landing attempt")?;
    Ok(Some((row,run,attempt)))
}

/// Prepare an original only when an actual consumer can reuse it.
pub(crate) fn prepare_reuse<I,T,F>(needed:bool, previous:Option<I>, prepare:F)
    -> (out:Result<Option<T>,String>)
    where F:FnOnce(I)->Result<Option<T>,String>,
    requires match previous {
        Some(original) if needed => prepare.requires((original,)),
        _ => true,
    },
    ensures match previous {
        Some(original) if needed => prepare.ensures((original,),out),
        _ => out == Ok(None),
    },
{
    match previous {
        Some(original) if needed => prepare(original),
        _ => Ok(None),
    }
}

/// A bridge supplies its own predecessor. Only an unaffected bridge may
/// resolve a collection path and carry the original run and attempt onward.
pub(crate) fn bridge_target<F>(unaffected:bool, base:String, run:u64, attempt:u64, path:F)
    -> (out:Result<Option<(String,InterveningLanding)>,String>)
    where F:FnOnce()->Result<String,String>,
    requires unaffected ==> path.requires(()),
    ensures if !unaffected { out == Ok(None) } else {
        (out matches Err(e) && path.ensures((),Err(e)))
        || (out matches Ok(Some((next,link))) && next == base && link.run_id == run
            && link.attempt == attempt && path.ensures((),Ok(link.collection)))
    },
{
    if !unaffected { return Ok(None); }
    let collection = path()?;
    Ok(Some((base,InterveningLanding { collection, run_id:run, attempt })))
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize, serde::Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub(crate) struct InterveningLanding {
    pub collection: String,
    pub run_id: u64,
    pub attempt: u64,
}

/// Pass the one opened handle through serialization to its final consumer.
pub(crate) fn write_then_finish<'a,H,V,T,W,F>(opened: Result<H,String>, value: &'a V, write: W, finish: F)
    -> (out: Result<T,String>)
    where W: FnOnce(H,&'a V)->Result<H,String>, F: FnOnce(H)->Result<T,String>,
    requires
        opened matches Ok(h) ==> write.requires((h,value)),
        forall|h:H,ready:H| opened == Ok(h)
            && #[trigger] write.ensures((h,value),Ok(ready)) ==> finish.requires((ready,)),
    ensures match opened {
        Err(e) => out == Err(e),
        Ok(h) => (out matches Err(e) && write.ensures((h,value),Err(e)))
            || exists|ready:H| #[trigger] write.ensures((h,value),Ok(ready)) && finish.ensures((ready,),out),
    },
{
    let handle = opened?;
    let wrote = write(handle,value);
    assert(write.ensures((handle,value),wrote));
    finish(wrote?)
}

/// Publishing is possible only after flushing the serialized handle.
pub(crate) fn publish_plan<H,P,F,W>(handle:H, destination:P, flush:F, persist:W)
    -> (out:Result<(),String>)
    where F:FnOnce(H)->Result<H,String>, W:FnOnce(H,P)->Result<(),String>,
    requires flush.requires((handle,)),
        forall|ready:H| #[trigger] flush.ensures((handle,),Ok(ready)) ==> persist.requires((ready,destination)),
    ensures (out matches Err(e) && flush.ensures((handle,),Err(e)))
        || exists|ready:H| #[trigger] flush.ensures((handle,),Ok(ready)) && persist.ensures((ready,destination),out),
{
    let flushed = flush(handle);
    assert(flush.ensures((handle,),flushed));
    persist(flushed?,destination)
}

/// A recovered package receives the same selection record first.
pub(crate) fn write_platform_selection<'a,T,O,P>(record: &'a T, recovered: &[&str], original: O, platform: P)
    -> (out: Result<(),String>)
    where O: FnOnce(&'a T)->Result<(),String>, P: FnOnce(&'a T)->Result<(),String>,
    requires
        recovered.len() > 0 ==> original.requires((record,)),
        recovered.len() == 0 || original.ensures((record,),Ok(())) ==> platform.requires((record,)),
    ensures
        (out matches Err(e) && recovered.len() > 0 && original.ensures((record,),Err(e)))
        || ((recovered.len() == 0 || original.ensures((record,),Ok(()))) && platform.ensures((record,),out)),
{
    if recovered.len() > 0 {
        let wrote = original(record);
        assert(original.ensures((record,),wrote));
        wrote?;
    }
    platform(record)
}

/// Publish the skip list only after every platform record succeeds in order.
#[verifier::prophetic]
pub(crate) open spec fn selection_prefix<'a,C,N,W>(write:W, rows:&'a [(&'a str,Plan<N>)], path:Seq<C>) -> bool
    where W:Fn(C,&'a str,&'a Plan<N>)->Result<C,String>,
{
    0 < path.len() <= rows.len()+1
        && forall|i:int| 0 <= i < path.len()-1
            ==> #[trigger] write.ensures((path[i],rows@[i].0,&rows@[i].1),Ok(path[i+1]))
}

pub(crate) fn write_selections<'a,C,N,W,F>(rows:&'a [(&'a str,Plan<N>)], initial:C, write:W, finish:F)
    -> (out:Result<(),String>)
    where W:Fn(C,&'a str,&'a Plan<N>)->Result<C,String>, F:FnOnce(C)->Result<(),String>,
    requires
        forall|i:int,c:C| 0 <= i < rows.len() ==> #[trigger] write.requires((c,rows@[i].0,&rows@[i].1)),
        forall|path:Seq<C>| path.len() == rows.len()+1 && path[0] == initial
            && #[trigger] selection_prefix(write,rows,path) ==> finish.requires((path.last(),)),
    ensures exists|path:Seq<C>| path[0] == initial && #[trigger] selection_prefix(write,rows,path)
        && if path.len() == rows.len()+1 { finish.ensures((path.last(),),out) }
        else {
            let i = path.len()-1;
            out matches Err(e) && write.ensures((path[i],rows@[i].0,&rows@[i].1),Err(e))
        },
{
    let mut state = initial;
    let ghost mut path = seq![initial];
    let mut i = 0usize;
    while i < rows.len()
        invariant i <= rows.len(), path.len() == i+1, path[0] == initial, path.last() == state,
            selection_prefix(write,rows,path),
            forall|j:int,c:C| 0 <= j < rows.len() ==> #[trigger] write.requires((c,rows@[j].0,&rows@[j].1)),
        decreases rows.len()-i,
    {
        let row = &rows[i];
        let next = write(state,row.0,&row.1);
        assert(write.ensures((state,row.0,&row.1),next));
        match next {
            Err(e) => return Err(e),
            Ok(next) => {
                proof {
                    let longer = path.push(next);
                    assert(selection_prefix(write,rows,longer));
                    path = longer;
                }
                state = next;
            },
        }
        i += 1;
    }
    finish(state)
}

pub(crate) fn include_skipped<N:Names>(skipped:&mut N, jobs:&[&str])
    ensures forall|name:Seq<char>| #[trigger] final(skipped).keys().contains(name)
        <==> old(skipped).keys().contains(name)
            || (exists|i:int| 0 <= i < jobs.len() && (#[trigger] jobs@[i])@ == name),
{
    let mut i = 0usize;
    while i < jobs.len()
        invariant i <= jobs.len(),
            forall|name:Seq<char>| #[trigger] skipped.keys().contains(name)
                <==> old(skipped).keys().contains(name)
                    || (exists|j:int| 0 <= j < i && (#[trigger] jobs@[j])@ == name),
        decreases jobs.len()-i,
    {
        let ghost before = skipped.keys();
        skipped.include(jobs[i]);
        assert forall|name:Seq<char>| #[trigger] skipped.keys().contains(name)
            <==> old(skipped).keys().contains(name)
                || (exists|j:int| 0 <= j <= i && (#[trigger] jobs@[j])@ == name) by {
            if name == jobs@[i as int]@ {
                assert(skipped.keys().contains(name));
            } else {
                assert(skipped.keys().contains(name) == before.contains(name));
                if exists|j:int| 0 <= j <= i && (#[trigger] jobs@[j])@ == name {
                    let j = choose|j:int| 0 <= j <= i && (#[trigger] jobs@[j])@ == name;
                    assert(j < i);
                }
            }
        }
        i += 1;
    }
}

/// Keep each original record's returned path with its observation.
pub(crate) fn write_package_records<'a,V,R,F>(run: (&'a str,&'a V), release: (&'a str,&'a V),
    artifact: (&'a str,&'a V), write: F) -> (out: Result<(R,R,R),String>)
    where F: Fn(&'a str,&'a V)->Result<R,String>,
    requires write.requires(run),
        forall|p:R| #[trigger] write.ensures(run,Ok(p)) ==> write.requires(release),
        forall|p:R,q:R| #[trigger] write.ensures(run,Ok(p))
            && #[trigger] write.ensures(release,Ok(q)) ==> write.requires(artifact),
    ensures
        (out matches Err(e) && write.ensures(run,Err(e)))
        || exists|p:R| #[trigger] write.ensures(run,Ok(p)) && (
            (out matches Err(e) && write.ensures(release,Err(e)))
            || exists|q:R| #[trigger] write.ensures(release,Ok(q)) && match out {
                Err(e) => write.ensures(artifact,Err(e)),
                Ok((a,b,c)) => a == p && b == q && write.ensures(artifact,Ok(c)),
            }),
{
    let first = write(run.0,run.1);
    assert(write.ensures(run,first));
    let run_path = first?;
    let second = write(release.0,release.1);
    assert(write.ensures(release,second));
    let release_path = second?;
    let third = write(artifact.0,artifact.1);
    assert(write.ensures(artifact,third));
    Ok((run_path,release_path,third?))
}
}

#[cfg(not(verus_keep_ghost))]
pub use native::{Recovery, select_landing, write_plan};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::InterveningLanding;
    use crate::committed::Committed;
    use crate::registrations::Method;
    use crate::{
        execution::Environment,
        identity::{Channel, Identity},
        receipt::{self, Kind, Lineage, Selection},
        recipe::{self, Loaded, Unit},
    };
    use serde::{Deserialize, Serialize};
    use serde_json::Value;
    use std::{
        collections::{BTreeMap, BTreeSet},
        fs,
        path::Path,
    };
    struct Collections<'a> {
        root: &'a Path,
        repository: &'a str,
    }

    impl super::Landings<InterveningLanding> for Collections<'_> {
        // verus-boundary 2e4e1be2618ef6d4c098a5953abe126c24e4225bb5b2b7315695f0ff4faf69fd Read the specified collection at the exact run, attempt and head. Supply its predecessor and unaffected decision.
        fn read(&mut self, link: &InterveningLanding, head: &str) -> super::Bridge {
            let evidence = landing(
                &crate::files::no_symlink_parents(self.root, &link.collection)?,
                self.repository,
                link.run_id,
                link.attempt,
                head,
            )?;
            Ok(evidence.map(|bridge| {
                let unaffected = bridge.unaffected();
                (bridge.base, unaffected)
            }))
        }
    }

    impl super::Names for BTreeSet<String> {
        // verus-boundary 4ba6d5220842c897fdfd65b9ef781721aa1380ef4c005a7f12f08f43e926e112 Insert the supplied name into the native ordered set and return whether it was new.
        fn include(&mut self, key: &str) -> bool {
            self.insert(key.to_owned())
        }

        // verus-boundary 7ae32f4f54025b064f66a6188d37153904db8710d172a154308438ac0b97281a Look up the exact borrowed name in the native ordered set.
        fn has(&self, key: &str) -> bool {
            self.contains(key)
        }

        // verus-boundary b079ac8b9af5f45b3dd383143d4c237e0936fea80debf8f08be4118bbbf50e41 Observe whether the original ordered job set is empty.
        fn is_empty(&self) -> bool {
            BTreeSet::is_empty(self)
        }
    }

    #[derive(Debug, Clone, Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Origin {
        pub selection: Selection,
        pub receipt_sha256: String,
        pub release: Identity,
        pub collector: Selection,
    }

    pub struct Recovery {
        pub(crate) origins: BTreeMap<String, Origin>,
        directory: std::path::PathBuf,
        suffix: String,
        pub(crate) started_ns: u64,
    }

    impl Recovery {
        // verus-boundary 503135e27674f2f41e2005c05d1da641ef5a8863256870df31a81c46f6debe08 Project ordered recipe bindings and JSON, select the frontend and supply package files to pinned_plan and recovery_plan.
        pub(crate) fn from_needs(
            root: &Path,
            loaded: &Loaded,
            lineage: &Lineage,
            raw: &[u8],
            context: &Value,
        ) -> Result<Option<Self>, String> {
            let needs = crate::codec::json(raw)?;
            let rows = needs.as_object().map(|items| {
                items
                    .iter()
                    .map(|(job, row)| (job.as_str(), row["result"].as_str()))
                    .collect::<Vec<_>>()
            });
            let Some(rows) = super::recovery_rows(lineage.kind == Kind::Github, rows.as_deref())?
            else {
                return Ok(None);
            };
            let bindings = loaded
                .recipe
                .native_jobs
                .iter()
                .flat_map(|(name, jobs)| {
                    let frontend = loaded.recipe.native_frontends[name].job.as_str();
                    jobs.values()
                        .map(move |job| (name.as_str(), job.as_str(), frontend))
                })
                .collect::<Vec<_>>();
            let (platform, frontend) = super::recovery_consumer(&lineage.job, &bindings)?;
            let (directory, suffix, bytes) = super::pinned_plan(
                platform,
                frontend,
                &lineage.run_id,
                &lineage.attempt,
                |job, run, attempt| {
                    let selected = crate::delivery::select(job, &needs, run, attempt)?;
                    Ok(needs[&selected.job]["outputs"]["preview_sha256"].as_str())
                },
                |name| {
                    let mut config: crate::delivery::Config = serde_json::from_value(
                        recipe::read_json(root, ".chrono-harness/release/delivery.json")?,
                    )
                    .map_err(|e| e.to_string())?;
                    Ok(config.packages.remove(name))
                },
                |package| {
                    let directory = crate::files::no_symlink_parents(root, &package.directory)?;
                    let bytes = fs::read(crate::files::no_symlink_parents(
                        &directory,
                        "preview.json",
                    )?)
                    .map_err(|e| e.to_string())?;
                    Ok((
                        crate::files::sha256(&bytes),
                        (directory, package.platform, bytes),
                    ))
                },
            )?;
            let decision = crate::codec::json(&bytes)?;
            let (origins, started_ns) = super::recovery_plan(
                rows,
                platform,
                &context["release_identity"],
                super::PlanHeader {
                    schema: decision["schema"].as_str(),
                    platform: decision["platform"].as_str(),
                    current: &decision["current"],
                    channel: decision["current"]["channel"].as_str(),
                },
                || {
                    let decoded: BTreeMap<String, Origin> =
                        serde_json::from_value(decision["validated_originals"].clone())
                            .map_err(|e| e.to_string())?;
                    Ok(decoded.into_iter().collect())
                },
                decision["recovery_started_ns"].as_u64(),
            )?;
            Ok(Some(Self {
                origins: origins.into_iter().collect(),
                directory,
                suffix,
                started_ns,
            }))
        }

        // verus-boundary 94fdcae89171fdc8a9f02f5f2eff7f1bbadfeff9a9e3ce257c72ff2bc447a06e Read the original bytes and project the decoded receipt and selected producer into restored_receipt.
        pub(crate) fn verified(
            &self,
            unit: &Unit,
            origin: &Origin,
        ) -> Result<receipt::Verified, String> {
            let directory = crate::files::no_symlink_parents(
                &self.directory,
                &format!("originals/{}", unit.id()),
            )?;
            let bytes = fs::read(crate::files::no_symlink_parents(
                &directory,
                "receipt.json",
            )?)
            .map_err(|e| e.to_string())?;
            let sha256 = crate::files::sha256(&bytes);
            let receipt = crate::codec::json(&bytes)?;
            let lineage = &receipt["lineage"];
            super::restored_receipt(
                &sha256,
                &origin.receipt_sha256,
                (&receipt["unit"], &unit.value()),
                (
                    &receipt["context"]["release_identity"],
                    &serde_json::json!(origin.release),
                ),
                super::RestoredLineage {
                    fields: lineage.as_object().map(|fields| fields.len()),
                    kind: lineage["kind"].as_str(),
                    job: lineage["job"].as_str(),
                    run: lineage["run_id"].as_str(),
                    attempt: lineage["attempt"].as_str(),
                },
                &origin.selection.job,
                &origin.selection.run_id,
                &origin.selection.attempt,
            )?;
            Ok(receipt::Verified {
                directory,
                receipt,
                sha256,
            })
        }

        // verus-boundary a44c362e5451d981442d4bcc3c07faa2c80b01d12b66f4975f1084391ef16825 Supply the plan, native identity decoder, filesystem and staging operations to restore_member and serialize its accepted lineage.
        pub(crate) fn import(
            &self,
            root: &Path,
            loaded: &Loaded,
            unit: &Unit,
            origin: &Origin,
        ) -> Result<receipt::Imported, String> {
            let original = self.verified(unit, origin)?;
            let (asset, identity) = super::restore_member(
                unit.asset(),
                &self.suffix,
                |name| {
                    let identity = &original.receipt["assets"][name];
                    super::RestoredMember {
                        identity,
                        path: identity["path"].as_str(),
                        destination: &loaded.plan.assets[name],
                    }
                },
                crate::transport::ExecutableIdentity::from_receipt,
                |file| crate::files::no_symlink_parents(&self.directory, &file),
                |path, destination, expected| {
                    crate::staging::copy_member(root, &path, destination, &expected)
                },
            )?;
            let lineage = serde_json::json!({"selection":origin.selection,"receipt_sha256":original.sha256,
                "transport":original.receipt["transport"],"identity":identity});
            Ok(receipt::Imported {
                asset: asset.into(),
                original,
                lineage,
            })
        }
    }

    #[derive(Deserialize)]
    struct Original {
        path: String,
        sha256: String,
    }

    impl Original {
        // verus-boundary cd11cd5bc78a2253eb3cdb5b0b0cbee2420e8c44033b66897ba57ae6ce2cae2c Supply the checked collection read, SHA-256 and JSON codec to landing_original.
        fn read(&self, collection: &Path) -> Result<Value, String> {
            super::landing_original(
                &self.path,
                &self.sha256,
                |path, offset| {
                    // The matched ASCII prefix ends on a UTF-8 boundary.
                    let file = crate::files::no_symlink_parents(collection, &path[offset..])?;
                    fs::read(file).map_err(|e| e.to_string())
                },
                |bytes| crate::files::sha256(bytes),
                |bytes| crate::codec::json(bytes),
            )
        }
    }

    #[derive(Deserialize)]
    struct Closure {
        schema: String,
        reached: BTreeSet<String>,
    }

    #[derive(Deserialize)]
    struct Explanation {
        closure: Closure,
    }

    #[derive(Deserialize)]
    struct Evidence {
        base: String,
        candidate: String,
        global_selected: BTreeSet<String>,
        selection_explanation: Explanation,
    }

    impl Evidence {
        // verus-boundary 954fe31e01882167a8111a2a1b6f8a31baa4e6ee868204bf803b82ccbe17cfa8 Project the changed-file report into the verified unaffected predicate.
        fn unaffected(&self) -> bool {
            super::unaffected(
                self.global_selected.len(),
                self.selection_explanation
                    .closure
                    .reached
                    .iter()
                    .all(|node| node.starts_with("file:")),
            )
        }
    }

    #[derive(Deserialize)]
    struct Answer {
        protocol: String,
        status: String,
        request_id: String,
        evidence: Evidence,
    }

    // verus-boundary 1bf90f327d1cd0a86d84d6313f2200ac257a3f9f5e0e0b15349431877086954d Read the pinned GitHub landing workflow and its checked outputs.
    fn landing(
        collection: &Path,
        repository: &str,
        run: u64,
        attempt: u64,
        candidate: &str,
    ) -> Result<Option<Evidence>, String> {
        let context = recipe::read_json(collection, "collection/context.json")?;
        let native = &context["native_run"];
        let detection = &context["detection"];
        let initial = context["initial"]
            .as_bool()
            .ok_or("missing landing inventory mode")?;
        if run == 0
            || attempt == 0
            || context["schema"] != "chrono-ci-inputs/v1"
            || context["event"] != "push"
            || context["scope"]["kind"] != "collect"
            || native["job"] != "aggregate"
            || context["candidate"] != candidate
            || context["event_head"] != candidate
            || native["repository"] != repository
            || native["run_id"] != run
            || native["run_attempt"] != attempt
            || detection["schema"] != "chrono-ci-detection/v2"
            || detection["event"] != "push"
            || detection["repository"] != repository
            || detection["run_id"] != run
            || detection["run_attempt"]
                .as_u64()
                .is_none_or(|n| n == 0 || n > attempt)
            || detection["event_head"] != candidate
            || detection["candidate"] != candidate
            || detection["initial"] != initial
            || detection["base"] != context["base"]
        {
            return Err("landing collection differs from the fixed push".into());
        }
        if initial {
            if context["mode"] != "initial-inventory" || context.get("base") != Some(&Value::Null) {
                return Err("invalid initial landing inventory".into());
            }
            return Ok(None);
        }
        if context["mode"] != "delta" {
            return Err("missing delta collection scope".into());
        }
        let reference = recipe::read_json(collection, "check.json")?;
        if reference["schema"] != "chrono-check-reference/v1" {
            return Err("invalid landing check reference".into());
        }
        let decode = |value: &Value| {
            serde_json::from_value::<Original>(value.clone()).map_err(|e| e.to_string())
        };
        let report = decode(&reference["original"])?.read(collection)?;
        let judge = &report["judge"];
        let request = &report["request"];
        let stdout = decode(&judge["stdout_original"])?;
        if request["base"] != context["base"]
            || request["candidate"] != candidate
            || request["initial"] != false
            || request["scope"] != context["scope"]
            || judge["exit_code"] != 0
            || judge["stdout_complete"] != true
            || judge["stdout_sha256"] != stdout.sha256
        {
            return Err("landing judge input or result differs".into());
        }
        let answer: Answer =
            serde_json::from_value(stdout.read(collection)?).map_err(|e| e.to_string())?;
        if answer.evidence.selection_explanation.closure.schema != "chrono-ci-reachability/v1"
            || answer.protocol != "chrono-ci-judge/v2"
            || answer.status != "passed"
            || request["request_id"] != answer.request_id
            || context["base"] != answer.evidence.base
            || !crate::verified_recipe::delivery::valid_release_oid(answer.evidence.base.as_bytes())
            || answer.evidence.candidate != candidate
            || crate::codec::digest(&answer.evidence.global_selected)?
                != detection["selection_sha256"]
        {
            return Err("landing judge decision differs".into());
        }
        Ok(Some(answer.evidence))
    }

    impl super::SnapshotText for Value {
        // verus-boundary 89dbbbd7199410b795da9e377a7d5b7e20df250788406ec1dccbd2d78eccde23 Borrow the named Serde string, treating other JSON types as absent.
        fn text(&self, key: &str) -> Option<&str> {
            self[key].as_str()
        }
    }

    impl super::SnapshotProjects for Value {
        type Row = Value;

        // verus-boundary 422fe87071443ce0b04ac4718b91f2bc93e8ddceef5325e24ee6e6f9e55964e4 Borrow the project's original Serde array in its given order.
        fn projects(&self) -> Option<&[Value]> {
            self["projects"].as_array().map(Vec::as_slice)
        }
    }

    impl super::FrontendProfile for Value {
        type Row = Value;

        // verus-boundary 6c5af2f6fb925837d134614a80a7409b6996a9788d3333cc041abf81593b1760 Borrow the profile's original Serde operations array in its given order.
        fn operations(&self) -> Option<&[Value]> {
            self["operations"].as_array().map(Vec::as_slice)
        }

        // verus-boundary 6ff3d6de337bcd7c881802f90ece538312a3e46857962020ba45f277337d19fa Observe a single operation string from the original profile array.
        fn operation<'a>(&self, row: &'a Value) -> Option<&'a str> {
            row.as_str()
        }
    }

    impl super::FrontendRegistry for BTreeMap<String, Vec<Method>> {
        type Method = Method;

        // verus-boundary cbb2431e06949635807b504102ac27d17a3e99988d297abe9ac022aeb1162a97 Borrow the original method group by the exact selected operation name.
        fn group(&self, name: &str) -> Option<&[Method]> {
            self.get(name).map(Vec::as_slice)
        }

        // verus-boundary be2dce8a3a5849a0f2cdfb2e141f80852da6247e38d2668b3496096aa09309c7 Borrow the owner carried by the selected registration method.
        fn owner<'a>(&self, method: &'a Method) -> &'a str {
            &method.owner
        }
    }

    struct Snapshot {
        loaded: Loaded,
        build_owners: super::StringHashMap<String>,
        test_targets: BTreeMap<String, BTreeSet<String>>,
        jobs: BTreeMap<String, Value>,
        frontend_inputs: BTreeMap<String, Value>,
        frontend_owners: BTreeMap<String, BTreeSet<String>>,
        workflow: Value,
    }

    impl Snapshot {
        // verus-boundary ce9be779aa6328af01600ba10566d2d0a17d0ea6af3fce41b667afbf4a4b8de6 Read the pinned Git snapshot and deserialize the registered recipe.
        fn read(
            root: &Path,
            workflow_config: &str,
            source: &Identity,
            environment: &Environment,
        ) -> Result<Self, String> {
            let fixed = Committed::new(
                root,
                environment,
                &source.source_commit,
                &source.source_tree,
            )?;
            let read = |path: &str| crate::codec::json(&fixed.read(path)?);
            let loaded = Loaded::load_from(root, read)?;
            let projects = read(&loaded.recipe.projects)?;
            let (build_owners, test_targets, (workflow, jobs)) = super::snapshot_inputs(
                &projects,
                loaded.recipe.limits.unit_seconds,
                workflow_config,
                |projects, seconds| {
                    recipe::registration_view(root, "test-owners", projects, seconds)
                },
                read,
                |workflow_path| {
                    let mut workflow: Value =
                        serde_yaml_ng::from_slice(&fixed.read(workflow_path)?)
                            .map_err(|e| format!("invalid release workflow: {e}"))?;
                    let jobs = workflow
                        .as_object_mut()
                        .and_then(|workflow| workflow.get_mut("jobs"))
                        .map(Value::take)
                        .unwrap_or(Value::Null);
                    let jobs = serde_json::from_value(jobs)
                        .map_err(|e| format!("invalid release workflow jobs: {e}"))?;
                    Ok((workflow, jobs))
                },
            )?;
            let mut frontend_inputs = BTreeMap::new();
            let mut frontend_owners = BTreeMap::new();
            let frontends: Vec<_> = loaded
                .recipe
                .native_frontends
                .iter()
                .map(|(platform, frontend)| {
                    (platform.as_str(), frontend.bootstrap_profile.as_str())
                })
                .collect();
            for (platform, (inputs, owners)) in super::snapshot_frontends(&frontends, |path| {
                super::snapshot_frontend(
                    path,
                    loaded.recipe.limits.unit_seconds,
                    BTreeSet::new(),
                    read,
                    |projects, seconds| {
                        recipe::registration_view::<BTreeMap<String, Vec<Method>>>(
                            root,
                            "execution-methods",
                            projects,
                            seconds,
                        )
                    },
                    |profile, bindings, operations| serde_json::json!({"profile":profile,"bindings":bindings,"operations":operations}),
                )
            })? {
                frontend_inputs.insert(platform.to_owned(), inputs);
                frontend_owners.insert(platform.to_owned(), owners);
            }
            Ok(Self {
                loaded,
                frontend_inputs,
                frontend_owners,
                build_owners,
                test_targets,
                jobs,
                workflow,
            })
        }

        // verus-boundary b728689eac55e712db7e45b3ef6603c088bde0b009cdc9b4ef892b7a0a758bb6 Supply ordered map lookups and set intersections to source_affected.
        fn source_affected(
            &self,
            platform: &str,
            unit: &Unit,
            evidence: &Evidence,
        ) -> Result<bool, String> {
            let reached = &evidence.selection_explanation.closure.reached;
            let frontend = self
                .frontend_owners
                .get(platform)
                .map(|owners| !reached.is_disjoint(owners));
            super::source_affected(
                frontend,
                unit,
                |manifest| {
                    self.build_owners
                        .get(manifest)
                        .map(|owner| reached.contains(owner))
                },
                |operation| {
                    let method = self.loaded.actions.get(operation)?;
                    let targets = self.test_targets.get(&method.owner);
                    Some((reached.contains(&method.owner), targets))
                },
                |targets| !targets.is_disjoint(&evidence.global_selected),
            )
        }

        // verus-boundary b8867ed12dc18ec8e3decd35ab1547175c23ee73cc5b37d24aa6ad1af3ede180 Obtain the operation inputs and unit contract from the snapshot registry.
        fn contract(&self, platform: &str, unit: &Unit) -> Result<Value, String> {
            let recipe = &self.loaded.recipe;
            let job = recipe
                .native_jobs
                .get(platform)
                .and_then(|m| m.get(unit.id()))
                .ok_or("missing native unit binding")?;
            let frontend = recipe
                .native_frontends
                .get(platform)
                .ok_or("missing release frontend")?;
            let mut members = BTreeSet::new();
            for id in unit.needs() {
                members.insert(
                    self.loaded
                        .unit(id)?
                        .asset()
                        .ok_or("unit dependency does not produce an asset")?,
                );
            }
            if let Some(asset) = unit.asset() {
                members.insert(asset);
            }
            let staging: Vec<_> = self
                .loaded
                .staging
                .iter()
                .filter(|row| members.contains(row.asset.as_str()))
                .collect();
            Ok(serde_json::json!({
                "unit": unit, "action": unit.operation().and_then(|op| self.loaded.actions.get(op)),
                "declared_consumption": recipe.verification_consumers.get(unit.id()),
                "staging": staging, "tools": recipe.tools, "rust_toolchain": recipe.rust_toolchain,
                "rust_components": recipe.rust_components, "rust_incremental": recipe.rust_incremental,
                "job": self.jobs.get(job).ok_or("unregistered native unit job")?,
                "frontend_inputs": self.frontend_inputs[platform], "frontend": frontend, "frontend_job": self.jobs.get(&frontend.job).ok_or("unregistered frontend job")?,
                "limits": recipe.limits, "workflow": self.workflow,
            }))
        }
    }

    type Plan = super::Plan<BTreeSet<String>>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        collection: String,
        platform: String,
        current: Identity,
        previous: Option<Identity>,
        previous_package: Option<PreviousPackage>,
        #[serde(default)]
        intervening: Vec<InterveningLanding>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct PreviousPackage {
        selection: Selection,
        run: String,
        artifact: String,
        release: String,
    }

    /// 发布工作流提交和产品源码可以不同。只读固定运行及其实际生成的工作流。
    // verus-boundary b1bdcb934d02ee8f34541b7d878e5f13a78df409a515d36b9a610786f5dea00b Read JSON and supply the fixed Git reads for retained_workflow, promotion_artifact and public_preview.
    fn public_release(
        root: &Path,
        config: &crate::delivery::Config,
        previous: &Identity,
        original: &PreviousPackage,
        fixed: &Committed<'_>,
    ) -> Result<Value, String> {
        let selection = &original.selection;
        let run_id = selection.run_id.parse::<u64>().map_err(|e| e.to_string())?;
        let attempt = selection
            .attempt
            .parse::<u64>()
            .map_err(|e| e.to_string())?;
        let artifact_id = selection
            .artifact_id
            .parse::<u64>()
            .map_err(|e| e.to_string())?;
        if [run_id, attempt, artifact_id].contains(&0) {
            return Err("missing original package identity".into());
        }
        let promotion = config
            .promotion
            .as_ref()
            .ok_or("missing original workflow")?;
        let workflow: Value = crate::codec::json(&fixed.read(&promotion.workflow_config)?)?;
        let path = workflow["workflow_path"]
            .as_str()
            .ok_or("missing previous workflow path")?;
        let run = recipe::read_json(root, &original.run)?;
        let head = super::retained_workflow(
            attempt,
            run["run_attempt"].as_u64(),
            run["head_sha"].as_str(),
            run["head_branch"].as_str(),
            &config.publication.branch,
            &previous.source_commit,
            path,
            |published| {
                crate::delivery::promotion::verify_run(
                    &run,
                    &config.publication.repository,
                    promotion.workflow_id,
                    path,
                    run_id,
                    published,
                )
            },
            |head, path| fixed.read_at(head, path),
            |path| fixed.read(path),
        )?;
        let name = crate::delivery::promotion::artifact_name(
            &workflow,
            &selection.job,
            &selection.run_id,
            &selection.attempt,
        )?;
        let artifact = recipe::read_json(root, &original.artifact)?;
        if !crate::verified_recipe::delivery::promotion_artifact(
            artifact["id"].as_u64(),
            Some(artifact_id),
            artifact["expired"].as_bool(),
            artifact["size_in_bytes"].as_u64(),
            &[(artifact["workflow_run"]["id"].as_u64(), run_id)],
            &[
                (artifact["workflow_run"]["head_sha"].as_str(), head),
                (artifact["name"].as_str(), &name),
            ],
        ) {
            return Err("previous platform artifact differs from the fixed selection".into());
        }
        let release = recipe::read_json(root, &original.release)?;
        if !super::public_preview(
            release["draft"].as_bool(),
            release["prerelease"].as_bool(),
            release["tag_name"] == previous.version,
            release["target_commitish"] == previous.source_commit,
        ) {
            return Err("previous public Release identity differs".into());
        }
        Ok(release)
    }

    // verus-boundary 0189df78b54405b800259c481730675f5e34b3a36cd2a2e2bfd812f87b904543 Supply package and receipt reads to unit_source and original_frontend, project JSON for accept_original and store the accepted digest by job.
    fn retained_origins(
        root: &Path,
        config: &crate::delivery::Config,
        platform: &str,
        previous: &Identity,
        original: &PreviousPackage,
        jobs: &Plan,
        environment: &Environment,
        downloaded: Option<&crate::delivery::Package>,
    ) -> Result<BTreeMap<String, Value>, String> {
        let workflow = &config
            .promotion
            .as_ref()
            .ok_or("missing registered release workflow")?
            .workflow_config;
        let snapshot = Snapshot::read(root, workflow, previous, environment)?;
        let loaded = &snapshot.loaded;
        let package = downloaded
            .or_else(|| config.packages.get(platform))
            .ok_or("missing registered platform package")?;
        let bindings = loaded
            .recipe
            .native_jobs
            .get(platform)
            .ok_or("missing previous native jobs")?;
        let package_selection = &original.selection;
        if !super::delivery::text_fields(&[(
            bindings
                .get(&loaded.recipe.collector.id)
                .map(String::as_str),
            &package_selection.job,
        )]) {
            return Err("previous collector differs from the registered platform".into());
        }
        let report =
            crate::delivery::verify_package(root, loaded, package, package_selection, previous)?;
        let context = &report["context"];
        let (system, machine) = super::retained_platform(
            context["system"].as_str(),
            context["machine"].as_str(),
            &package.platform,
        )
        .ok_or("previous collector execution platform differs from its package")?;
        let native = crate::bootstrap::NativePlatform {
            system: system.into(),
            machine: machine.into(),
        };
        let fixed = Committed::new(
            root,
            environment,
            &previous.source_commit,
            &previous.source_tree,
        )?;
        let frontend = &loaded.recipe.native_frontends[platform];
        let release = public_release(root, config, previous, original, &fixed)?;
        let rows = release["assets"].as_array().map(|assets| {
            assets
                .iter()
                .map(|a| super::PublicAsset {
                    name: a["name"].as_str(),
                    state: a["state"].as_str(),
                    size: &a["size"],
                    digest: a["digest"].as_str(),
                })
                .collect::<Vec<_>>()
        });
        let files = report["package"]["assets"].as_object().map(|assets| {
            assets
                .values()
                .map(|a| super::PackagedAsset {
                    path: a["path"].as_str(),
                    size: &a["size"],
                    hash: a["sha256"].as_str(),
                })
                .collect::<Vec<_>>()
        });
        super::verify_assets(rows.as_deref(), files.as_deref())?;
        let parent = Lineage {
            kind: Kind::Github,
            job: package_selection.job.clone(),
            run_id: package_selection.run_id.clone(),
            attempt: package_selection.attempt.clone(),
        };
        let retained: BTreeMap<String, Origin> = match report.get("retained_origins") {
            Some(value) => serde_json::from_value(value.clone()).map_err(|e| e.to_string())?,
            None => BTreeMap::new(),
        };
        let retained_selections = retained
            .iter()
            .map(|(job, origin)| (job.clone(), origin.selection.clone()))
            .collect();
        let package_root = crate::files::no_symlink_parents(root, &package.directory)?;
        let input = receipt::original(&package_root, &report["dependency_input"])?;
        let selected = receipt::select_retained(
            loaded,
            recipe::Scope::Collect,
            &parent,
            &fs::read(input).map_err(|e| e.to_string())?,
            &retained_selections,
        )?;
        if !super::retained_fields(&[(&report["selected"], &serde_json::json!(selected.units))]) {
            return Err("platform collector selection differs from its original needs".into());
        }
        let rows: Vec<_> = loaded
            .recipe
            .units
            .iter()
            .map(|unit| (bindings[unit.id()].as_str(), unit))
            .collect();
        let checked = super::read_origins(
            BTreeMap::new(),
            &rows,
            &jobs.needs_original,
            |mut previous_sources, job, unit| {
                let selected: Selection =
                    serde_json::from_value(report["selected"][unit.id()].clone())
                        .map_err(|e| format!("invalid previous selection for {job}: {e}"))?;
                let inherited = retained.get(job).map(|origin| super::OriginPin {
                    source: (
                        &origin.release,
                        &origin.collector,
                        Some(origin.receipt_sha256.as_str()),
                    ),
                    selected: origin.selection == selected,
                    channel: &origin.release.channel,
                    job: &origin.collector.job,
                    run: &origin.collector.run_id,
                    commit: &origin.release.source_commit,
                    tree: &origin.release.source_tree,
                });
                let cache = &mut previous_sources;
                let (directory, (release, collector, pin), source_context, source_recipe) =
                    super::unit_source(
                        job,
                        &selected.job,
                        &selected.run_id,
                        &parent.job,
                        (
                            (previous, package_selection, None),
                            std::borrow::Cow::Borrowed(context),
                            loaded,
                        ),
                        inherited,
                        || {
                            crate::files::no_symlink_parents(
                                &package_root,
                                &format!("originals/{}", unit.id()),
                            )
                        },
                        |directory, (release, _, _)| {
                            let original =
                                recipe::read_json(directory, "receipt.json")?["context"].clone();
                            Ok(super::OriginalContext {
                                identity: original["release_identity"]
                                    == serde_json::json!(release),
                                commit: original["source_commit"] == release.source_commit,
                                tree: original["source_tree"] == release.source_tree,
                                system: original["system"] == context["system"],
                                machine: original["machine"] == context["machine"],
                                value: std::borrow::Cow::Owned(original),
                            })
                        },
                        move |commit, tree| {
                            let entry = cache.entry((commit.to_owned(), tree.to_owned()));
                            let recipe: &Loaded = match entry {
                                std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
                                std::collections::btree_map::Entry::Vacant(e) => {
                                    let fixed = Committed::new(root, environment, commit, tree)?;
                                    e.insert(Loaded::load_from(root, |path| {
                                        crate::codec::json(&fixed.read(path)?)
                                    })?)
                                }
                            };
                            Ok(recipe)
                        },
                    )?;
                let lineage = Lineage {
                    kind: Kind::Github,
                    job: collector.job.clone(),
                    run_id: collector.run_id.clone(),
                    attempt: collector.attempt.clone(),
                };
                let verified = receipt::read_at(
                    source_recipe,
                    directory,
                    &source_context,
                    &lineage,
                    unit,
                    &selected,
                    |directory, declared, source, selection| {
                        super::original_frontend(
                            &declared.job,
                            &frontend.job,
                            &release.source_commit,
                            &release.source_tree,
                            loaded.recipe.limits.unit_seconds,
                            |revision, seconds| {
                                crate::frontend::validate_producer_metadata(
                                    root, directory, declared, &native, source, selection,
                                    revision, seconds,
                                )
                            },
                        )
                    },
                )?;
                let declaration = &report["originals"][unit.id()]["receipt.json"];
                let receipt_sha256 = super::accept_original(
                    job,
                    pin,
                    declaration["path"].as_str(),
                    declaration["sha256"].as_str(),
                    &verified.sha256,
                    &verified,
                    unit.asset(),
                    |original, asset| {
                        let expected = &original.receipt["assets"][asset];
                        let packaged = &report["package"]["assets"][asset];
                        let used = &report["assets"][asset];
                        super::OriginalMember {
                            receipt: used["receipt_sha256"].as_str(),
                            selection: &used["selection"],
                            selected: serde_json::json!(selected),
                            identity: &used["identity"],
                            expected,
                            original: receipt::content(expected),
                            packaged: receipt::content(packaged),
                        }
                    },
                    |original| receipt::verify_consumption(loaded, original, &report["assets"]),
                )?;
                Ok((
                    previous_sources,
                    serde_json::json!({
                        "selection": selected, "receipt_sha256": receipt_sha256,
                        "release": release,
                        "collector": collector,
                    }),
                ))
            },
        )?;
        let origins: BTreeMap<_, _> = checked
            .into_iter()
            .map(|(job, value)| (job.to_owned(), value))
            .collect();
        if !recipe::ordered_members(
            &origins.keys().map(String::as_str).collect::<Vec<_>>(),
            &jobs
                .needs_original
                .iter()
                .map(String::as_str)
                .collect::<Vec<_>>(),
        ) {
            return Err("missing original job from previous release".into());
        }
        Ok(origins)
    }

    /// 从已发布的固定标签读取生产运行，并由原晋升读取器核对发布者及两个平台包。
    // verus-boundary 9af9c90956b57b50a3448c9e61bed4921677e1205541bfc98501b5de7112af13 Project the public JSON body into producer_link and pass its UTF-8 fields to the fixed snapshot and origin readers.
    fn prepare_previous(
        root: &Path,
        output: &Path,
        config: &crate::delivery::Config,
        previous: &Identity,
        environment: &Environment,
        commands: &mut impl crate::publication::Commands,
    ) -> Result<Option<crate::delivery::promotion::Prepared>, String> {
        if previous.channel != Channel::Preview
            || previous.verified_ci.is_none()
            || !crate::verified_recipe::delivery::name(previous.version.as_bytes())
        {
            return Err("expected a fixed preview release".into());
        }
        let registry = config
            .promotion
            .as_ref()
            .ok_or("missing registered preview workflow")?;
        let repository = &config.publication.repository;
        let Some(release) =
            crate::publication::existing_preview(commands, &config.publication, previous)?
        else {
            return Ok(None);
        };
        let body = release["body"].as_str().unwrap_or_default();
        let Some((run, attempt)) = super::producer_link(body.as_bytes(), repository.as_bytes())?
        else {
            return Ok(None);
        };
        let run = std::str::from_utf8(run).map_err(|_| "invalid preview producer link")?;
        let attempt = std::str::from_utf8(attempt).map_err(|_| "invalid preview producer link")?;
        let fixed = Committed::new(
            root,
            environment,
            &previous.source_commit,
            &previous.source_tree,
        )?;
        let read = |path: &str| crate::codec::json(&fixed.read(path)?);
        let loaded = Loaded::load_from(root, read)?;
        let workflow = read(&registry.workflow_config)?;
        crate::delivery::promotion::read_preview_origin(
            root, output, config, &loaded, previous, &workflow, run, attempt, commands,
        )
    }

    // verus-boundary 3bc8f773b5c517c7c0636a5b35d74538106ee3874d8137c1a79c79c5d99f7c75 Persist the original preview record on disk.
    fn store_record(
        root: &Path,
        output: &Path,
        name: &str,
        value: &Value,
    ) -> Result<String, String> {
        let file = output.join(name);
        let opened = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&file)
            .map_err(|e| e.to_string());
        super::write_then_finish(
            opened.map(|target| (target, file)),
            value,
            |(mut target, file), record| {
                serde_json::to_writer(&mut target, record).map_err(|e| e.to_string())?;
                Ok((target, file))
            },
            |(target, file)| {
                drop(target);
                file.strip_prefix(root)
                    .ok()
                    .and_then(Path::to_str)
                    .map(str::to_owned)
                    .ok_or("selection output outside checkout".into())
            },
        )
    }

    // verus-boundary 9c82fe4908c90b042dd3d04038595c781998ae07d0faa7fb0d3bbac07efc4f34 Read prior Git tag and tree objects and decode the previous identity.
    fn prior_tag(
        root: &Path,
        base: &str,
        environment: &Environment,
        commands: &mut impl crate::publication::Commands,
    ) -> Result<Option<Identity>, String> {
        let args = ["--no-replace-objects", "tag", "--points-at", base];
        let reply = commands.execute("git", &args.map(str::to_owned))?;
        if reply.exit != 0 {
            return Err("could not enumerate fixed predecessor tags".into());
        }
        let text = std::str::from_utf8(&reply.stdout).map_err(|e| e.to_string())?;
        let suffix = format!(".g{base}");
        let versions: Vec<_> = text.lines().collect();
        let Some(index) = super::prior_tag_index(&versions, &suffix) else {
            return Ok(None);
        };
        let version = versions[index];
        let (nonempty, run, attempt) = super::prior_fields(version.as_bytes(), suffix.as_bytes())?;
        let run = std::str::from_utf8(run).map_err(|e| e.to_string())?;
        let attempt = std::str::from_utf8(attempt).map_err(|e| e.to_string())?;
        let tree_reply = commands.execute(
            "git",
            &[
                "--no-replace-objects".into(),
                "rev-parse".into(),
                "--verify".into(),
                format!("{base}^{{tree}}"),
            ],
        )?;
        if tree_reply.exit != 0 {
            return Err("previous source tree unavailable".into());
        }
        let tree = std::str::from_utf8(&tree_reply.stdout)
            .map_err(|e| e.to_string())?
            .trim();
        let fixed = Committed::new(root, environment, base, tree)?;
        let loaded = Loaded::load_from(root, |p| crate::codec::json(&fixed.read(p)?))?;
        let mut original = environment.clone();
        original.insert("CHRONO_RELEASE_SOURCE".into(), base.into());
        original.insert("CHRONO_RELEASE_CI_RUN_ID".into(), run.into());
        original.insert("CHRONO_RELEASE_CI_ATTEMPT".into(), attempt.into());
        let id = crate::identity::resolve(&loaded.plan.version, base, tree, &original)?;
        super::prior_identity(&id.channel, &id.version, version, nonempty)?;
        Ok(Some(id))
    }

    /// 逐个沿落地原件给出的 base 寻址，只跨越没有发布使用方的提交。
    // verus-boundary f0cb98a81217dd9f58d4118e3c18437ca6a5effe50eed3e5cfe7fd24377de9dd Follow recorded GitHub runs and download the prior landing for the unaffected check.
    fn previous_release(
        root: &Path,
        output: &Path,
        config: &crate::publication::Config,
        evidence: Option<&Evidence>,
        environment: &Environment,
        mut commands: &mut impl crate::publication::Commands,
    ) -> Result<(Option<Identity>, Vec<InterveningLanding>), String> {
        let mut links = Vec::new();
        let mut visited = BTreeSet::new();
        let mut candidate = evidence.map(|impact| impact.base.clone());
        while let Some(head) = candidate {
            let (session, step) = super::discover_prior(
                &mut visited,
                &head,
                commands,
                |commands, head| {
                    let prior = prior_tag(root, head, environment, commands)?;
                    Ok((commands, prior))
                },
                |commands, head| {
                    let bridge = read_bridge(root, output, config, head, commands)?;
                    Ok((commands, bridge))
                },
            )?;
            commands = session;
            match step {
                super::PriorStep::Found(prior) => return Ok((Some(prior), links)),
                super::PriorStep::Advance((base, link)) => {
                    links.push(link);
                    candidate = Some(base);
                }
                super::PriorStep::Stop => break,
            }
        }
        Ok((None, Vec::new()))
    }

    // verus-boundary f68da609efe1f39f7ee284faffd51d32f67d46c4901142df6cb809cfbac36c47 Read the original GitHub landing run and its pinned collection using the given head.
    fn read_bridge(
        root: &Path,
        output: &Path,
        config: &crate::publication::Config,
        head: &str,
        commands: &mut impl crate::publication::Commands,
    ) -> Result<Option<(String, InterveningLanding)>, String> {
        let endpoint = format!(
            "repos/{}/actions/workflows/{}/runs?event=push&head_sha={head}&per_page=2",
            config.repository, config.workflow_id
        );
        let list = crate::publication::read_api(commands, endpoint)?;
        let Some((run, run_id, attempt)) = super::bridge_run(
            list["total_count"].as_u64(),
            list["workflow_runs"].as_array().map(Vec::as_slice),
            |row| {
                (
                    row["status"].as_str(),
                    row["conclusion"].as_str(),
                    row["id"].as_u64(),
                    row["run_attempt"].as_u64(),
                )
            },
        )?
        else {
            return Ok(None);
        };
        crate::publication::verify_landing_run(config, run, head, run_id, attempt)?;
        crate::delivery::load_origin(
            commands,
            run_id,
            attempt,
            |commands, run_id, attempt| {
                let directory = output.join(format!("landing-{run_id}-{attempt}"));
                let name = format!("chrono-collection-{run_id}-{attempt}");
                crate::delivery::promotion::download(
                    &config.repository,
                    run,
                    &name,
                    &directory,
                    None,
                    commands,
                )
                .map(|artifact| artifact.map(|_| directory))
            },
            |directory, run_id, attempt| {
                landing(&directory, &config.repository, run_id, attempt, head)
                    .map(|bridge| bridge.map(|bridge| (directory, bridge)))
            },
            |(directory, bridge), run_id, attempt| {
                super::bridge_target(bridge.unaffected(), bridge.base, run_id, attempt, || {
                    directory
                        .strip_prefix(root)
                        .map_err(|e| e.to_string())?
                        .to_str()
                        .map(str::to_owned)
                        .ok_or("invalid landing path".into())
                })
            },
        )
    }

    // verus-boundary 9d801180a062a46e5a6924da1c0126d3087df717cd2e309c5fd58a741aa13584 Supply platform snapshots and persist the workflow job selections.
    pub fn select_landing(
        root: &Path,
        output: &Path,
        config: &crate::delivery::Config,
        collection: &str,
        current: &Identity,
        environment: &Environment,
        commands: &mut impl crate::publication::Commands,
    ) -> Result<(), String> {
        let ci = current
            .verified_ci
            .as_ref()
            .ok_or("missing verified landing")?;
        let evidence = landing(
            &crate::files::no_symlink_parents(root, collection)?,
            &config.publication.repository,
            ci.run_id,
            ci.attempt,
            &current.source_commit,
        )?;
        let started_ns: u64 = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_nanos()
            .try_into()
            .map_err(|_| "invalid recovery start")?;
        let (prior, intervening) = previous_release(
            root,
            output,
            &config.publication,
            evidence.as_ref(),
            environment,
            commands,
        )?;
        let request = Request {
            collection: collection.into(),
            platform: String::new(),
            current: current.clone(),
            previous: prior,
            previous_package: None,
            intervening,
        };
        let platforms: Vec<_> = config.packages.keys().map(String::as_str).collect();
        let decisions = crate::delivery::read_inventory(&platforms, |platform| {
            plan(root, config, &request, platform, environment)
        })?;
        let origin = super::prepare_platform_reuse(&decisions, request.previous.as_ref(), |old| {
            prepare_previous(root, output, config, old, environment, commands)
        })?;
        super::write_selections(
            &decisions,
            BTreeSet::new(),
            |mut skipped, platform, decision| {
                let origins = super::prepare_reuse(true, origin.as_ref(), |prepared| {
                    let observation = &prepared.observation;
                    let selection = prepared.selections[platform].clone();
                    let (run, release, artifact) = super::write_package_records(
                        (&format!("{platform}-run.json"), &observation["run"]),
                        (
                            &format!("{platform}-public.json"),
                            &observation["verified_publication"]["release"],
                        ),
                        (
                            &format!("{platform}-artifact.json"),
                            &observation["package_artifacts"][platform],
                        ),
                        |name, value| store_record(root, output, name, value),
                    )?;
                    let metadata = PreviousPackage {
                        selection,
                        run,
                        release,
                        artifact,
                    };
                    retained_origins(
                        root,
                        config,
                        platform,
                        &prepared.identity,
                        &metadata,
                        decision,
                        environment,
                        Some(&prepared.packages[platform]),
                    )
                    .map(Some)
                })?
                .unwrap_or_default();
                let recovered: Vec<_> = origins.keys().map(String::as_str).collect();
                super::include_skipped(&mut skipped, &recovered);
                let report = serde_json::json!({
                    "schema":"chrono-release-preview-plan/v1","current":current,"previous":request.previous,
                    "platform":platform,"jobs":decision,"validated_originals":origins,
                    "recovery_started_ns":started_ns,
                });
                super::write_platform_selection(
                    &report,
                    &recovered,
                    |record| {
                        let prepared = origin.as_ref().ok_or("missing recovered package")?;
                        let directory = crate::files::no_symlink_parents(
                            root,
                            &prepared.packages[platform].directory,
                        )?;
                        store_record(root, &directory, "preview.json", record).map(|_| ())
                    },
                    |record| {
                        store_record(root, output, &format!("{platform}.json"), record).map(|_| ())
                    },
                )?;
                Ok(skipped)
            },
            |skipped| {
                store_record(root, output, "skipped.json", &serde_json::json!(skipped)).map(|_| ())
            },
        )
    }

    // verus-boundary 265338cfaf38b8946ecc68c381a795e149b3afeaab64ba8f8cc94bf32e5a3323 Serialize the selected preview plan and retained origins.
    pub fn write_plan(
        root: &Path,
        output: &Path,
        config_path: &str,
        request_path: &str,
        environment: &Environment,
    ) -> Result<(), String> {
        use std::io::Write;
        let config = serde_json::from_value(recipe::read_json(root, config_path)?)
            .map_err(|error| error.to_string())?;
        let request: Request = serde_json::from_value(recipe::read_json(root, request_path)?)
            .map_err(|error| error.to_string())?;
        let result = plan(root, &config, &request, &request.platform, environment)?;
        let originals = match super::package_for_plan(
            request.previous.as_ref(),
            request.previous_package.as_ref(),
            &result.needs_original,
        )? {
            Some((previous, package)) => retained_origins(
                root,
                &config,
                &request.platform,
                previous,
                package,
                &result,
                environment,
                None,
            )?,
            None => BTreeMap::new(),
        };
        let report = serde_json::json!({
            "schema": "chrono-release-preview-plan/v1", "current": request.current,
            "previous": request.previous, "platform": request.platform, "jobs": result,
            "intervening": request.intervening,
            "validated_originals": originals,
        });
        let parent = output.parent().ok_or("missing preview output directory")?;
        super::write_then_finish(
            tempfile::NamedTempFile::new_in(parent).map_err(|error| error.to_string()),
            &report,
            |mut staged, record| {
                serde_json::to_writer(staged.as_file_mut(), record)
                    .map_err(|error| error.to_string())?;
                Ok(staged)
            },
            |staged| {
                super::publish_plan(
                    staged,
                    output,
                    |mut staged| {
                        staged.flush().map_err(|error| error.to_string())?;
                        Ok(staged)
                    },
                    |staged, output| {
                        staged
                            .persist_noclobber(output)
                            .map_err(|error| error.to_string())?;
                        Ok(())
                    },
                )
            },
        )
    }

    // verus-boundary 8fff60b27aa3822f10c94703e489a5260305a37922ed7be8d6f3ed2624afee8d Read both committed registration views and project requires_build decisions onto native job names.
    fn plan(
        root: &Path,
        config: &crate::delivery::Config,
        request: &Request,
        platform: &str,
        environment: &Environment,
    ) -> Result<Plan, String> {
        let current = &request.current;
        if current.channel != Channel::Preview {
            return Err("component planning requires a preview identity".into());
        }
        let ci = current
            .verified_ci
            .as_ref()
            .ok_or("missing verified landing CI")?;
        let evidence = landing(
            &crate::files::no_symlink_parents(root, &request.collection)?,
            &config.publication.repository,
            ci.run_id,
            ci.attempt,
            &current.source_commit,
        )?;
        let predecessor = super::predecessor(
            &request.intervening,
            evidence.as_ref().map(|impact| impact.base.clone()),
            &mut BTreeSet::from([current.source_commit.clone()]),
            &mut Collections {
                root,
                repository: &config.publication.repository,
            },
        )?;
        let workflow_config = &config
            .promotion
            .as_ref()
            .ok_or("missing registered release workflow")?
            .workflow_config;
        let previous = request
            .previous
            .as_ref()
            .zip(evidence.as_ref())
            .filter(|(old, _)| {
                super::matching_predecessor(
                    old.channel == Channel::Preview,
                    &old.source_commit,
                    predecessor.as_deref().unwrap_or(""),
                )
            })
            .map(|(old, impact)| {
                Snapshot::read(root, workflow_config, old, environment)
                    .map(|snapshot| (snapshot, impact))
            })
            .transpose()?;
        let current = Snapshot::read(root, workflow_config, current, environment)?;
        let registered = current
            .loaded
            .recipe
            .native_jobs
            .get(platform)
            .ok_or("unregistered preview platform")?;
        let units = &current.loaded.recipe.units;
        let mut direct = BTreeSet::new();
        super::mark(
            units,
            |unit| {
                let Some((previous, impact)) = &previous else {
                    return Ok(true);
                };
                let Some(old) = super::prior_unit(&previous.loaded.recipe.units, unit.id()) else {
                    return Ok(true);
                };
                super::compare(
                    previous.loaded.recipe.native_jobs.contains_key(platform),
                    || current.source_affected(platform, unit, impact),
                    || previous.source_affected(platform, old, impact),
                    || Ok(previous.contract(platform, old)? == current.contract(platform, unit)?),
                )
            },
            &mut direct,
        )?;
        let mut plan = Plan {
            required: BTreeSet::new(),
            needs_original: BTreeSet::new(),
        };
        super::partition(
            units,
            |unit| registered.get(unit.id()).map(String::as_str),
            &direct,
            &mut plan.required,
            &mut plan.needs_original,
        )?;
        Ok(plan)
    }
}

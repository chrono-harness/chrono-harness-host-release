//! 收齐登记的平台原件后，复用 distribution assemble，再执行公开发布状态机。
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
use super::delivery as policy;
#[cfg(verus_keep_ghost)]
use super::execution;
#[cfg(verus_keep_ghost)]
use super::receipt;
#[cfg(verus_keep_ghost)]
use super::recipe;
#[cfg(verus_keep_ghost)]
use super::workflow_identity::Channel;
#[cfg(not(verus_keep_ghost))]
use crate::identity::Channel;
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::delivery as policy;

verus! {
/// The mathematical value of a decimal prefix, independent of machine width.
pub(crate) open spec fn decimal_value(bytes: Seq<u8>, end: nat) -> nat
    decreases end,
{
    if end == 0 { 0 } else {
        decimal_value(bytes, (end-1) as nat) * 10 + (bytes[end-1] - 48) as nat
    }
}

proof fn overflow_persists(bytes: Seq<u8>, start: nat, end: nat)
    requires start <= end <= bytes.len(), decimal_value(bytes,start) > u64::MAX,
    ensures decimal_value(bytes,end) > u64::MAX,
    decreases end-start,
{
    if end > start { overflow_persists(bytes,start,(end-1) as nat); }
}

pub(crate) open spec fn promotion_number(bytes: Seq<u8>) -> Option<u64> {
    let n = decimal_value(bytes,bytes.len());
    if policy::decimal(bytes,false) && n <= u64::MAX { Some(n as u64) } else { None }
}

/// Accumulate decimal digits without imposing the caller's spelling rules.
pub(crate) open spec fn unsigned_value(bytes: Seq<u8>) -> Option<u64> {
    let n = decimal_value(bytes, bytes.len());
    if bytes.len() > 0 && n <= u64::MAX
        && (forall|i: int| 0 <= i < bytes.len() ==> 48 <= #[trigger] bytes[i] <= 57)
    { Some(n as u64) } else { None }
}

pub(crate) fn parse_unsigned(bytes: &[u8]) -> (out: Option<u64>)
    ensures out == unsigned_value(bytes@),
{
    if bytes.len() == 0 { return None; }
    let mut n = 0u64;
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), bytes.len() > 0,
            forall|j: int| 0 <= j < i ==> 48 <= #[trigger] bytes[j] <= 57,
            n == decimal_value(bytes@,i as nat),
        decreases bytes.len()-i,
    {
        if bytes[i] < 48 || bytes[i] > 57 { return None; }
        let wide = n as u128 * 10 + (bytes[i] - 48) as u128;
        i += 1;
        assert(wide == decimal_value(bytes@,i as nat));
        if wide > u64::MAX as u128 {
            proof { overflow_persists(bytes@,i as nat,bytes@.len()); }
            return None;
        }
        n = wide as u64;
    }
    Some(n)
}

/// Delivery and promotion IDs require the canonical positive spelling.
pub(crate) fn parse_promotion_number(bytes: &[u8]) -> (out: Option<u64>)
    ensures out == promotion_number(bytes@),
{
    if !policy::decimal_text(bytes,false) { return None; }
    parse_unsigned(bytes)
}

/// Run, attempt and pinned artifact IDs share the original diagnostic.
pub(crate) fn promotion_positive(value: &str) -> (out: Result<u64, &'static str>)
    ensures out == match promotion_number(value.spec_bytes()) {
        Some(n) => Ok(n),
        None => Err("E_RELEASE_PROMOTION: explicit positive preview run and attempt required"),
    },
{
    parse_promotion_number(value.as_bytes())
        .ok_or("E_RELEASE_PROMOTION: explicit positive preview run and attempt required")
}

pub(crate) struct OriginRequest<'a> {
    pub workflow_id: u64,
    pub run_id: &'a str,
    pub attempt: &'a str,
    pub run_number: u64,
    pub attempt_number: u64,
    pub path: &'a str,
    pub publisher: &'a str,
}

/// The GET uses the original strings. The reply must match their numeric
/// values. An invalid identity takes precedence over missing workflow fields.
pub(crate) fn origin_request<'a>(workflow: Option<u64>, run_id: &'a str, attempt: &'a str,
    path: Option<&'a str>, publisher: Option<&'a str>) -> (out: Result<OriginRequest<'a>, &'static str>)
    ensures out == match (workflow,promotion_number(run_id.spec_bytes()),
        promotion_number(attempt.spec_bytes()),path,publisher) {
        (None,_,_,_,_) => Err("missing original workflow registration"),
        (_,None,_,_,_) | (_,_,None,_,_) =>
            Err("E_RELEASE_PROMOTION: explicit positive preview run and attempt required"),
        (_,_,_,None,_) => Err("E_RELEASE_PROMOTION: missing workflow path"),
        (_,_,_,_,None) => Err("E_RELEASE_PROMOTION: missing publisher"),
        (Some(workflow_id),Some(run_number),Some(attempt_number),Some(path),Some(publisher)) =>
            Ok(OriginRequest {workflow_id,run_id,attempt,run_number,attempt_number,path,publisher}),
    },
{
    let workflow_id = workflow.ok_or("missing original workflow registration")?;
    let run_number = promotion_positive(run_id)?;
    let attempt_number = promotion_positive(attempt)?;
    let path = path.ok_or("E_RELEASE_PROMOTION: missing workflow path")?;
    let publisher = publisher.ok_or("E_RELEASE_PROMOTION: missing publisher")?;
    Ok(OriginRequest { workflow_id,run_id,attempt,run_number,attempt_number,path,publisher })
}

/// Unlike job IDs, literal artifact prefixes do not admit dots.
pub(crate) open spec fn artifact_literal(bytes: Seq<u8>) -> bool {
    bytes.len() > 0 && forall|i:int| 0 <= i < bytes.len() ==>
        super::template_build::asset_byte(#[trigger] bytes[i])
}

fn literal_prefix(bytes: &[u8]) -> (ok: bool)
    ensures ok == artifact_literal(bytes@),
{
    if !policy::job_id(bytes) { return false; }
    for i in 0..bytes.len()
        invariant
            bytes.len() > 0,
            forall|j:int| 0 <= j < bytes.len() ==> policy::name_byte(#[trigger] bytes@[j]),
            forall|j:int| 0 <= j < i ==> super::template_build::asset_byte(#[trigger] bytes@[j]),
    {
        if bytes[i] == 46 { return false; }
    }
    true
}

pub(crate) open spec fn artifact_label(prefix: Option<&str>, run: &str, attempt: &str,
    result: Result<String,String>) -> bool {
    match prefix {
        None => result is Err && (result->Err_0)@ == "E_RELEASE_PROMOTION: missing artifact name"@,
        Some(p) => if !artifact_literal(p.spec_bytes()) {
            result is Err && (result->Err_0)@ ==
                "E_RELEASE_PROMOTION: artifact prefix must be an explicit literal name"@
        } else {
            result is Ok && (result->Ok_0)@ == p@ + "-"@ + run@ + "-"@ + attempt@
        },
    }
}

/// Resolve the job before projecting its prefix. A second match is ambiguous
/// even if only one of the two rows has a usable artifact name.
pub(crate) fn registered_artifact<'a,F:FnOnce(usize)->Option<&'a str>>(
    jobs: Option<&[Option<&str>]>, id: &str, run: &str, attempt: &str, prefix: F)
    -> (out: Result<String,String>)
    requires forall|i:usize| jobs matches Some(ids) && i < ids.len()
        && policy::text_pair((ids@[i as int],id))
        && (forall|j:int| 0 <= j < ids.len() && j != i ==> !policy::text_pair((#[trigger] ids@[j],id)))
        ==> #[trigger] prefix.requires((i,)),
    ensures match jobs {
        None => out is Err && (out->Err_0)@ == "E_RELEASE_PROMOTION: missing workflow jobs"@,
        Some(ids) => {
            let missing = forall|i:int| 0 <= i < ids.len() ==> !policy::text_pair((#[trigger] ids@[i],id));
            let duplicate = exists|i:int,j:int| 0 <= i < j < ids.len()
                && policy::text_pair((ids@[i],id)) && policy::text_pair((ids@[j],id));
            if missing || duplicate {
                out is Err && (out->Err_0)@ == "E_RELEASE_PROMOTION: missing or ambiguous registered job "@ + id@
            } else {
                exists|i:usize,p:Option<&str>| i < ids.len() && policy::text_pair((ids@[i as int],id))
                    && #[trigger] prefix.ensures((i,),p) && artifact_label(p,run,attempt,out)
            }
        },
    },
{
    let Some(ids) = jobs else {
        return Err("E_RELEASE_PROMOTION: missing workflow jobs".to_string());
    };
    let index = match policy::installation_asset(ids,id) {
        policy::NamedAsset::Found(i) => i,
        policy::NamedAsset::Missing | policy::NamedAsset::Duplicate => {
            let mut error = "E_RELEASE_PROMOTION: missing or ambiguous registered job ".to_string();
            error.push_str(id);
            return Err(error);
        },
    };
    let observed = prefix(index);
    assert(prefix.ensures((index,),observed));
    let Some(p) = observed else {
        return Err("E_RELEASE_PROMOTION: missing artifact name".to_string());
    };
    if !literal_prefix(p.as_bytes()) {
        return Err("E_RELEASE_PROMOTION: artifact prefix must be an explicit literal name".to_string());
    }
    let mut name = package_name(p,run);
    name.push_str("-");
    name.push_str(attempt);
    Ok(name)
}

/// The array length is absent for missing or non-array JSON. The other
/// observations describe its first row, never a search for a matching row.
pub(crate) struct ArtifactList<'a> {
    pub total: Option<u64>,
    pub rows: Option<usize>,
    pub id: Option<u64>,
    pub size: Option<u64>,
    pub expired: Option<bool>,
    pub name: Option<&'a str>,
    pub run: Option<u64>,
    pub head: Option<&'a str>,
}

pub(crate) struct ArtifactPin<'a> {
    pub name: &'a str,
    pub run: u64,
    pub head: &'a str,
    pub id: u64,
}

pub(crate) open spec fn live_artifact(a: &ArtifactList, name: &str, run: u64, head: &str,
    pin: Option<u64>) -> bool {
    policy::positive_spec(a.id) && policy::positive_spec(a.size) && a.expired == Some(false)
        && (pin is None || a.id == pin) && a.run == Some(run)
        && policy::text_pair((a.name,name)) && policy::text_pair((a.head,head))
}

/// The observed ID, not the optional request, fixes the second lookup.
fn artifact_id(a: &ArtifactList, name: &str, run: u64, head: &str, pin: Option<u64>)
    -> (out: Result<u64,&'static str>)
    ensures out == if live_artifact(a,name,run,head,pin) { Ok(a.id.unwrap()) }
        else { Err("E_RELEASE_PROMOTION: original artifact identity, expiry or selected producer differs") },
{
    if !policy::promotion_artifact(a.id,pin,a.expired,a.size,&[(a.run,run)],
        &[(a.name,name),(a.head,head)]) {
        return Err("E_RELEASE_PROMOTION: original artifact identity, expiry or selected producer differs");
    }
    Ok(a.id.unwrap())
}

/// Only the first lookup can report unavailability. Even an expired row
/// must belong to this name, run and head. Preserve JSON equality for a
/// non-string run head, before the original missing-head diagnostic.
pub(crate) fn select_artifact<'a>(a: &ArtifactList, name: &'a str, run: u64,
    head: Option<&'a str>, same_raw_head: bool, expected: Option<&str>)
    -> (out: Result<Option<ArtifactPin<'a>>,&'static str>)
    ensures out == if a.rows is None { Err("E_RELEASE_PROMOTION: missing artifacts") }
        else if (a.total == Some(0) && a.rows == Some(0)) ||
            (a.total == Some(1) && a.rows == Some(1) && a.expired == Some(true)
                && policy::text_pair((a.name,name)) && a.run == Some(run)
                && match head { Some(h) => policy::text_pair((a.head,h)), None => same_raw_head }) {
            Ok(None)
        } else if head is None { Err("E_RELEASE_PROMOTION: missing workflow head") }
        else if a.total != Some(1) || a.rows != Some(1) {
            Err("E_RELEASE_PROMOTION: original artifact is missing or ambiguous")
        } else {
            let pin = match expected { Some(s) => promotion_number(s.spec_bytes()), None => None };
            if expected is Some && pin is None {
                Err("E_RELEASE_PROMOTION: explicit positive preview run and attempt required")
            } else if live_artifact(a,name,run,head.unwrap(),pin) {
                Ok(Some(ArtifactPin {name,run,head:head.unwrap(),id:a.id.unwrap()}))
            } else { Err("E_RELEASE_PROMOTION: original artifact identity, expiry or selected producer differs") }
        },
{
    let rows = a.rows.ok_or("E_RELEASE_PROMOTION: missing artifacts")?;
    let unique = policy::single_original(a.total,rows);
    if (a.total == Some(0) && rows == 0) ||
        (unique && a.expired == Some(true) && policy::text_fields(&[(a.name,name)])
            && a.run == Some(run)
            && match head { Some(h) => policy::text_fields(&[(a.head,h)]), None => same_raw_head }) {
        return Ok(None);
    }
    let head = head.ok_or("E_RELEASE_PROMOTION: missing workflow head")?;
    if !unique { return Err("E_RELEASE_PROMOTION: original artifact is missing or ambiguous"); }
    let pin = match expected { Some(s) => Some(promotion_positive(s)?), None => None };
    let id = artifact_id(a,name,run,head,pin)?;
    Ok(Some(ArtifactPin {name,run,head,id}))
}

/// After a download, absence is an error. Identity errors precede changes
/// in other metadata. Only the original record is returned on success.
pub(crate) fn confirm_artifact<T>(first: ArtifactPin, a: &ArtifactList, same_record: bool, original: T)
    -> (out: Result<T,&'static str>)
    ensures out == if a.rows is None { Err("E_RELEASE_PROMOTION: missing artifacts") }
        else if a.total != Some(1) || a.rows != Some(1) {
            Err("E_RELEASE_PROMOTION: original artifact is missing or ambiguous")
        } else if !live_artifact(a,first.name,first.run,first.head,Some(first.id)) {
            Err("E_RELEASE_PROMOTION: original artifact identity, expiry or selected producer differs")
        } else if !same_record {
            Err("E_RELEASE_PROMOTION: original artifact metadata changed during download")
        } else { Ok(original) },
{
    let rows = a.rows.ok_or("E_RELEASE_PROMOTION: missing artifacts")?;
    if !policy::single_original(a.total,rows) {
        return Err("E_RELEASE_PROMOTION: original artifact is missing or ambiguous");
    }
    artifact_id(a,first.name,first.run,first.head,Some(first.id))?;
    if !same_record { return Err("E_RELEASE_PROMOTION: original artifact metadata changed during download"); }
    Ok(original)
}

pub(crate) fn artifact_run(occupied: bool, run: Option<u64>) -> (out: Result<u64,&'static str>)
    ensures out == if occupied { Err("E_RELEASE_PROMOTION: original download destination already exists") }
        else { match run { Some(id) => Ok(id), None => Err("E_RELEASE_PROMOTION: missing run ID") } },
{
    if occupied { return Err("E_RELEASE_PROMOTION: original download destination already exists"); }
    run.ok_or("E_RELEASE_PROMOTION: missing run ID")
}

/// Download by the selected run and name. A successful exit still needs
/// an output directory and a second lookup pinned to the first response.
pub(crate) fn transfer_artifact<'a,C,T,F,R>(first: Option<ArtifactPin<'a>>, session: C, fetch: F, read: R)
    -> (out: Result<Option<T>,String>)
    where F: FnOnce(C,u64,&'a str) -> Result<(C,bool),String>,
        R: FnOnce(C,ArtifactPin<'a>) -> Result<T,String>,
    requires
        first matches Some(p) ==> fetch.requires((session,p.run,p.name)),
        forall|p:ArtifactPin<'a>,c:C| first == Some(p) &&
            #[trigger] fetch.ensures((session,p.run,p.name),Ok((c,true))) ==> read.requires((c,p)),
    ensures match first {
        None => out == Ok(None),
        Some(p) =>
            (out matches Err(e) && fetch.ensures((session,p.run,p.name),Err(e))) ||
            exists|c:C,dir:bool| #[trigger] fetch.ensures((session,p.run,p.name),Ok((c,dir))) &&
                if !dir { out is Err && (out->Err_0)@ ==
                    "E_RELEASE_PROMOTION: original artifact download produced no directory"@ }
                else { (out matches Err(e) && read.ensures((c,p),Err(e))) ||
                    (out matches Ok(Some(value)) && read.ensures((c,p),Ok(value))) },
    },
{
    let Some(p) = first else { return Ok(None); };
    let result = fetch(session,p.run,p.name);
    assert(fetch.ensures((session,p.run,p.name),result));
    let (c,dir) = result?;
    assert(fetch.ensures((session,p.run,p.name),Ok((c,dir))));
    if !dir { return Err("E_RELEASE_PROMOTION: original artifact download produced no directory".to_string()); }
    let confirmed = read(c,p);
    assert(read.ensures((c,p),confirmed));
    Ok(Some(confirmed?))
}

/// Query the selected attempt even when a different attempt is the latest.
pub(crate) fn attempt_endpoint(repository: &str, run: &str, attempt: &str) -> (path: String)
    ensures path@ == "repos/"@ + repository@ + "/actions/runs/"@ + run@ + "/attempts/"@ + attempt@,
{
    let mut path = "repos/".to_string();
    path.push_str(repository);
    path.push_str("/actions/runs/");
    path.push_str(run);
    path.push_str("/attempts/");
    path.push_str(attempt);
    path
}

/// An unsuccessful attempt is unavailable only when it belongs to the
/// requested release run. A mismatched identity must reach verification.
pub(crate) fn unavailable(ids: &[(Option<u64>,u64);3], repository: Option<&str>, expected: &str,
    status: Option<&str>, conclusion: Option<&str>) -> (skip: bool)
    ensures skip == ((forall|i:int| 0 <= i < 3 ==> ids@[i].0 == Some(ids@[i].1))
        && policy::text_pair((repository,expected))
        && !(policy::text_pair((status,"completed")) && policy::text_pair((conclusion,"success")))),
{
    policy::number_fields(ids) && policy::text_fields(&[(repository,expected)])
        && !policy::text_fields(&[(status,"completed"),(conclusion,"success")])
}

pub(crate) fn preview_receipt(schema: bool, passed: bool, identity: bool,
    draft: Option<bool>, tag: bool, lineage: bool, preview: Option<bool>) -> (accepted: bool)
    ensures accepted == (schema && passed && identity && draft == Some(false) && tag
        && lineage && preview == Some(true)),
{
    publication_receipt(schema,passed,identity,false,false,draft,tag) && lineage && preview == Some(true)
}

/// Keep the same run and attempt across the three observations.
/// Absence and errors end the original's reads at the stage that returned them.
pub(crate) fn load_origin<I:Copy, C, R, P, T, E, F, G, H>(session:C, run:I, attempt:I,
    read:F, publication:G, inventory:H) -> (out:Result<Option<T>,E>)
    where F:FnOnce(C,I,I)->Result<Option<R>,E>,
        G:FnOnce(R,I,I)->Result<Option<P>,E>,
        H:FnOnce(P,I,I)->Result<Option<T>,E>,
    requires
        read.requires((session,run,attempt)),
        forall|r:R| read.ensures((session,run,attempt),Ok(Some(r))) ==>
            #[trigger] publication.requires((r,run,attempt)),
        forall|r:R,p:P| read.ensures((session,run,attempt),Ok(Some(r))) &&
            #[trigger] publication.ensures((r,run,attempt),Ok(Some(p))) ==>
            inventory.requires((p,run,attempt)),
    ensures
        (out == Ok(None) && read.ensures((session,run,attempt),Ok(None)))
        || (out matches Err(e) && read.ensures((session,run,attempt),Err(e)))
        || exists|r:R| #[trigger] read.ensures((session,run,attempt),Ok(Some(r))) && (
            (out == Ok(None) && publication.ensures((r,run,attempt),Ok(None)))
            || (out matches Err(e) && publication.ensures((r,run,attempt),Err(e)))
            || exists|p:P| #[trigger] publication.ensures((r,run,attempt),Ok(Some(p)))
                && inventory.ensures((p,run,attempt),out)),
{
    let first = read(session,run,attempt);
    assert(read.ensures((session,run,attempt),first));
    let Some(r) = first? else { return Ok(None); };
    assert(read.ensures((session,run,attempt),Ok(Some(r))));
    let second = publication(r,run,attempt);
    assert(publication.ensures((r,run,attempt),second));
    let Some(p) = second? else { return Ok(None); };
    assert(publication.ensures((r,run,attempt),Ok(Some(p))));
    inventory(p,run,attempt)
}

/// Require the same public release after reading the exact manifest,
/// every platform package and the upstream release record.
pub(crate) fn published_id(expected: Option<u64>, current: Option<u64>) -> (same: bool)
    ensures same == (expected is Some && expected == current && expected.unwrap() > 0),
{
    policy::positive(current) && expected == current
}

#[verifier::prophetic]
pub(crate) open spec fn asset_read<'a,A,E,F:Fn(&'a str)->Result<A,E>>(read:F, name:&'a str) -> bool {
    exists|value:A| #[trigger] read.ensures((name,),Ok(value))
}

/// The release inventory is sorted at the map boundary. Never open files
/// for a mismatched declaration. Every returned row keeps its declared name.
pub(crate) fn origin_assets<'a, A, E, F>(expected:&[&str], actual:&[&'a str], mismatch:E, read:F)
    -> (out:Result<Vec<(&'a str,A)>,E>)
    where F:Fn(&'a str)->Result<A,E>,
    requires forall|i:int| 0 <= i < actual.len() ==> #[trigger] read.requires((actual[i],)),
    ensures
        (actual.len() != expected.len() || (exists|i:int| 0 <= i < actual.len()
            && i < expected.len() && actual[i]@ != expected[i]@)) ==> out == Err(mismatch),
        out matches Ok(rows) ==> rows.len() == actual.len() == expected.len()
            && forall|i:int| 0 <= i < actual.len() ==> (#[trigger] rows@[i]).0 == actual[i]
                && actual[i]@ == expected[i]@ && read.ensures((actual[i],),Ok(rows@[i].1)),
        out matches Err(e) ==> (e == mismatch && (expected.len() != actual.len()
            || exists|i:int| 0 <= i < actual.len() && i < expected.len() && actual[i]@ != expected[i]@))
            || inventory_error(read,actual@,e),
{
    if !recipe::ordered_members(actual,expected) { return Err(mismatch); }
    read_inventory(actual,read)
}

#[verifier::prophetic]
pub(crate) open spec fn inventory_error<'a,A,E,F:Fn(&'a str)->Result<A,E>>(
    read:F, actual:Seq<&'a str>, error:E) -> bool {
    exists|i:int| 0 <= i < actual.len() && #[trigger] read.ensures((actual[i],),Err(error))
        && forall|j:int| 0 <= j < i ==> #[trigger] asset_read(read,actual[j])
}

/// Process the supplied map keys in order, stopping at the first error.
/// The current delivery already checked these keys against the recipe.
pub(crate) fn read_inventory<'a, A, E, F>(actual:&[&'a str], read:F)
    -> (out:Result<Vec<(&'a str,A)>,E>)
    where F:Fn(&'a str)->Result<A,E>,
    requires forall|i:int| 0 <= i < actual.len() ==> #[trigger] read.requires((actual[i],)),
    ensures match out {
        Ok(rows) => rows.len() == actual.len()
            && forall|i:int| 0 <= i < actual.len() ==> (#[trigger] rows@[i]).0 == actual[i]
                && read.ensures((actual[i],),Ok(rows@[i].1)),
        Err(e) => inventory_error(read,actual@,e),
    },
{
    let mut rows:Vec<(&'a str,A)> = Vec::new();
    let mut i = 0;
    while i < actual.len()
        invariant i <= actual.len(), rows.len() == i,
            forall|j:int| 0 <= j < actual.len() ==> #[trigger] read.requires((actual[j],)),
            forall|j:int| 0 <= j < rows.len() ==> (#[trigger] rows@[j]).0 == actual[j]
                && read.ensures((actual[j],),Ok(rows@[j].1)),
        decreases actual.len() - i,
    {
        let name=actual[i];
        let result=read(name);
        assert(read.ensures((actual[i as int],),result));
        let value = match result { Ok(asset) => asset, Err(e) => {
            assert forall|j:int| 0 <= j < i implies #[trigger] asset_read(read,actual[j]) by {
                assert(read.ensures((actual[j],),Ok(rows@[j].1)));
            }
            assert(read.ensures((actual[i as int],),Err(e)));
            assert(inventory_error(read,actual@,e));
            return Err(e);
        }};
        rows.push((name,value));
        i += 1;
    }
    Ok(rows)
}

/// The current source is fixed before this point. Only a stable release
/// may read the selected preview and its package inventory.
pub(crate) fn load_promotion<T,E,F>(channel:&Channel, prepare:F) -> (out:Result<Option<T>,E>)
    where F:FnOnce()->Result<T,E>,
    requires channel is Stable ==> prepare.requires(()),
    ensures match out {
        Ok(None) => !(channel is Stable),
        Ok(Some(p)) => channel is Stable && prepare.ensures((),Ok(p)),
        Err(e) => channel is Stable && prepare.ensures((),Err(e)),
    },
{
    if matches!(route(channel,true), Route::PromotePreview) {
        Ok(Some(prepare()?))
    } else {
        Ok(None)
    }
}

/// The recipe and package keys come from ordered maps. Check the names,
/// not just their number, before opening any source or package.
pub(crate) fn registered_delivery(schema:&str, platforms:&[&str], expected:&[&str], tools:&[&str])
    -> (ok:bool)
    ensures ok == (schema@ == "chrono-release-delivery/v1"@
        && platforms.len() == expected.len()
        && (forall|i:int| 0 <= i < platforms.len() ==> platforms[i]@ == expected[i]@)
        && tools.len() == 2 && tools[0]@ == "gh"@ && tools[1]@ == "git"@),
{
    delivery_inputs(str::eq(schema,"chrono-release-delivery/v1"),
        recipe::ordered_members(platforms,expected),recipe::ordered_members(tools,&["gh","git"]))
}

/// A promotion already pins the producer. Only a fresh package can
/// consult the current run. The verifier receives that exact selection.
pub(crate) fn selected_package<'a,S,T,E,F,V>(prior:Option<S>, job:&'a str, run:&'a str,
    attempt:&'a str, select:F, verify:V) -> (out:Result<T,E>)
    where F:FnOnce(&'a str,&'a str,&'a str)->Result<S,E>, V:FnOnce(S)->Result<T,E>,
    requires
        prior is None ==> select.requires((job,run,attempt)),
        forall|s:S| (prior == Some(s) || (prior is None && select.ensures((job,run,attempt),Ok(s))))
            ==> #[trigger] verify.requires((s,)),
    ensures match prior {
        Some(s) => verify.ensures((s,),out),
        None => (out matches Err(e) && select.ensures((job,run,attempt),Err(e)))
            || exists|s:S| #[trigger] select.ensures((job,run,attempt),Ok(s)) && verify.ensures((s,),out),
    },
{
    let selected = match prior {
        Some(s) => s,
        None => {
            let result = select(job,run,attempt);
            assert(select.ensures((job,run,attempt),result));
            result?
        },
    };
    verify(selected)
}

pub(crate) fn package_name(asset:&str, platform:&str) -> (out:String)
    ensures out@ == asset@ + "-"@ + platform@,
{
    let mut name = asset.to_string();
    name.push_str("-");
    name.push_str(platform);
    name
}

pub(crate) open spec fn header_size(from:Option<&str>) -> int {
    if from is Some { 5int } else { 1int }
}


pub(crate) open spec fn assemble_input(args:Seq<String>, offset:int, inputs:Seq<&str>, i:int) -> bool {
    args[offset+2*i]@ == "--input"@ && args[offset+2*i+1]@ == inputs[i]@
}

/// Keep each path as a separate argument, in package verification order.
/// Version substitution belongs exclusively to preview promotion.
pub(crate) fn assemble_args(from:Option<&str>, version:&str, inputs:&[&str], output:&str,
    repo:&str, curl:&str) -> (args:Vec<String>)
    ensures
        args@[0]@ == "assemble"@,
        args.len() == header_size(from) + 2*inputs.len() + 6,
        from matches Some(v) ==> args@[1]@ == "--from-version"@ && args@[2]@ == v@
            && args@[3]@ == "--version"@ && args@[4]@ == version@,
        forall|i:int| 0 <= i < inputs.len() ==>
            #[trigger] assemble_input(args@, header_size(from), inputs@, i),
        args@[args.len()-6]@ == "--output"@ && args@[args.len()-5]@ == output@,
        args@[args.len()-4]@ == "--base-url"@ && args@[args.len()-3]@
            == "https://github.com/"@ + repo@ + "/releases/download/"@ + version@,
        args@[args.len()-2]@ == "--curl"@ && args@[args.len()-1]@ == curl@,
{
    let mut args = vec!["assemble".to_string()];
    if let Some(v) = from {
        args.push("--from-version".to_string());
        args.push(v.to_string());
        args.push("--version".to_string());
        args.push(version.to_string());
    }
    let ghost prefix = args@;
    let mut i = 0;
    while i < inputs.len()
        invariant i <= inputs.len(), args.len() == prefix.len() + 2*i,
            args@.take(prefix.len() as int) == prefix,
            forall|j:int| 0 <= j < i ==> #[trigger] assemble_input(args@, prefix.len() as int, inputs@, j),
        decreases inputs.len() - i,
    {
        let ghost before = args@;
        args.push("--input".to_string());
        args.push(inputs[i].to_string());
        assert(args@.take(prefix.len() as int) =~= prefix);
        assert forall|j:int| 0 <= j <= i implies #[trigger] assemble_input(args@,prefix.len() as int,inputs@,j) by {
            if j < i { assert(assemble_input(before,prefix.len() as int,inputs@,j)); }
        }
        i += 1;
    }
    let ghost body = args@;
    assert(body[0] == prefix[0]);
    proof { if from is Some {
        assert(body[1] == prefix[1] && body[2] == prefix[2]);
        assert(body[3] == prefix[3] && body[4] == prefix[4]);
    } }
    let mut url = "https://github.com/".to_string();
    url.push_str(repo);
    url.push_str("/releases/download/");
    url.push_str(version);
    args.push("--output".to_string());
    args.push(output.to_string());
    args.push("--base-url".to_string());
    args.push(url);
    args.push("--curl".to_string());
    args.push(curl.to_string());
    assert forall|j:int| 0 <= j < inputs.len() implies
        #[trigger] assemble_input(args@,prefix.len() as int,inputs@,j) by {
        assert(assemble_input(body,prefix.len() as int,inputs@,j));
    }
    args
}

/// The JSON adapter supplies raw fields, including absent or mistyped ones.
pub(crate) fn assembled(fields:&[Option<&str>;3], version:&str, commit:&str, tree:&str,
    platforms:&[&str], expected:&[&str]) -> (ok:bool)
    ensures ok == (policy::text_pair((fields[0],version)) && policy::text_pair((fields[1],commit))
        && policy::text_pair((fields[2],tree)) && platforms.len() == expected.len()
        && forall|i:int| 0 <= i < platforms.len() ==> platforms[i]@ == expected[i]@),
{
    policy::text_fields(&[(fields[0],version),(fields[1],commit),(fields[2],tree)])
        && recipe::ordered_members(platforms,expected)
}

pub(crate) fn publication_route(channel:&Channel, commit:&str, tree:&str, current:&str, current_tree:&str)
    -> (r:Route)
    ensures
        (r is Reject) == (current@ != commit@ || current_tree@ != tree@),
        (r is AssembleOnly) == (current@ == commit@ && current_tree@ == tree@ && channel is Build),
        (r is PublishPreview) == (current@ == commit@ && current_tree@ == tree@ && channel is Preview),
        (r is PromotePreview) == (current@ == commit@ && current_tree@ == tree@ && channel is Stable),
{
    route(channel, str::eq(current,commit) && str::eq(current_tree,tree))
}


pub enum Route { AssembleOnly, PublishPreview, PromotePreview, Reject }

pub fn route(channel: &Channel, unchanged: bool) -> (r: Route)
    ensures
        (r is Reject) == !unchanged,
        (r is AssembleOnly) == (unchanged && channel is Build),
        (r is PublishPreview) == (unchanged && channel is Preview),
        (r is PromotePreview) == (unchanged && channel is Stable),
{
    if !unchanged { return Route::Reject; }
    match channel {
        Channel::Build => Route::AssembleOnly,
        Channel::Preview => Route::PublishPreview,
        Channel::Stable => Route::PromotePreview,
    }
}

pub fn manifest_matches(schema: bool, version: bool, commit: bool, tree: bool, members: bool,
    distribution: bool) -> (ok: bool)
    ensures ok == (schema && version && commit && tree && members && distribution),
{ schema && release_matches(version, commit, tree, members) && distribution }

pub fn release_matches(version: bool, commit: bool, tree: bool, platforms: bool) -> (ok: bool)
    ensures ok == (version && commit && tree && platforms),
{ version && commit && tree && platforms }

pub fn distribution_mode(mode: u64) -> (allowed: bool)
    ensures allowed == (mode <= 4095 && (mode & 73u64) != 0),
{ mode <= 0o7777 && mode & 0o111 != 0 }

pub fn delivery_inputs(schema: bool, platforms: bool, tools: bool) -> (ok: bool)
    ensures ok == (schema && platforms && tools),
{ schema && platforms && tools }

pub fn publication_receipt(schema: bool, passed: bool, identity: bool, build: bool,
    build_mode: bool, draft: Option<bool>, tag: bool) -> (accepted: bool)
    ensures accepted == (schema && passed && identity &&
        if build { build_mode } else { draft == Some(false) && tag }),
{
    schema && passed && identity && if build { build_mode } else { draft == Some(false) && tag }
}

pub fn process_receipt(no_failure: bool, no_signal: bool, same_exit: bool) -> (accepted: bool)
    ensures accepted == (no_failure && no_signal && same_exit),
{ no_failure && no_signal && same_exit }

pub(crate) open spec fn adoption_pair(args:Seq<String>, members:Seq<&str>, i:int) -> bool {
    args[7+2*i]@ == "--tool"@ && args[8+2*i]@ == members[i]@
}

/// Build adoption consumes the whole member set in the order supplied by
/// the sorted recipe projection. Each value occupies its own argument.
pub(crate) fn adoption_args(host:&str, manifest:&str, directory:&str, members:&[&str])
    -> (args:Vec<String>)
    ensures
        args.len() == 7 + 2 * members.len(),
        args@[0]@ == "adopt"@ && args@[1]@ == "--host-root"@ && args@[2]@ == host@,
        args@[3]@ == "--manifest"@ && args@[4]@ == manifest@,
        args@[5]@ == "--source-dir"@ && args@[6]@ == directory@,
        forall|i:int| 0 <= i < members.len() ==>
            #[trigger] adoption_pair(args@,members@,i),
{
    let mut args = vec!["adopt".to_string(),"--host-root".to_string(),host.to_string(),
        "--manifest".to_string(),manifest.to_string(),"--source-dir".to_string(),directory.to_string()];
    let ghost prefix = args@;
    let mut i = 0;
    while i < members.len()
        invariant i <= members.len(), args.len() == 7 + 2*i, args@.take(7) == prefix,
            forall|j:int| 0 <= j < i ==>
                #[trigger] adoption_pair(args@,members@,j),
        decreases members.len() - i,
    {
        let ghost previous = args@;
        args.push("--tool".to_string());
        args.push(members[i].to_string());
        assert(args@.take(7) =~= prefix);
        assert forall|j:int| 0 <= j <= i implies #[trigger] adoption_pair(args@,members@,j) by {
            if j < i { assert(adoption_pair(previous,members@,j)); }
        }
        i += 1;
    }
    args
}

/// A nonzero exit takes precedence over any output, even invalid text.
pub(crate) fn command_output<T,E,F:FnOnce(i32)->E>(reply:Result<(i32,T),E>, failure:F)
    -> (out:Result<T,E>)
    requires match reply { Ok((code,_)) => code != 0 ==> failure.requires((code,)), Err(_) => true },
    ensures match reply {
        Err(e) => out == Err(e),
        Ok((code,bytes)) => if code == 0 { out == Ok(bytes) }
            else { out matches Err(e) && failure.ensures((code,),e) },
    },
{
    let (code,bytes) = reply?;
    if code != 0 { return Err(failure(code)); }
    Ok(bytes)
}

/// The decimal grammar is shared with promotion, but the CLI diagnostic is not.
pub(crate) fn positive(value:&str) -> (out:Result<u64,&'static str>)
    ensures out == match promotion_number(value.spec_bytes()) {
        Some(n) => Ok(n),
        None => Err("E_RELEASE_DELIVERY: invalid run, attempt or artifact identity"),
    },
{
    parse_promotion_number(value.as_bytes())
        .ok_or("E_RELEASE_DELIVERY: invalid run, attempt or artifact identity")
}

pub(crate) fn delivery_numbers(run:&str, attempt:&str) -> (out:Result<(u64,u64),&'static str>)
    ensures out == match (promotion_number(run.spec_bytes()), promotion_number(attempt.spec_bytes())) {
        (Some(r),Some(a)) => Ok((r,a)),
        _ => Err("E_RELEASE_DELIVERY: invalid run, attempt or artifact identity"),
    },
{
    Ok((positive(run)?, positive(attempt)?))
}

/// Keep the current job and run checks ahead of attempt parsing. A prior
/// successful attempt is eligible. The artifact is parsed only afterwards.
pub(crate) fn selected_delivery<E,A,I>(result:Option<&str>, run:&str, selected:&str,
    limit:u64, attempt:A, artifact:I) -> (out:Result<bool,E>)
    where A:FnOnce()->Result<u64,E>, I:FnOnce()->Result<(),E>,
    requires
        policy::text_pair((result,"success")) && run@ == selected@ ==> attempt.requires(()),
        policy::text_pair((result,"success")) && run@ == selected@ &&
            (exists|n:u64| n <= limit && #[trigger] attempt.ensures((),Ok(n))) ==> artifact.requires(()),
    ensures
        if !policy::text_pair((result,"success")) || run@ != selected@ { out == Ok(false) }
        else {
            (out matches Err(e) && attempt.ensures((),Err(e))) ||
            exists|n:u64| #[trigger] attempt.ensures((),Ok(n)) &&
                if n > limit { out == Ok(false) }
                else { (out matches Err(e) && artifact.ensures((),Err(e))) ||
                    (artifact.ensures((),Ok(())) && out == Ok(true)) }
        },
{
    if !policy::text_fields(&[(result,"success")]) || !str::eq(run,selected) { return Ok(false); }
    let value = attempt();
    assert(attempt.ensures((),value));
    let n = value?;
    if n > limit { return Ok(false); }
    assert(attempt.ensures((),Ok(n)));
    artifact()?;
    Ok(true)
}

/// Missing output fields precede job eligibility. A complete but ineligible
/// row returns None so the caller can name the rejected job.
pub(crate) fn delivery_outputs<'a>(run:&str, attempt:&str, result:Option<&str>,
    artifact:Option<&'a str>, producer:Option<&'a str>, selected:Option<&'a str>)
    -> (out:Result<Option<(&'a str,&'a str,&'a str)>,&'static str>)
    ensures out == match (promotion_number(run.spec_bytes()), promotion_number(attempt.spec_bytes()),
        artifact,producer,selected) {
        (None,_,_,_,_) | (_,None,_,_,_) =>
            Err("E_RELEASE_DELIVERY: invalid run, attempt or artifact identity"),
        (_,_,None,_,_) => Err("E_RELEASE_DELIVERY: missing artifact_id"),
        (_,_,_,None,_) => Err("E_RELEASE_DELIVERY: missing run_id"),
        (_,_,_,_,None) => Err("E_RELEASE_DELIVERY: missing attempt"),
        (_,Some(limit),Some(id),Some(source),Some(which)) =>
            if !policy::text_pair((result,"success")) || source@ != run@ { Ok(None) }
            else { match promotion_number(which.spec_bytes()) {
                Some(n) if n > limit => Ok(None),
                Some(_) if promotion_number(id.spec_bytes()) is Some => Ok(Some((id,source,which))),
                _ => Err("E_RELEASE_DELIVERY: invalid run, attempt or artifact identity"),
            }},
    },
{
    let (_,limit) = delivery_numbers(run,attempt)?;
    let id = artifact.ok_or("E_RELEASE_DELIVERY: missing artifact_id")?;
    let source = producer.ok_or("E_RELEASE_DELIVERY: missing run_id")?;
    let which = selected.ok_or("E_RELEASE_DELIVERY: missing attempt")?;
    let eligible = selected_delivery(result,run,source,limit,
        || -> (r:Result<u64,&'static str>)
            ensures r == match promotion_number(which.spec_bytes()) {
                Some(n) => Ok(n),
                None => Err("E_RELEASE_DELIVERY: invalid run, attempt or artifact identity"),
            }
        { positive(which) },
        || -> (r:Result<(),&'static str>)
            ensures r == if promotion_number(id.spec_bytes()) is Some { Ok(()) }
                else { Err("E_RELEASE_DELIVERY: invalid run, attempt or artifact identity") }
        { positive(id)?; Ok(()) })?;
    if eligible { Ok(Some((id,source,which))) } else { Ok(None) }
}

/// The decoder trims only the two revision strings. Any bytes from status
/// signal a changed checkout. Never read a later result after an error.
pub(crate) fn delivery_source<C,Q,S>(session:C, revision:Q, status:S)
    -> (out:Result<(String,String),String>)
    where Q:Fn(C,&'static str)->Result<(C,String),String>, S:FnOnce(C)->Result<String,String>,
    requires
        revision.requires((session,"HEAD")),
        forall|c:C,commit:String| #[trigger] revision.ensures((session,"HEAD"),Ok((c,commit)))
            ==> revision.requires((c,"HEAD^{tree}")),
        forall|c:C,commit:String,d:C,tree:String| #[trigger] revision.ensures((session,"HEAD"),Ok((c,commit)))
            && #[trigger] revision.ensures((c,"HEAD^{tree}"),Ok((d,tree))) ==> status.requires((d,)),
    ensures
        (out matches Err(e) && revision.ensures((session,"HEAD"),Err(e))) ||
        exists|c:C,commit:String| #[trigger] revision.ensures((session,"HEAD"),Ok((c,commit))) && (
            (out matches Err(e) && revision.ensures((c,"HEAD^{tree}"),Err(e))) ||
            exists|d:C,tree:String| #[trigger] revision.ensures((c,"HEAD^{tree}"),Ok((d,tree))) && (
                (out matches Err(e) && status.ensures((d,),Err(e))) ||
                exists|s:String| #[trigger] status.ensures((d,),Ok(s)) &&
                    if s@.len() == 0 { out == Ok((commit,tree)) }
                    else { out is Err && (out->Err_0)@ == "E_RELEASE_DELIVERY: delivery requires fixed clean source"@ }
            )),
{
    let head = revision(session,"HEAD");
    assert(revision.ensures((session,"HEAD"),head));
    let (c,commit) = head?;
    assert(revision.ensures((session,"HEAD"),Ok((c,commit))));
    let observed = revision(c,"HEAD^{tree}");
    assert(revision.ensures((c,"HEAD^{tree}"),observed));
    let (d,tree) = observed?;
    assert(revision.ensures((c,"HEAD^{tree}"),Ok((d,tree))));
    let state = status(d);
    assert(status.ensures((d,),state));
    let changes = state?;
    assert(status.ensures((d,),Ok(changes)));
    if !changes.is_empty() { return Err("E_RELEASE_DELIVERY: delivery requires fixed clean source".to_string()); }
    Ok((commit,tree))
}

/// Compare strings exactly. In particular, a zero-padded attempt in a
/// receipt is not the selection emitted by a successful producer.
pub(crate) fn publication_lineage(github:bool, actual:&[&str;3], selected:&[&str;3])
    -> (ok:bool)
    ensures ok == (github && forall|i:int| 0 <= i < 3 ==> actual@[i]@ == selected@[i]@),
{
    github && recipe::ordered_members(actual,selected)
}

/// An installer error outranks any later source observation. On success,
/// both the commit and the tree must still name the original input.
pub(crate) fn finish_installation<T,F>(commit:&str, tree:&str, installed:Result<T,String>, read:F)
    -> (out:Result<T,String>)
    where F:FnOnce()->Result<(String,String),String>,
    requires installed is Ok ==> read.requires(()),
    ensures match installed {
        Err(e) => out == Err(e),
        Ok(value) => (out matches Err(e) && read.ensures((),Err(e))) ||
            exists|c:String,t:String| #[trigger] read.ensures((),Ok((c,t))) &&
                if c@ == commit@ && t@ == tree@ { out == Ok(value) }
                else { out is Err && (out->Err_0)@ == "E_RELEASE_DELIVERY: source changed during installation"@ },
    },
{
    let value = installed?;
    let observed = read();
    assert(read.ensures((),observed));
    let (current,current_tree) = observed?;
    assert(read.ensures((),Ok((current,current_tree))));
    if !str::eq(current.as_str(),commit) || !str::eq(current_tree.as_str(),tree) {
        return Err("E_RELEASE_DELIVERY: source changed during installation".to_string());
    }
    Ok(value)
}

/// Preview selection has no result payload. Every command needs a written
/// receipt for success. A write error must preserve any earlier failure.
pub(crate) fn finish_delivery<T,W>(outcome:Result<Option<T>,String>, write:W) -> (out:Result<i32,String>)
    where W:FnOnce(&'static str,Option<T>,Option<String>)->Result<(),String>,
    requires match outcome {
        Ok(value) => write.requires(("passed",value,None)),
        Err(first) => write.requires(("failed",None,Some(first))),
    },
    ensures match outcome {
        Ok(value) => exists|written:Result<(),String>|
            #[trigger] write.ensures(("passed",value,None),written) &&
            match written { Ok(_) => out == Ok(0i32), Err(io) => out == Err(io) },
        Err(first) => out is Err && exists|written:Result<(),String>|
            #[trigger] write.ensures(("failed",None,Some(first)),written) &&
            match written {
                Ok(_) => (out->Err_0)@ == first@,
                Err(io) => (out->Err_0)@ == first@ + "\nreceipt.json: "@ + io@,
            },
    },
{
    match outcome {
        Ok(value) => {
            let written = write("passed",value,None);
            assert(write.ensures(("passed",value,None),written));
            written?;
            Ok(0)
        }
        Err(first) => {
            let mut diagnostic = first.as_str().to_string();
            assert(diagnostic@ == first@);
            let written = write("failed",None,Some(first));
            assert(write.ensures(("failed",None,Some(first)),written));
            if let Err(io) = written {
                diagnostic.push_str("\nreceipt.json: ");
                diagnostic.push_str(io.as_str());
            }
            Err(diagnostic)
        }
    }
}

/// Environment decoding supplies an absent value for a missing or non-text key.
pub(crate) fn delivery_environment<'a>(value: Option<&'a str>, name: &str) -> (out:Result<&'a str,String>)
    ensures match value {
        Some(text) if text@.len() > 0 => out == Ok(text),
        _ => out is Err && out.unwrap_err()@ == "E_RELEASE_DELIVERY: missing "@ + name@,
    },
{
    if let Some(text) = value {
        if !text.is_empty() { return Ok(text); }
    }
    let mut message = "E_RELEASE_DELIVERY: missing ".to_string();
    message.push_str(name);
    Err(message)
}

/// Reserve the request slot even when encoding or writing fails. Only a
/// successful write makes that same path available to the command.
pub(crate) fn write_request<V,P,B,A,E,W,T>(next:&mut usize, value:V, path:A, encode:E, write:W, text:T)
    -> (out:Result<String,String>)
    where A:FnOnce(usize)->P, E:FnOnce(V)->Result<B,String>,
        W:FnOnce(&P,B)->Result<(),String>, T:FnOnce(P)->Result<String,String>,
    requires *old(next) < usize::MAX, path.requires((*old(next),)), encode.requires((value,)),
        forall|p:P,b:B| #[trigger] path.ensures((*old(next),),p) && #[trigger] encode.ensures((value,),Ok(b))
            ==> write.requires((&p,b)),
        forall|p:P,b:B| #[trigger] path.ensures((*old(next),),p) && #[trigger] encode.ensures((value,),Ok(b))
            && write.ensures((&p,b),Ok(())) ==> text.requires((p,)),
    ensures *final(next) == *old(next) + 1,
        (out matches Err(e) && encode.ensures((value,),Err(e)))
        || exists|p:P,b:B| #[trigger] path.ensures((*old(next),),p) && #[trigger] encode.ensures((value,),Ok(b)) && (
            (out matches Err(e) && write.ensures((&p,b),Err(e)))
            || (write.ensures((&p,b),Ok(())) && text.ensures((p,),out))),
{
    let target = path(*next);
    assert(path.ensures((*old(next),),target));
    *next += 1;
    let bytes = encode(value);
    assert(encode.ensures((value,),bytes));
    let bytes = bytes?;
    let written = write(&target,bytes);
    assert(write.ensures((&target,bytes),written));
    written?;
    text(target)
}

/// Workflow preflight publishes its identity or failure. Unlike the delivery
/// receipt, a workflow write error is itself the returned error.
pub(crate) fn record_workflow<I,W>(outcome:Result<I,String>, write:W) -> (out:Result<I,String>)
    where W:FnOnce(&'static str,Option<&I>,Option<&String>)->Result<(),String>,
    requires match outcome {
        Ok(value) => write.requires(("passed",Some(&value),None)),
        Err(error) => write.requires(("failed",None,Some(&error))),
    },
    ensures match outcome {
        Ok(value) => exists|written:Result<(),String>|
            #[trigger] write.ensures(("passed",Some(&value),None),written)
            && match written { Ok(()) => out == outcome, Err(error) => out == Err(error) },
        Err(failure) => exists|written:Result<(),String>|
            #[trigger] write.ensures(("failed",None,Some(&failure)),written)
            && match written { Ok(()) => out == outcome, Err(error) => out == Err(error) },
    },
{
    match &outcome {
        Ok(identity) => write("passed",Some(identity),None)?,
        Err(error) => write("failed",None,Some(error))?,
    }
    outcome
}

#[verifier::prophetic]
pub(crate) open spec fn release_fields<'a,F:Fn(&'static str)->Result<&'a str,String>>(
    keys:[&'static str;3], read:F, out:Result<[&'a str;3],String>) -> bool
{
    (out matches Err(e) && read.ensures((keys[0],),Err(e)))
    || exists|first:&'a str| #[trigger] read.ensures((keys[0],),Ok(first)) && (
        (out matches Err(e) && read.ensures((keys[1],),Err(e)))
        || exists|second:&'a str| #[trigger] read.ensures((keys[1],),Ok(second)) && match out {
            Err(e) => read.ensures((keys[2],),Err(e)),
            Ok(values) => values[0] == first && values[1] == second
                && read.ensures((keys[2],),Ok(values[2])),
        })
}

/// Read the configured names in order, stopping at the original first error.
fn read_release_fields<'a,F:Fn(&'static str)->Result<&'a str,String>>(keys:[&'static str;3], read:&F)
    -> (out:Result<[&'a str;3],String>)
    requires read.requires((keys[0],)),
        forall|first:&'a str| #[trigger] read.ensures((keys[0],),Ok(first)) ==> read.requires((keys[1],)),
        forall|first:&'a str,second:&'a str| #[trigger] read.ensures((keys[0],),Ok(first))
            && #[trigger] read.ensures((keys[1],),Ok(second)) ==> read.requires((keys[2],)),
    ensures release_fields(keys,*read,out),
{
    let first = read(keys[0]);
    assert(read.ensures((keys[0],),first));
    let first = first?;
    let second = read(keys[1]);
    assert(read.ensures((keys[1],),second));
    let second = second?;
    let third = read(keys[2]);
    assert(read.ensures((keys[2],),third));
    Ok([first,second,third?])
}

pub(crate) open spec fn lineage_keys() -> [&'static str;3] {
    ["CHRONO_RELEASE_RUN","CHRONO_RELEASE_ATTEMPT","CHRONO_RELEASE_JOB"]
}

/// Deliver and finish exactly once from the same complete publication lineage.
pub(crate) fn run_delivery<'a,S,T,F,D,W>(read:F, deliver:D, finish:W) -> (out:Result<i32,String>)
    where F:Fn(&'static str)->Result<&'a str,String>,
        D:FnOnce([&'a str;3])->(S,Result<T,String>),
        W:FnOnce(S,Result<Option<T>,String>)->Result<i32,String>,
    requires read.requires((lineage_keys()[0],)),
        forall|run:&'a str| #[trigger] read.ensures((lineage_keys()[0],),Ok(run))
            ==> read.requires((lineage_keys()[1],)),
        forall|run:&'a str,attempt:&'a str| #[trigger] read.ensures((lineage_keys()[0],),Ok(run))
            && #[trigger] read.ensures((lineage_keys()[1],),Ok(attempt)) ==> read.requires((lineage_keys()[2],)),
        forall|lineage:[&'a str;3]| #[trigger] release_fields(lineage_keys(),read,Ok(lineage))
            ==> deliver.requires((lineage,)),
        forall|lineage:[&'a str;3],s:S,result:Result<T,String>|
            #[trigger] release_fields(lineage_keys(),read,Ok(lineage)) && #[trigger] deliver.ensures((lineage,),(s,result))
            ==> finish.requires((s,match result { Ok(value) => Ok(Some(value)), Err(e) => Err(e) })),
    ensures (out matches Err(e) && release_fields(lineage_keys(),read,Err(e)))
        || exists|lineage:[&'a str;3],s:S,result:Result<T,String>|
            #[trigger] release_fields(lineage_keys(),read,Ok(lineage)) && #[trigger] deliver.ensures((lineage,),(s,result))
            && finish.ensures((s,match result { Ok(value) => Ok(Some(value)), Err(e) => Err(e) }),out),
{
    let lineage = read_release_fields(["CHRONO_RELEASE_RUN","CHRONO_RELEASE_ATTEMPT","CHRONO_RELEASE_JOB"],&read)?;
    assert(release_fields(lineage_keys(),read,Ok(lineage)));
    let delivery = deliver(lineage);
    assert(deliver.ensures((lineage,),delivery));
    let (session,outcome) = delivery;
    let receipt = match outcome { Ok(value) => Ok(Some(value)), Err(e) => Err(e) };
    finish(session,receipt)
}

/// An empty promotion input is present. Its spelling is checked by the
/// consumer of the original run or attempt, after earlier input checks.
pub(crate) fn promotion_environment<'a>(value:Option<&'a str>, key:&str) -> (out:Result<&'a str,String>)
    ensures match value {
        Some(value) => out == Ok(value),
        None => out is Err && out.unwrap_err()@ == "E_RELEASE_PROMOTION: missing "@ + key@,
    },
{
    match value {
        Some(value) => Ok(value),
        None => {
            let mut message = "E_RELEASE_PROMOTION: missing ".to_string();
            message.push_str(key);
            Err(message)
        },
    }
}

pub(crate) open spec fn promotion_keys() -> [&'static str;3] {
    ["CHRONO_RELEASE_PREVIEW_RUN","CHRONO_RELEASE_PREVIEW_ATTEMPT","CHRONO_RELEASE_RUN"]
}

pub(crate) open spec fn promotion_registration<'a>(channel:&Channel, registered:Option<(u64,&'a str)>,
    out:Result<&'a str,String>) -> bool
{
    if !(channel is Stable) {
        out is Err && out.unwrap_err()@ == "E_RELEASE_PROMOTION: only stable releases promote previews"@
    } else { match registered {
        None => out is Err && out.unwrap_err()@ == "E_RELEASE_PROMOTION: missing promotion registration"@,
        Some((0,_)) => out is Err && out.unwrap_err()@ == "E_RELEASE_PROMOTION: missing release workflow identity"@,
        Some((_,path)) => out == Ok(path),
    }}
}

fn promotion_path<'a>(channel:&Channel, registered:Option<(u64,&'a str)>) -> (out:Result<&'a str,String>)
    ensures promotion_registration(channel,registered,out),
{
    if !matches!(channel,Channel::Stable) {
        return Err("E_RELEASE_PROMOTION: only stable releases promote previews".to_string());
    }
    let Some((id,path)) = registered else {
        return Err("E_RELEASE_PROMOTION: missing promotion registration".to_string());
    };
    if id == 0 { return Err("E_RELEASE_PROMOTION: missing release workflow identity".to_string()); }
    Ok(path)
}

/// Read the declared workflow before the environment. An earlier run may
/// resolve a preview of the same source and admit its exact attempt reader.
pub(crate) fn prepare_promotion<'a,W,I,T,R,F,P,O>(channel:&Channel, registered:Option<(u64,&'a str)>,
    source:[&'a str;3], workflow:R, read:F, preview:P, origin:O) -> (out:Result<T,String>)
    where R:FnOnce(&'a str)->Result<W,String>, F:Fn(&'static str)->Result<&'a str,String>,
        P:FnOnce([&'a str;3])->Result<I,String>, O:FnOnce(W,I,&'a str,&'a str)->Result<Option<T>,String>,
    requires forall|path:&'a str| #[trigger] promotion_registration(channel,registered,Ok(path))
            ==> workflow.requires((path,)),
        forall|path:&'a str,w:W| #[trigger] promotion_registration(channel,registered,Ok(path))
            && #[trigger] workflow.ensures((path,),Ok(w)) ==> read.requires((promotion_keys()[0],)),
        forall|path:&'a str,w:W,run:&'a str| #[trigger] promotion_registration(channel,registered,Ok(path))
            && #[trigger] workflow.ensures((path,),Ok(w)) && #[trigger] read.ensures((promotion_keys()[0],),Ok(run))
            ==> read.requires((promotion_keys()[1],)),
        forall|path:&'a str,w:W,run:&'a str,attempt:&'a str| #[trigger] promotion_registration(channel,registered,Ok(path))
            && #[trigger] workflow.ensures((path,),Ok(w)) && #[trigger] read.ensures((promotion_keys()[0],),Ok(run))
            && #[trigger] read.ensures((promotion_keys()[1],),Ok(attempt)) ==> read.requires((promotion_keys()[2],)),
        forall|path:&'a str,w:W,ids:[&'a str;3]| #[trigger] promotion_registration(channel,registered,Ok(path))
            && #[trigger] workflow.ensures((path,),Ok(w)) && #[trigger] release_fields(promotion_keys(),read,Ok(ids))
            && ids[0]@ != ids[2]@ ==> preview.requires((source,)),
        forall|path:&'a str,w:W,ids:[&'a str;3],i:I| #[trigger] promotion_registration(channel,registered,Ok(path))
            && #[trigger] workflow.ensures((path,),Ok(w)) && #[trigger] release_fields(promotion_keys(),read,Ok(ids))
            && ids[0]@ != ids[2]@ && #[trigger] preview.ensures((source,),Ok(i)) ==> origin.requires((w,i,ids[0],ids[1])),
    ensures (out matches Err(e) && promotion_registration(channel,registered,Err(e)))
        || exists|path:&'a str| #[trigger] promotion_registration(channel,registered,Ok(path)) && (
            (out matches Err(e) && workflow.ensures((path,),Err(e)))
            || exists|w:W| #[trigger] workflow.ensures((path,),Ok(w)) && (
                (out matches Err(e) && release_fields(promotion_keys(),read,Err(e)))
                || exists|ids:[&'a str;3]| #[trigger] release_fields(promotion_keys(),read,Ok(ids)) && (
                    if ids[0]@ == ids[2]@ {
                        out matches Err(e) && e@ == "E_RELEASE_PROMOTION: preview must be a completed earlier run"@
                    } else {
                        (out matches Err(e) && preview.ensures((source,),Err(e)))
                        || exists|i:I,result:Result<Option<T>,String>| #[trigger] preview.ensures((source,),Ok(i))
                            && #[trigger] origin.ensures((w,i,ids[0],ids[1]),result) && match result {
                                Ok(Some(value)) => out == Ok(value),
                                Ok(None) => out matches Err(e) && e@
                                    == "E_RELEASE_PROMOTION: required original preview run or artifact is unavailable"@,
                                Err(e) => out == Err(e),
                            }
                    }))),
{
    let path = promotion_path(channel,registered)?;
    assert(promotion_registration(channel,registered,Ok(path)));
    let observed = workflow(path);
    assert(workflow.ensures((path,),observed));
    let document = observed?;
    let ids = read_release_fields(["CHRONO_RELEASE_PREVIEW_RUN","CHRONO_RELEASE_PREVIEW_ATTEMPT","CHRONO_RELEASE_RUN"],&read)?;
    assert(release_fields(promotion_keys(),read,Ok(ids)));
    if str::eq(ids[0],ids[2]) {
        return Err("E_RELEASE_PROMOTION: preview must be a completed earlier run".to_string());
    }
    let selected = preview(source);
    assert(preview.ensures((source,),selected));
    let selected = selected?;
    let readback = origin(document,selected,ids[0],ids[1]);
    assert(origin.ensures((document,selected,ids[0],ids[1]),readback));
    match readback {
        Ok(Some(value)) => Ok(value),
        Ok(None) => Err("E_RELEASE_PROMOTION: required original preview run or artifact is unavailable".to_string()),
        Err(error) => Err(error),
    }
}

/// Resolve the preview from the observed checkout before entering selection.
/// No collection read is authorized by an incomplete source or identity.
pub(crate) fn select_from_source<'a,C,I,T,S,R,P>(session:C, collection:&'a str, source:S, resolve:R, plan:P)
    -> (out:Result<Option<T>,String>)
    where S:FnOnce(C)->Result<(C,String,String),String>,
        R:FnOnce(String,String)->Result<I,String>,
        P:FnOnce(C,&'a str,I)->Result<(),String>,
    requires source.requires((session,)),
        forall|c:C,commit:String,tree:String| #[trigger] source.ensures((session,),Ok((c,commit,tree)))
            ==> resolve.requires((commit,tree)),
        forall|c:C,commit:String,tree:String,i:I| #[trigger] source.ensures((session,),Ok((c,commit,tree)))
            && #[trigger] resolve.ensures((commit,tree),Ok(i)) ==> plan.requires((c,collection,i)),
    ensures
        (out matches Err(e) && source.ensures((session,),Err(e)))
        || exists|c:C,commit:String,tree:String| #[trigger] source.ensures((session,),Ok((c,commit,tree))) && (
            (out matches Err(e) && resolve.ensures((commit,tree),Err(e)))
            || exists|i:I| #[trigger] resolve.ensures((commit,tree),Ok(i)) && match out {
                Err(e) => plan.ensures((c,collection,i),Err(e)),
                Ok(None) => plan.ensures((c,collection,i),Ok(())),
                _ => false,
            }),
{
    let observed = source(session);
    assert(source.ensures((session,),observed));
    let (session,commit,tree) = observed?;
    let identity = resolve(commit,tree);
    assert(resolve.ensures((commit,tree),identity));
    let identity = identity?;
    let planned = plan(session,collection,identity);
    assert(plan.ensures((session,collection,identity),planned));
    planned?;
    Ok(None)
}

/// Only the requested release may adopt these two fixed host paths.
pub(crate) fn adopted_host(version:&str, actual:Option<&str>, lock:Option<&str>,
    bootstrap:Option<&str>) -> (ok:bool)
    ensures ok == (policy::text_pair((actual,version))
        && policy::text_pair((lock,".chrono-harness/distribution.json"))
        && policy::text_pair((bootstrap,".chrono-harness/install.sh"))),
{
    policy::text_fields(&[(actual,version),(lock,".chrono-harness/distribution.json"),
        (bootstrap,".chrono-harness/install.sh")])
}

pub(crate) open spec fn installation_entry(row:(&str,Option<&str>), platform:&str) -> bool {
    row.1 is Some && row.1->Some_0@ == row.0@ + "-"@ + platform@
}

/// Check all declarations before opening even the first original.
pub(crate) fn installation_files(platform:&str, entries:&[(&str,Option<&str>)])
    -> (out:Option<Vec<String>>)
    ensures
        (out is Some) == (forall|i:int| 0 <= i < entries.len() ==>
            #[trigger] installation_entry(entries@[i],platform)),
        out matches Some(files) ==> files.len() == 2 + entries.len()
            && files@[0]@ == "release.json"@ && files@[1]@ == "install.sh"@
            && forall|i:int| 2 <= i < files.len() ==>
                (#[trigger] files@[i])@ == entries@[i-2].0@ + "-"@ + platform@,
{
    let mut names = vec!["release.json".to_string(),"install.sh".to_string()];
    let mut i = 0;
    while i < entries.len()
        invariant
            i <= entries.len(), names.len() == 2 + i,
            names@[0]@ == "release.json"@, names@[1]@ == "install.sh"@,
            forall|j:int| 0 <= j < i ==> #[trigger] installation_entry(entries@[j],platform),
            forall|j:int| 2 <= j < names.len() ==> (#[trigger] names@[j])@ == entries@[j-2].0@ + "-"@ + platform@,
        decreases entries.len() - i,
    {
        let (name,file) = entries[i];
        let expected = package_name(name,platform);
        if !policy::text_fields(&[(file,expected.as_str())]) {
            assert(!installation_entry(entries@[i as int],platform));
            return None;
        }
        assert(installation_entry(entries@[i as int],platform));
        names.push(expected);
        i += 1;
    }
    Some(names)
}

/// The local distribution returns the adoption record separately. A public
/// installer combines adoption and installation in its own output.
pub(crate) fn install_launcher<C,A,E,B,V,D>(channel:&Channel, session:C,
    adopt:B, validate:V, download:D) -> (out:Result<(C,&'static str),E>)
    where B:FnOnce(C)->Result<(C,A),E>, V:FnOnce(A)->Result<(),E>, D:FnOnce(C)->Result<C,E>,
    requires
        channel is Build ==> adopt.requires((session,)),
        forall|next:C,record:A| channel is Build && #[trigger] adopt.ensures((session,),Ok((next,record)))
            ==> validate.requires((record,)),
        !(channel is Build) ==> download.requires((session,)),
    ensures
        if channel is Build {
            (out matches Err(e) && adopt.ensures((session,),Err(e)))
            || exists|next:C,record:A| #[trigger] adopt.ensures((session,),Ok((next,record)))
                && ((out matches Err(e) && validate.ensures((record,),Err(e)))
                    || (validate.ensures((record,),Ok(())) && out == Ok((next,".chrono-harness/install.sh"))))
        } else {
            match out {
                Err(e) => download.ensures((session,),Err(e)),
                Ok((next,path)) => path@ == "install.sh"@ && download.ensures((session,),Ok(next)),
            }
        },
{
    match channel {
        Channel::Build => {
            let result = adopt(session);
            assert(adopt.ensures((session,),result));
            let (next,record) = result?;
            assert(adopt.ensures((session,),Ok((next,record))));
            validate(record)?;
            Ok((next,".chrono-harness/install.sh"))
        },
        _ => Ok((download(session)?,"install.sh")),
    }
}

/// JSON lines are projected by the caller. A bad JSON result takes priority
/// over later surplus output, including on the two-line public launcher.
#[verifier::prophetic]
pub(crate) open spec fn decoded<'a, T, D: FnOnce(&'a [u8]) -> Result<T, String>>(
    lines: Seq<&'a [u8]>, index: int, decode: D, out: Result<T, String>,
) -> bool {
    if index >= lines.len() {
        out is Err && (out->Err_0)@ == "missing installation stdout"@
    } else if index + 1 == lines.len() {
        decode.ensures((lines[index],), out)
    } else {
        (out is Err && decode.ensures((lines[index],), out)) ||
        (out is Err && (out->Err_0)@ == "E_RELEASE_DELIVERY: unexpected output after installation result"@
            && exists|v:T| decode.ensures((lines[index],), Ok(v)))
    }
}

pub(crate) fn installation_records<'a,T,A,D>(channel:&Channel, lines:&[&'a [u8]], adopt:A, decode:D)
    -> (out:Result<T,String>)
    where A:FnOnce(&'a [u8])->Result<(),String>, D:FnOnce(&'a [u8])->Result<T,String>,
    requires
        !(channel is Build) && lines.len() > 0 ==> adopt.requires((lines[0],)),
        forall|i:int| 0 <= i < lines.len() ==> #[trigger] decode.requires((lines[i],)),
    ensures
        if channel is Build { decoded(lines@,0,decode,out) }
        else if lines.len() == 0 { out is Err && (out->Err_0)@ == "missing adoption stdout"@ }
        else {
            (out is Err && adopt.ensures((lines[0],),Err((out->Err_0)))) ||
            (adopt.ensures((lines[0],),Ok(())) && decoded(lines@,1,decode,out))
        },
{
    let index:usize = match channel {
        Channel::Build => 0,
        _ => {
            if lines.is_empty() { return Err("missing adoption stdout".to_string()); }
            adopt(lines[0])?;
            1
        },
    };
    if lines.len() <= index { return Err("missing installation stdout".to_string()); }
    let parsed = decode(lines[index]);
    let value = parsed?;
    if lines.len() > index + 1 {
        assert(decode.ensures((lines[index as int],),Ok(value)));
        return Err("E_RELEASE_DELIVERY: unexpected output after installation result".to_string());
    }
    Ok(value)
}

/// Compare the sorted name projection, retaining the original row count so
/// a missing or non-string name cannot disappear during projection.
pub(crate) fn installation_inventory(fields:&[(Option<&str>,&str);5], count:usize,
    names:&[&str], members:&[&str]) -> (ok:bool)
    ensures ok == ((forall|i:int| 0 <= i < 5 ==> policy::text_pair(fields@[i]))
        && count == members.len() && names.len() == members.len()
        && forall|i:int| 0 <= i < names.len() ==> names@[i]@ == members@[i]@),
{
    policy::text_fields(fields) && count == members.len() && recipe::ordered_members(names,members)
}

/// Compare both independent declarations to the measured file. Do not
/// replace an existing mismatch with a later failure reading permissions.
pub(crate) fn installed_file<E, F:FnOnce()->Result<u32,E>>(
    path:&str, digest:&str, size:u64, row:(Option<&str>,Option<&str>,Option<u64>),
    asset:(Option<&str>,Option<u64>), mode:F) -> (out:Result<bool,E>)
    requires mode.requires(()),
    ensures
        if policy::text_pair((row.0,path)) && policy::text_pair((row.1,digest))
            && policy::text_pair((asset.0,digest)) && row.2 == Some(size) && asset.1 == Some(size) {
            match out {
                Err(e) => mode.ensures((),Err(e)),
                Ok(valid) => exists|bits:u32| mode.ensures((),Ok(bits)) && valid == (bits & 73u32 != 0),
            }
        } else { out == Ok(false) },
{
    let text = [(row.0,path),(row.1,digest),(asset.0,digest)];
    let sizes = [(row.2,size),(asset.1,size)];
    if !policy::text_fields(&text) || !policy::number_fields(&sizes) {
        proof {
            if !(forall|i:int| 0 <= i < 3 ==> policy::text_pair(text@[i])) {
                let i = choose|i:int| 0 <= i < 3 && !policy::text_pair(text@[i]);
                assert(i == 0 || i == 1 || i == 2);
            } else {
                let i = choose|i:int| 0 <= i < 2 && sizes@[i].0 != Some(sizes@[i].1);
                assert(i == 0 || i == 1);
            }
        }
        return Ok(false);
    }
    let bits = mode()?;
    Ok(bits & 0o111 != 0)
}

/// Read the two mandatory timestamps before checking the collector. Only
/// a passed unit with its original span may request the release identity.
pub(crate) fn collector_record<U,S>(start:Option<u64>, finish:Option<u64>,
    platform:Option<u64>, span:Option<u64>, unit_seconds:u64, platform_seconds:u64,
    schema:Option<&str>, status:Option<&str>, clear:bool, matched:bool, unit:U, source:S)
    -> (out:Result<(),String>)
    where U:FnOnce()->Result<bool,String>, S:FnOnce()->Result<bool,String>,
    requires start is Some && finish is Some ==> unit.requires(()),
        start is Some && finish is Some && unit.ensures((),Ok(true)) &&
            policy::text_pair((schema,"chrono-release-unit/v1")) &&
            policy::text_pair((status,"passed")) && clear && matched &&
            policy::original_window(start.unwrap(),finish.unwrap(),platform,span,unit_seconds,platform_seconds)
            ==> source.requires(()),
    ensures
        if start is None { out matches Err(e) && e@ == "E_RELEASE_DELIVERY: missing collector start"@ }
        else if finish is None { out matches Err(e) && e@ == "E_RELEASE_DELIVERY: missing collector finish"@ }
        else {
            let mismatch = out matches Err(e) &&
                e@ == "E_RELEASE_DELIVERY: collector source, identity, lineage or result mismatch"@;
            (out matches Err(e) && unit.ensures((),Err(e)))
            || exists|same:bool| #[trigger] unit.ensures((),Ok(same)) && (
                if policy::text_pair((schema,"chrono-release-unit/v1")) &&
                    policy::text_pair((status,"passed")) && clear && matched && same &&
                    policy::original_window(start.unwrap(),finish.unwrap(),platform,span,unit_seconds,platform_seconds) {
                    (out matches Err(e) && source.ensures((),Err(e))) ||
                    (source.ensures((),Ok(true)) && out == Ok(())) ||
                    (source.ensures((),Ok(false)) && mismatch)
                } else { mismatch })
        },
{
    let Some(begin) = start else { return Err("E_RELEASE_DELIVERY: missing collector start".to_string()); };
    let Some(end) = finish else { return Err("E_RELEASE_DELIVERY: missing collector finish".to_string()); };
    let same = unit()?;
    if !receipt::passed_unit(schema,status,clear,matched,same)
        || !policy::original_spans(begin,end,platform,span,unit_seconds,platform_seconds)
        || !source()? {
        return Err("E_RELEASE_DELIVERY: collector source, identity, lineage or result mismatch".to_string());
    }
    Ok(())
}

pub(crate) open spec fn same_inventory(actual:&[&str], expected:&[&str]) -> bool {
    actual.len() == expected.len() && forall|i:int| 0 <= i < actual.len()
        ==> actual@[i]@ == expected@[i]@
}

/// Only the selected platform can supply the members for the file pass.
/// Never let a later digest read mask a bad identity or inventory.
pub(crate) fn package_manifest<'a,F>(members:Option<&'a [&'a str]>, expected:&[&str],
    schema:Option<&str>, fields:&[Option<&str>;3], identity:&[&str;3],
    count:usize, recorded:Option<&str>, measure:F)
    -> (out:Result<&'a [&'a str],String>)
    where F:FnOnce()->Result<(String,u64),String>,
    requires members matches Some(keys) && same_inventory(keys,expected)
        && policy::text_pair((schema,"chrono-release/v1")) && count == 1
        && (forall|i:int| 0 <= i < 3 ==> policy::text_pair((fields@[i],identity@[i])))
        ==> measure.requires(()),
    ensures match members {
        None => out matches Err(e) && e@ == "E_RELEASE_DELIVERY: missing declared platform"@,
        Some(keys) => {
            let mismatch = out matches Err(e) &&
                e@ == "E_RELEASE_DELIVERY: platform package differs from the selected collector"@;
            if policy::text_pair((schema,"chrono-release/v1")) && count == 1 && same_inventory(keys,expected)
                && (forall|i:int| 0 <= i < 3 ==> policy::text_pair((fields@[i],identity@[i]))) {
                (out matches Err(e) && measure.ensures((),Err(e)))
                || exists|v:(String,u64)| #[trigger] measure.ensures((),Ok(v)) &&
                    (if recorded matches Some(s) && s@ == v.0@ { out == Ok(keys) } else { mismatch })
            } else { mismatch }
        },
    },
{
    let Some(keys) = members else { return Err("E_RELEASE_DELIVERY: missing declared platform".to_string()); };
    let bound = execution::package_matches(
        policy::text_fields(&[(schema,"chrono-release/v1")]),
        policy::text_fields(&[(fields[0],identity[0])]),
        policy::text_fields(&[(fields[1],identity[1])]),
        policy::text_fields(&[(fields[2],identity[2])]),count,members.is_some());
    assert forall|i:int| bound && 0 <= i < 3 implies policy::text_pair((fields@[i],identity@[i])) by {
        assert(i == 0 || i == 1 || i == 2);
    }
    if bound && recipe::ordered_members(keys,expected) {
        let measured = measure()?;
        if policy::text_fields(&[(recorded,measured.0.as_str())]) { return Ok(keys); }
    }
    Err("E_RELEASE_DELIVERY: platform package differs from the selected collector".to_string())
}

pub(crate) type AssetRecord<'a> = (Option<&'a str>,Option<&'a str>,Option<u64>);

pub(crate) open spec fn matches_file(row:AssetRecord, name:Seq<char>, digest:Seq<char>, size:u64) -> bool {
    (row.0 matches Some(path) && path@ == name)
        && (row.1 matches Some(hash) && hash@ == digest) && row.2 == Some(size)
}

/// Compare both records with one measurement at the generated name.
pub(crate) fn package_asset<F>(asset:&str, platform:&str, declared:AssetRecord,
    observed:AssetRecord, read:F) -> (out:Result<(),String>)
    where F:FnOnce(&str)->Result<(String,u64),String>,
    requires forall|s:&str| s@ == asset@ + "-"@ + platform@ ==> #[trigger] read.requires((s,)),
    ensures exists|s:&str| #[trigger] s@ == asset@ + "-"@ + platform@ && (
        (out matches Err(e) && read.ensures((s,),Err(e)))
        || exists|v:(String,u64)| #[trigger] read.ensures((s,),Ok(v)) && (
            if matches_file(declared,s@,v.0@,v.1) && matches_file(observed,s@,v.0@,v.1) {
                out == Ok(())
            } else { out matches Err(e) && e@ == "E_RELEASE_DELIVERY: platform asset differs: "@ + asset@ })),
{
    let name = package_name(asset,platform);
    let path = name.as_str();
    let result = read(path);
    assert(read.ensures((path,),result));
    let (sha,size) = result?;
    let text = [(declared.0,path),(observed.0,path),
        (declared.1,sha.as_str()),(observed.1,sha.as_str())];
    let sizes = [(declared.2,size),(observed.2,size)];
    if !policy::text_fields(&text) || !policy::number_fields(&sizes) {
        proof {
            if !(forall|i:int| 0 <= i < 4 ==> policy::text_pair(text@[i])) {
                let i = choose|i:int| 0 <= i < 4 && !policy::text_pair(text@[i]);
                assert(i == 0 || i == 1 || i == 2 || i == 3);
            } else {
                let i = choose|i:int| 0 <= i < 2 && sizes@[i].0 != Some(sizes@[i].1);
                assert(i == 0 || i == 1);
            }
        }
        let mut message = "E_RELEASE_DELIVERY: platform asset differs: ".to_string();
        message.push_str(asset);
        return Err(message);
    }
    Ok(())
}

#[verifier::prophetic]
pub(crate) open spec fn checked_rows<'a,T,F>(rows:&'a [T], check:F, out:Result<(),String>) -> bool
    where F:Fn(usize,&'a T)->Result<(),String>
{
    match out {
        Ok(()) => forall|i:usize| i < rows.len() ==>
            #[trigger] check.ensures((i,&rows[i as int]),Ok(())),
        Err(e) => exists|i:usize| i < rows.len()
            && #[trigger] check.ensures((i,&rows[i as int]),Err(e))
            && forall|j:usize| j < i ==> #[trigger] check.ensures((j,&rows[j as int]),Ok(())),
    }
}

/// A unit may have no files. An absent or malformed file map is different.
pub(crate) fn retained_files<'a,T,F>(files:Option<&'a [T]>, read:F) -> (out:Result<(),String>)
    where F:Fn(usize,&'a T)->Result<(),String>,
    requires files matches Some(rows) ==> forall|i:usize| i < rows.len()
        ==> #[trigger] read.requires((i,&rows[i as int])),
    ensures match files {
        None => out matches Err(e) && e@ == "E_RELEASE_DELIVERY: invalid retained originals"@,
        Some(rows) => checked_rows(rows,read,out),
    },
{
    let Some(rows) = files else { return Err("E_RELEASE_DELIVERY: invalid retained originals".to_string()); };
    recipe::check_rows(rows,read)
}

pub(crate) fn collector_process<F:Fn(&'static str)->Result<(),String>>(
    exit:Option<i64>, read:F) -> (out:Result<(),String>)
    requires exit == Some(0i64) ==> read.requires(("stdout",)),
        exit == Some(0i64) && read.ensures(("stdout",),Ok(())) ==> read.requires(("stderr",)),
    ensures if exit != Some(0i64) {
        out matches Err(e) && e@ == "E_RELEASE_DELIVERY: failed original collector process"@
    } else {
        (out is Err && read.ensures(("stdout",),out))
        || (read.ensures(("stdout",),Ok(())) && read.ensures(("stderr",),out))
    },
{
    if exit != Some(0) { return Err("E_RELEASE_DELIVERY: failed original collector process".to_string()); }
    read("stdout")?;
    read("stderr")
}

/// Validate the package in consumption order. A later malformed unit or
/// process cannot replace a failed read in the already selected prefix.
pub(crate) fn package_contents<'a,T,A,U,P>(assets:&'a [&'a str], asset:A,
    originals:Option<&'a [&'a str]>, needs:&[&str], unit:U, processes:Option<&'a [T]>, process:P)
    -> (out:Result<(),String>)
    where A:Fn(usize,&'a &'a str)->Result<(),String>, U:Fn(usize,&'a &'a str)->Result<(),String>,
        P:Fn(usize,&'a T)->Result<(),String>,
    requires
        forall|i:usize| i < assets.len() ==> #[trigger] asset.requires((i,&assets[i as int])),
        originals matches Some(ids) ==> forall|i:usize| i < ids.len()
            ==> #[trigger] unit.requires((i,&ids[i as int])),
        processes matches Some(rows) ==> forall|i:usize| i < rows.len()
            ==> #[trigger] process.requires((i,&rows[i as int])),
    ensures (out is Err && checked_rows(assets,asset,out))
        || (checked_rows(assets,asset,Ok(())) && match originals {
            None => out matches Err(e) && e@ == "E_RELEASE_DELIVERY: missing original receipts"@,
            Some(ids) => if !same_inventory(ids,needs) {
                out matches Err(e) && e@ == "E_RELEASE_DELIVERY: collector original membership differs"@
            } else {
                (out is Err && checked_rows(ids,unit,out))
                || (checked_rows(ids,unit,Ok(())) && match processes {
                    Some(rows) if rows.len() > 0 => checked_rows(rows,process,out),
                    _ => out matches Err(e) && e@ == "E_RELEASE_DELIVERY: missing collector processes"@,
                })
            },
        }),
{
    recipe::check_rows(assets,asset)?;
    let Some(ids) = originals else { return Err("E_RELEASE_DELIVERY: missing original receipts".to_string()); };
    if !recipe::ordered_members(ids,needs) {
        return Err("E_RELEASE_DELIVERY: collector original membership differs".to_string());
    }
    recipe::check_rows(ids,unit)?;
    match processes {
        Some(rows) if !rows.is_empty() => recipe::check_rows(rows,process),
        _ => Err("E_RELEASE_DELIVERY: missing collector processes".to_string()),
    }
}

pub fn canonical_positive(value: u64, canonical: bool) -> (valid: bool)
    ensures valid == (value > 0 && canonical),
{
    value > 0 && canonical
}
}

#[cfg(not(verus_keep_ghost))]
use crate::files::{file_identity, no_symlink_parents};
#[cfg(not(verus_keep_ghost))]
use crate::{
    execution::{self, Environment},
    identity,
    publication::{self, Commands, Reply},
    receipt,
    recipe::{self, Loaded},
};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsStr,
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Package {
    pub platform: String,
    pub directory: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    pub schema: String,
    pub publication: publication::Config,
    pub packages: BTreeMap<String, Package>,
    pub frontend: String,
    pub tools: BTreeMap<String, String>,
    pub curl: String,
    pub installation: Installation,
    pub promotion: Option<promotion::Config>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Installation {
    pub publisher: String,
    pub directory: String,
    pub shell: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 171c736e89658f451989bf0655be1067d8e8e1967e7af73133d2fc0841779e40 Format the delivery error reported by the CLI.
fn error(message: impl std::fmt::Display) -> String {
    format!("E_RELEASE_DELIVERY: {message}")
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary de08ddb1eb21792d487515bae1441ecd215bc4d19c6789d0d5ea1c16de326ef3 Read required JSON or environment text.
fn text<'a>(value: &'a Value, name: &str) -> Result<&'a str, String> {
    value[name]
        .as_str()
        .ok_or_else(|| error(format!("missing {name}")))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 39f6d596ebc2a9b1bb1affaec91d6b84e5f906fe917031482c81e7dd2bf2ea60 Read required JSON or environment text.
fn env<'a>(environment: &'a Environment, name: &str) -> Result<&'a str, String> {
    delivery_environment(
        environment.get(OsStr::new(name)).and_then(|v| v.to_str()),
        name,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 20c8043435249858334cc1bcf906c43acfa59848408c8efe244faf8cbd365002 Project the GitHub needs row into delivery_outputs and format the rejected job name.
pub fn select(
    job: &str,
    needs: &Value,
    run: &str,
    attempt: &str,
) -> Result<receipt::Selection, String> {
    let row = &needs[job];
    let outputs = &row["outputs"];
    let (artifact_id, run_id, attempt) = delivery_outputs(
        run,
        attempt,
        row["result"].as_str(),
        outputs["artifact_id"].as_str(),
        outputs["run_id"].as_str(),
        outputs["attempt"].as_str(),
    )?
    .ok_or_else(|| error(format!("current dependency cannot select {job}")))?;
    Ok(receipt::Selection {
        job: job.into(),
        artifact_id: artifact_id.into(),
        run_id: run_id.into(),
        attempt: attempt.into(),
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a09bb8f17c6387a2525a7392c97c730055e16cdf0334400d80a5f96c5cfd627f Project receipt and manifest fields, ordered map keys and values for collector_record, package_manifest and package_contents. Supply file measurements and original reads to package_asset, retained_files and collector_process.
pub fn verify_package(
    root: &Path,
    loaded: &Loaded,
    package: &Package,
    selected: &receipt::Selection,
    identity: &identity::Identity,
) -> Result<Value, String> {
    let directory = no_symlink_parents(root, &package.directory)?;
    let report = recipe::read_json(&directory, "receipt.json")?;
    let lineage: receipt::Lineage =
        serde_json::from_value(report["lineage"].clone()).map_err(error)?;
    let matched = publication_lineage(
        lineage.kind == receipt::Kind::Github,
        &[&lineage.job, &lineage.run_id, &lineage.attempt],
        &[&selected.job, &selected.run_id, &selected.attempt],
    );
    collector_record(
        report["started_ns"].as_u64(),
        report["finished_ns"].as_u64(),
        report["platform_started_ns"].as_u64(),
        report["platform_span_ns"].as_u64(),
        loaded.recipe.limits.unit_seconds,
        loaded.recipe.limits.platform_seconds,
        report["schema"].as_str(),
        report["status"].as_str(),
        report.get("failure") == Some(&Value::Null),
        matched,
        || Ok(report["unit"] == serde_json::to_value(&loaded.recipe.collector).map_err(error)?),
        || {
            Ok(receipt::bound_source(
                report["context"]["release_identity"]
                    == serde_json::to_value(identity).map_err(error)?,
                report["context"]["source_commit"] == identity.source_commit,
                report["context"]["source_tree"] == identity.source_tree,
            ))
        },
    )?;
    let release = recipe::read_json(&directory, "release.json")?;
    let platform = &release["platforms"][&package.platform];
    let members = platform
        .as_object()
        .map(|map| map.keys().map(String::as_str).collect::<Vec<_>>());
    let assets = package_manifest(
        members.as_deref(),
        &loaded
            .plan
            .assets
            .keys()
            .map(String::as_str)
            .collect::<Vec<_>>(),
        release["schema"].as_str(),
        &[
            release["version"].as_str(),
            release["source_commit"].as_str(),
            release["source_tree"].as_str(),
        ],
        &[
            &identity.version,
            &identity.source_commit,
            &identity.source_tree,
        ],
        release["platforms"].as_object().map_or(0, |p| p.len()),
        report["package"]["release_sha256"].as_str(),
        || file_identity(&directory.join("release.json")),
    )?;
    let originals = report["originals"]
        .as_object()
        .map(|map| map.keys().map(String::as_str).collect::<Vec<_>>());
    let needs = loaded
        .recipe
        .collector
        .needs
        .iter()
        .map(String::as_str)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect::<Vec<_>>();
    package_contents(
        assets,
        |_, &asset| {
            let declared = &platform[asset];
            let observed = &report["package"]["assets"][asset];
            package_asset(
                asset,
                &package.platform,
                (
                    declared["file"].as_str(),
                    declared["sha256"].as_str(),
                    declared["size"].as_u64(),
                ),
                (
                    observed["path"].as_str(),
                    observed["sha256"].as_str(),
                    observed["size"].as_u64(),
                ),
                |name| file_identity(&no_symlink_parents(&directory, name)?),
            )
        },
        originals.as_deref(),
        &needs,
        |_, &id| {
            let files = report["originals"][id]
                .as_object()
                .map(|map| map.values().collect::<Vec<_>>());
            retained_files(files.as_deref(), |_, declaration| {
                receipt::original(&directory.join("originals").join(id), declaration).map(|_| ())
            })
        },
        report["processes"].as_array().map(Vec::as_slice),
        |_, row| {
            collector_process(row["exit_code"].as_i64(), |stream| {
                receipt::original(&directory, &row[stream]).map(|_| ())
            })
        },
    )?;
    Ok(report)
}

#[cfg(not(verus_keep_ghost))]
struct Executor<'a> {
    root: &'a Path,
    output: &'a Path,
    environment: &'a Environment,
    tools: BTreeMap<String, PathBuf>,
    started: Instant,
    seconds: u64,
    report: Value,
    // Starts at zero. Only run -> perform -> publication::publish writes
    // bodies: one pending-tag lookup, at most one draft creation and at
    // most one final PATCH. Each body enters at slot 0, 1, or 2.
    bodies: usize,
}

#[cfg(not(verus_keep_ghost))]
impl Commands for Executor<'_> {
    // verus-boundary 8e5b145fe0c525b025efdfcc3879b37b309dccb2636f49bc11e28c5217fcb005 Run the delivery subprocess and return its original exit and response bytes.
    fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
        let tool = program;
        let program = if let Some(tool) = self.tools.get(program) {
            tool.clone()
        } else {
            let path = PathBuf::from(program);
            if !path.is_absolute() {
                return Err(error("undeclared delivery executable"));
            }
            path
        };
        let timeout = Duration::from_secs(self.seconds)
            .checked_sub(self.started.elapsed())
            .filter(|d| !d.is_zero())
            .ok_or_else(|| error("delivery span exhausted"))?;
        let environment = self
            .environment
            .iter()
            .filter(|(key, _)| key.as_os_str() != OsStr::new(crate::observed::DESCRIPTORS))
            .map(|(k, v)| {
                Ok((
                    k.to_str().ok_or("non UTF-8 environment key")?.into(),
                    v.to_str().ok_or("non UTF-8 environment value")?.into(),
                ))
            })
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        let spec = crate::observed::CommandSpec {
            program: program.to_str().ok_or("invalid delivery tool path")?.into(),
            args: args.to_vec(),
            env: environment,
            timeout_seconds: timeout.as_secs().saturating_add(1),
            output_limit_bytes: crate::observed::MAX_OUTPUT_BYTES,
        };
        let index = self.report["processes"]
            .as_array()
            .ok_or("invalid process list")?
            .len();
        let captured = crate::process::execute(
            self.root,
            &spec,
            self.output,
            index,
            timeout,
            std::io::stdout(),
            std::io::stderr(),
        )?;
        let mut original = captured.receipt("delivery", None);
        original["tool"] = json!(tool);
        self.report["processes"]
            .as_array_mut()
            .ok_or("invalid process list")?
            .push(original);
        if captured.auxiliary_failed() {
            return Err(error(
                "delivery process or original stream retention failed",
            ));
        }
        Ok(Reply {
            exit: captured
                .child_exit
                .ok_or("unknown delivery process result")?,
            stdout: captured.stdout.bytes,
        })
    }
    // verus-boundary c4e51a89d54a9e9817e6d02e42e4bbeed6007129103302726fd1d1b82cc0cc2c Supply the output path, JSON bytes, file write and path text to write_request.
    fn body(&mut self, value: &Value) -> Result<String, String> {
        write_request(
            &mut self.bodies,
            value,
            |index| self.output.join(format!("request-{index}.json")),
            |value| serde_json::to_vec(value).map_err(error),
            |path, bytes| fs::write(path, bytes).map_err(error),
            |path| {
                path.to_str()
                    .map(str::to_owned)
                    .ok_or_else(|| error("invalid request path"))
            },
        )
    }
}

/// frontend 在导出前使用现有发布执行器观察工作流，失败原流也归该 artifact 保管。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 91ea5baabf6f0a64669650908e3aaaf71ebaabb6290bf074d0aff598aa808fd2 Obtain the workflow identity observation and persist the workflow receipt selected by record_workflow.
pub(crate) fn workflow_preflight(
    root: &Path,
    output: &Path,
    loaded: &Loaded,
    workflow_path: &str,
    source_commit: &str,
    environment: &Environment,
) -> Result<identity::WorkflowIdentity, String> {
    let program = loaded
        .recipe
        .tools
        .get("git")
        .ok_or("missing release Git")?;
    let git = crate::files::resolve_program(root, program, Some(env(environment, "PATH")?))?;
    let mut executor = Executor {
        root,
        output,
        environment,
        tools: BTreeMap::from([("git".into(), git)]),
        started: Instant::now(),
        seconds: loaded.recipe.limits.unit_seconds,
        report: json!({"schema":"chrono-release-workflow/v1","status":"failed","processes":[]}),
        bodies: 0,
    };
    let outcome =
        identity::verify_workflow(workflow_path, source_commit, environment, &mut executor);
    record_workflow(outcome, |status, identity, failure| {
        executor.report["status"] = json!(status);
        if let Some(identity) = identity {
            executor.report["identity"] = serde_json::to_value(identity).map_err(error)?;
        }
        if let Some(failure) = failure {
            executor.report["failure"] = json!(failure);
        }
        fs::write(
            output.join("workflow.json"),
            serde_json::to_vec_pretty(&executor.report).map_err(error)?,
        )
        .map_err(error)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ed9ebeb0327bff8a0b35e5fc549b4062975715e78d596ff6cbe5873c2a744eeb Pass the command result and the original program name to command_output and its exit diagnostic.
fn checked(
    executor: &mut impl Commands,
    program: &str,
    args: &[String],
) -> Result<Vec<u8>, String> {
    let reply = executor.execute(program, args).map(|r| (r.exit, r.stdout));
    command_output(reply, |code| {
        error(format!("original {program} exited {code}"))
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b989a42ee5d94ccf08af034d34abfe4a16d8d249c0b8bdd58506dda00009f595 Query Git and decode UTF-8 for delivery_source. Trim only the revision strings.
fn source(executor: &mut impl Commands) -> Result<(String, String), String> {
    delivery_source(
        executor,
        |commands, revision| {
            let bytes = checked(commands, "git", &["rev-parse".into(), revision.into()])?;
            let text = String::from_utf8(bytes).map_err(error)?;
            Ok((commands, text.trim().to_owned()))
        },
        |commands| {
            let bytes = checked(
                commands,
                "git",
                &[
                    "status".into(),
                    "--porcelain".into(),
                    "--untracked-files=normal".into(),
                ],
            )?;
            String::from_utf8(bytes).map_err(error)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c7b4bf9ffbcffb3c2d0c891cbae2ef9400fcc279f5471e2132fe47c9f68ab8d7 Project ordered package and job bindings for registered_delivery, load_promotion, read_inventory and selected_package. Supply paths, external fields and Git observations for assemble_args, assembled, publication_route and delivery_numbers.
fn perform(
    root: &Path,
    output: &Path,
    config: &Config,
    loaded: &Loaded,
    environment: &Environment,
    [run, attempt]: [&str; 2],
    executor: &mut Executor<'_>,
) -> Result<Value, String> {
    config.publication.validate()?;
    let platforms = config
        .packages
        .keys()
        .map(String::as_str)
        .collect::<Vec<_>>();
    if !registered_delivery(
        &config.schema,
        &platforms,
        &loaded
            .recipe
            .native_jobs
            .keys()
            .map(String::as_str)
            .collect::<Vec<_>>(),
        &config.tools.keys().map(String::as_str).collect::<Vec<_>>(),
    ) {
        return Err(error("delivery platform or tool registration mismatch"));
    }
    let (commit, tree) = source(executor)?;
    let identity = identity::resolve(&loaded.plan.version, &commit, &tree, environment)?;
    executor.report["identity"] = serde_json::to_value(&identity).map_err(error)?;
    let needs = crate::codec::json(env(environment, "CHRONO_RELEASE_DEPENDENCIES")?.as_bytes())?;
    executor.report["dependencies"] = needs.clone();
    let declared = loaded
        .recipe
        .native_frontends
        .get(&config.frontend)
        .ok_or("missing delivery frontend")?;
    let selected = select(&declared.job, &needs, run, attempt)?;
    crate::frontend::validate(
        root,
        &no_symlink_parents(root, &declared.directory)?,
        declared,
        &crate::bootstrap::native_platform(loaded.recipe.limits.unit_seconds)?,
        &crate::bootstrap::SourceObservation {
            commit: Some(commit.clone()),
            tree: Some(tree.clone()),
            dirty: Some(false),
            error: None,
        },
        &selected,
        Some(&std::env::current_exe().map_err(error)?),
        loaded.recipe.limits.unit_seconds,
    )?;
    let promoted = load_promotion(&identity.channel, || {
        promotion::prepare(
            root,
            output,
            config,
            loaded,
            &identity,
            environment,
            executor,
        )
    })?;
    if let Some(origin) = &promoted {
        executor.report["promotion"] = origin.observation.clone();
    }
    let package_identity = promoted.as_ref().map_or(&identity, |p| &p.identity);
    let packages = promoted.as_ref().map_or(&config.packages, |p| &p.packages);
    let rows = read_inventory(&platforms, |native| -> Result<_, String> {
        let package = &packages[native];
        let job = &loaded.recipe.native_jobs[native][&loaded.recipe.collector.id];
        let report = selected_package(
            promoted.as_ref().map(|p| p.selections[native].clone()),
            job,
            run,
            attempt,
            |job, run, attempt| select(job, &needs, run, attempt),
            |selection| verify_package(root, loaded, package, &selection, package_identity),
        )?;
        Ok((report, no_symlink_parents(root, &package.directory)?))
    })?;
    let mut inputs = Vec::new();
    let mut reports = BTreeMap::new();
    for (native, (report, path)) in rows {
        reports.insert(native, report);
        inputs.push(path);
    }
    executor.report["selected"] = json!(
        reports
            .iter()
            .map(|(native, report)| (
                *native,
                json!({"lineage":report["lineage"],"package":report["package"]})
            ))
            .collect::<BTreeMap<_, _>>()
    );
    let native = packages
        .get(&config.frontend)
        .ok_or("missing native assembly package")?;
    let directory = no_symlink_parents(root, &native.directory)?;
    let name = package_name(&loaded.recipe.collector.package_asset, &native.platform);
    let program = no_symlink_parents(&directory, &name)?;
    let mode = reports[config.frontend.as_str()]["package"]["assets"]
        [&loaded.recipe.collector.package_asset]["mode"]
        .as_u64()
        .filter(|m| distribution_mode(*m))
        .ok_or("invalid distribution mode")?;
    fs::set_permissions(&program, fs::Permissions::from_mode(mode as u32)).map_err(error)?;
    let combined = output.join("release");
    let inputs = inputs
        .iter()
        .map(|p| p.to_str().ok_or("invalid package path"))
        .collect::<Result<Vec<_>, _>>()?;
    let args = assemble_args(
        promoted.as_ref().map(|p| p.identity.version.as_str()),
        &identity.version,
        &inputs,
        combined.to_str().ok_or("invalid release output")?,
        &config.publication.repository,
        &config.curl,
    );
    checked(
        executor,
        program.to_str().ok_or("invalid distribution executable")?,
        &args,
    )?;
    let release = recipe::read_json(&combined, "release.json")?;
    let actual = release["platforms"]
        .as_object()
        .ok_or("missing combined platforms")?
        .keys()
        .map(String::as_str)
        .collect::<BTreeSet<_>>();
    let expected = config
        .packages
        .values()
        .map(|p| p.platform.as_str())
        .collect::<BTreeSet<_>>();
    if !assembled(
        &[
            release["version"].as_str(),
            release["source_commit"].as_str(),
            release["source_tree"].as_str(),
        ],
        &identity.version,
        &commit,
        &tree,
        &actual.into_iter().collect::<Vec<_>>(),
        &expected.into_iter().collect::<Vec<_>>(),
    ) {
        return Err(error("assembled release identity mismatch"));
    }
    let mut names = BTreeSet::from(["release.json".to_owned(), "install.sh".to_owned()]);
    for package in config.packages.values() {
        for asset in loaded.plan.assets.keys() {
            names.insert(package_name(asset, &package.platform));
        }
    }
    let mut assets = BTreeMap::new();
    for name in names {
        let path = no_symlink_parents(&combined, &name)?;
        let (sha256, size) = file_identity(&path)?;
        assets.insert(
            name,
            publication::Asset {
                path: path.to_str().ok_or("invalid upload path")?.into(),
                sha256,
                size,
            },
        );
    }
    let (current, current_tree) = source(executor)?;
    match publication_route(&identity.channel, &commit, &tree, &current, &current_tree) {
        Route::Reject => Err(error("source changed before publication")),
        Route::AssembleOnly => Ok(json!({"mode":"build","identity":identity,"assets":assets})),
        Route::PublishPreview | Route::PromotePreview => {
            let (run, attempt) = delivery_numbers(run, attempt)?;
            publication::publish(
                &config.publication,
                &identity,
                &assets,
                run,
                attempt,
                executor,
            )
        }
    }
}

#[cfg(not(verus_keep_ghost))]
/// 自动预发布从固定落地集合选择组件。读取远端所用的 Git、gh 和原流沿用发布执行器。
// verus-boundary 6b17d97d5acb5c446797155d6cc4a3f4deb092679cecbb5af13d4d862460e76d Supply the selected preview and workflow environment to the command and record the outcome without a result payload.
pub fn select_preview(
    root: &Path,
    output: &Path,
    config_path: &str,
    collection: &str,
    environment: &Environment,
) -> Result<i32, String> {
    let root = fs::canonicalize(root).map_err(error)?;
    let loaded = Loaded::load(&root)?;
    let config: Config =
        serde_json::from_value(recipe::read_json(&root, config_path)?).map_err(error)?;
    config.publication.validate()?;
    let output = crate::files::no_symlink_parents(
        &root,
        output.to_str().ok_or("invalid selection output path")?,
    )?;
    fs::create_dir_all(output.parent().ok_or("missing selection parent")?).map_err(error)?;
    fs::create_dir(&output).map_err(error)?;
    let tools = config
        .tools
        .iter()
        .map(|(key, program)| {
            Ok((
                key.clone(),
                crate::files::resolve_program(&root, program, Some(env(environment, "PATH")?))?,
            ))
        })
        .collect::<Result<_, String>>()?;
    let mut executor = Executor {
        root: &root,
        output: &output,
        environment,
        tools,
        started: Instant::now(),
        seconds: loaded.recipe.limits.unit_seconds,
        report: json!({"schema":"chrono-preview-selection/v1","status":"failed","processes":[]}),
        bodies: 0,
    };
    let result = select_from_source(
        &mut executor,
        collection,
        |executor| {
            let (commit, tree) = source(executor)?;
            Ok((executor, commit, tree))
        },
        |commit, tree| identity::resolve(&loaded.plan.version, &commit, &tree, environment),
        |executor, collection, current| {
            recipe::preview::select_landing(
                &root,
                &output,
                &config,
                collection,
                &current,
                environment,
                executor,
            )
        },
    );
    write_delivery(&output, executor.report, result)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fcbbd8dd995048065670258c4d64ee6986509efb3487784ecb24aec2bf1e5cef Supply the registered tools, workflow lineage, delivery and receipt writer to run_delivery.
pub fn run(
    root: &Path,
    output: &Path,
    config_path: &str,
    environment: &Environment,
) -> Result<i32, String> {
    let root = fs::canonicalize(root).map_err(error)?;
    let loaded = Loaded::load(&root)?;
    let config: Config =
        serde_json::from_value(recipe::read_json(&root, config_path)?).map_err(error)?;
    let output = if output.is_absolute() {
        output.to_owned()
    } else {
        std::env::current_dir().map_err(error)?.join(output)
    };
    fs::create_dir_all(output.parent().ok_or("missing output parent")?).map_err(error)?;
    fs::create_dir(&output).map_err(error)?;
    let search = env(environment, "PATH")?;
    let tools = config
        .tools
        .iter()
        .map(|(name, program)| {
            Ok((
                name.clone(),
                crate::files::resolve_program(&root, program, Some(search))?,
            ))
        })
        .collect::<Result<_, String>>()?;
    // The original deadline starts before reading the publication lineage.
    let started = Instant::now();
    run_delivery(
        |key| env(environment, key),
        |[run_id, attempt, job]| {
            let mut executor = Executor {
                root: &root,
                output: &output,
                environment,
                tools,
                started,
                seconds: loaded.recipe.limits.unit_seconds,
                report: json!({"schema":"chrono-release-publication/v1","status":"failed","processes":[],
                    "lineage":{"kind":"github","run_id":run_id,"attempt":attempt,"job":job}}),
                bodies: 0,
            };
            let outcome = perform(
                &root,
                &output,
                &config,
                &loaded,
                environment,
                [run_id, attempt],
                &mut executor,
            );
            (executor.report, outcome)
        },
        |report, outcome| write_delivery(&output, report, outcome),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c79bf5ddb7609c9c61441210445eb0c8fad688601733beb03b72f27e8101e750 Serialize the status and payload selected by finish_delivery and return the receipt write result.
fn write_delivery(
    directory: &Path,
    mut report: Value,
    outcome: Result<Option<Value>, String>,
) -> Result<i32, String> {
    finish_delivery(outcome, |status, result, failure| {
        report["status"] = json!(status);
        if let Some(value) = result {
            report["result"] = value;
        }
        if let Some(message) = failure {
            report["failure"] = Value::String(message);
        }
        fs::write(
            directory.join("receipt.json"),
            serde_json::to_vec_pretty(&report).map_err(error)?,
        )
        .map_err(error)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 10ebcd312105c89c41d7eae636cd04d8b638598718e8d768e526ae56558711d1 Read the recorded process streams and feed process_receipt and original_absence.
pub(crate) fn verify_publication_processes(
    publication: &Path,
    published: &Value,
    identity: &identity::Identity,
    repository: &str,
) -> Result<(), String> {
    for process in published["processes"]
        .as_array()
        .filter(|p| !p.is_empty())
        .ok_or_else(|| error("missing original publication processes"))?
    {
        let mut stdout = None;
        for stream in ["stdout", "stderr"] {
            if process[stream].get("status").is_some() {
                return Err(error("incomplete original publication stream"));
            }
            let original = receipt::original(publication, &process[stream])?;
            if stream == "stdout" {
                stdout = Some(original);
            }
        }
        let exit = process["exit_code"]
            .as_i64()
            .and_then(|exit| i32::try_from(exit).ok())
            .ok_or_else(|| error("missing original publication exit"))?;
        let observation = &process["observation"];
        if !process_receipt(
            observation.get("failure") == Some(&Value::Null),
            observation.get("exit_signal") == Some(&Value::Null),
            observation["engine_exit_code"] == exit,
        ) {
            return Err(error("failed original publication process"));
        }
        if exit == 0 {
            continue;
        }
        let stdout =
            fs::read(stdout.ok_or("missing original publication stdout")?).map_err(error)?;
        if !publication::original_absence(process, &stdout, repository, identity) {
            return Err(error("failed original publication process"));
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f0000aa7d20d37e2effd6b6cc5a68449513ee87d0ad3e6a1b96f03242b1a38e3 Decode the adoption stdout and supply its version and host paths to adopted_host.
fn adoption_result(bytes: &[u8], version: &str) -> Result<(), String> {
    let adopted = crate::codec::json(bytes)?;
    if !adopted_host(
        version,
        adopted["version"].as_str(),
        adopted["lock"].as_str(),
        adopted["bootstrap"].as_str(),
    ) {
        return Err(error("actual adoption result differs"));
    }
    Ok(())
}

/// 安装使用原发布产物；命令边界在测试中模拟，安装结果由实际安装器产生。
#[cfg(not(verus_keep_ghost))]
// verus-boundary da29973c68aa0673d09052c8aedb4aea96b0249dec51ef077ae159b5960af518 Project receipt and manifest fields for publication_receipt, manifest_matches and installation_files. Supply paths, sorted members, originals and command responses to adoption_args, check_rows and install_launcher.
pub fn install_release(
    publication: &Path,
    host: &Path,
    identity: &identity::Identity,
    platform: &str,
    members: &BTreeSet<String>,
    shell: &str,
    curl: &str,
    repository: &str,
    public_launcher: &str,
    commands: &mut impl Commands,
) -> Result<Value, String> {
    let published = recipe::read_json(publication, "receipt.json")?;
    if !publication_receipt(
        published["schema"] == "chrono-release-publication/v1",
        published["status"] == "passed",
        published["identity"] == serde_json::to_value(identity).map_err(error)?,
        identity.channel == identity::Channel::Build,
        published["result"]["mode"] == "build",
        published["result"]["release"]["draft"].as_bool(),
        published["result"]["release"]["tag_name"] == identity.version,
    ) {
        return Err(error(
            "installation needs the matching successful publication",
        ));
    }
    verify_publication_processes(publication, &published, identity, repository)?;
    let directory = no_symlink_parents(publication, "release")?;
    let release = recipe::read_json(&directory, "release.json")?;
    let tools = release["platforms"][platform]
        .as_object()
        .ok_or_else(|| error("installation platform missing"))?;
    if !manifest_matches(
        release["schema"] == "chrono-release/v1",
        release["version"] == identity.version,
        release["source_commit"] == identity.source_commit,
        release["source_tree"] == identity.source_tree,
        tools.keys().cloned().collect::<BTreeSet<_>>() == *members,
        members.contains("chrono-distribution"),
    ) {
        return Err(error("installation manifest or membership mismatch"));
    }
    let entries: Vec<_> = tools
        .iter()
        .map(|(name, asset)| (name.as_str(), asset["file"].as_str()))
        .collect();
    let names = installation_files(platform, &entries)
        .ok_or_else(|| error("installation asset filename mismatch"))?;
    recipe::check_rows(&names, |_, name| {
        let asset = &published["result"]["assets"][name];
        receipt::original(
            &directory,
            &json!({"path":name,"sha256":asset["sha256"],"size":asset["size"]}),
        )
        .map(|_| ())
    })?;
    // create_dir 拒绝已有宿主及链接；不覆盖其它宿主的采用或安装。
    fs::create_dir(host).map_err(error)?;
    let (commands, path) = install_launcher(
        &identity.channel,
        commands,
        |commands| {
            let program =
                no_symlink_parents(&directory, &package_name("chrono-distribution", platform))?;
            fs::set_permissions(&program, fs::Permissions::from_mode(0o755)).map_err(error)?;
            let args = adoption_args(
                host.to_str().ok_or("invalid install host")?,
                directory
                    .join("release.json")
                    .to_str()
                    .ok_or("invalid manifest path")?,
                directory.to_str().ok_or("invalid release path")?,
                &members.iter().map(String::as_str).collect::<Vec<_>>(),
            );
            let adopted = checked(
                commands,
                program.to_str().ok_or("invalid installer path")?,
                &args,
            )?;
            Ok((commands, adopted))
        },
        |adopted| adoption_result(&adopted, &identity.version),
        |commands| {
            let downloaded = host.join("install.sh");
            checked(
                commands,
                curl,
                &[
                    "--disable".into(),
                    "--proto".into(),
                    "=https".into(),
                    "--proto-redir".into(),
                    "=https".into(),
                    "--fail".into(),
                    "--show-error".into(),
                    "--location".into(),
                    "--output".into(),
                    downloaded
                        .to_str()
                        .ok_or("invalid launcher download")?
                        .into(),
                    public_launcher.into(),
                ],
            )?;
            let asset = &published["result"]["assets"]["install.sh"];
            receipt::original(
                host,
                &json!({"path":"install.sh","sha256":asset["sha256"],"size":asset["size"]}),
            )?;
            Ok(commands)
        },
    )?;
    let launcher = host.join(path);
    let stdout = checked(
        commands,
        shell,
        &[
            launcher.to_str().ok_or("invalid launcher path")?.into(),
            "--host-root".into(),
            host.to_str().ok_or("invalid install host")?.into(),
        ],
    )?;
    verify_installation_stdout(&stdout, host, identity, platform, members, tools)
}

/// A public launcher reports adoption and installation. An adopted launcher reports installation alone.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4abce115a21a2fad639db8cd4dddcf0e70a2192c53eb75a02ad3690f585f887f Supply nonblank LF records, decoded JSON, sorted member names and filesystem measurements to installation_records, installation_inventory, check_rows and installed_file.
pub fn verify_installation_stdout(
    stdout: &[u8],
    host: &Path,
    identity: &identity::Identity,
    platform: &str,
    members: &BTreeSet<String>,
    tools: &serde_json::Map<String, Value>,
) -> Result<Value, String> {
    let lines: Vec<_> = stdout
        .split(|b| *b == b'\n')
        .filter(|line| !line.iter().all(u8::is_ascii_whitespace))
        .take(3)
        .collect();
    let installed = installation_records(
        &identity.channel,
        &lines,
        |bytes| adoption_result(bytes, &identity.version),
        crate::codec::json,
    )?;
    let rows = installed["installed"]
        .as_array()
        .ok_or("missing installed members")?;
    let mut names: Vec<_> = rows.iter().filter_map(|row| row["name"].as_str()).collect();
    names.sort_unstable();
    let expected: Vec<_> = members.iter().map(String::as_str).collect();
    if !installation_inventory(
        &[
            (installed["schema"].as_str(), "chrono-install-result/v1"),
            (installed["version"].as_str(), &identity.version),
            (installed["source_commit"].as_str(), &identity.source_commit),
            (installed["source_tree"].as_str(), &identity.source_tree),
            (installed["platform"].as_str(), platform),
        ],
        rows.len(),
        &names,
        &expected,
    ) {
        return Err(error("actual installation receipt differs"));
    }
    recipe::check_rows(rows, |_, row| {
        let name = text(row, "name")?;
        let path = format!(".chrono-harness/bin/{name}");
        let actual = no_symlink_parents(host, &path)?;
        let (sha, size) = file_identity(&actual)?;
        let asset = tools.get(name).ok_or("missing installation asset")?;
        if !installed_file(
            &path,
            &sha,
            size,
            (
                row["path"].as_str(),
                row["sha256"].as_str(),
                row["size"].as_u64(),
            ),
            (asset["sha256"].as_str(), asset["size"].as_u64()),
            || {
                fs::metadata(actual)
                    .map(|m| m.permissions().mode())
                    .map_err(error)
            },
        )? {
            return Err(error(format!("installed member differs: {name}")));
        }
        Ok(())
    })?;
    Ok(installed)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cc3380f54454f6988ba8bc52ac513995eaf0be514f169cca2068244b762e9bd2 Supply JSON, selected workflow jobs, frontend and Git observations to publication_lineage and finish_installation. Write the resulting receipt.
pub fn install(
    root: &Path,
    output: &Path,
    config_path: &str,
    native: &str,
    environment: &Environment,
) -> Result<i32, String> {
    let root = fs::canonicalize(root).map_err(error)?;
    let loaded = Loaded::load(&root)?;
    let config: Config =
        serde_json::from_value(recipe::read_json(&root, config_path)?).map_err(error)?;
    if config.schema != "chrono-release-delivery/v1" {
        return Err(error("unknown installation delivery configuration"));
    }
    let output = if output.is_absolute() {
        output.to_owned()
    } else {
        std::env::current_dir().map_err(error)?.join(output)
    };
    fs::create_dir_all(output.parent().ok_or("missing install output parent")?).map_err(error)?;
    fs::create_dir(&output).map_err(error)?;
    let report = output.join("report");
    fs::create_dir(&report).map_err(error)?;
    let search = env(environment, "PATH")?;
    let tools = config
        .tools
        .iter()
        .filter(|(name, _)| name.as_str() == "git")
        .map(|(name, program)| {
            Ok((
                name.clone(),
                crate::files::resolve_program(&root, program, Some(search))?,
            ))
        })
        .collect::<Result<_, String>>()?;
    let mut executor = Executor {
        root: &root,
        output: &report,
        environment,
        tools,
        started: Instant::now(),
        seconds: loaded.recipe.limits.unit_seconds,
        bodies: 0,
        report: json!({"schema":"chrono-release-installation/v1","status":"failed","processes":[]}),
    };
    let outcome = (|| {
        let (commit, tree) = source(&mut executor)?;
        let identity = identity::resolve(&loaded.plan.version, &commit, &tree, environment)?;
        executor.report["identity"] = serde_json::to_value(&identity).map_err(error)?;
        let needs =
            crate::codec::json(env(environment, "CHRONO_RELEASE_DEPENDENCIES")?.as_bytes())?;
        let run = env(environment, "CHRONO_RELEASE_RUN")?;
        let attempt = env(environment, "CHRONO_RELEASE_ATTEMPT")?;
        let selected = select(&config.installation.publisher, &needs, run, attempt)?;
        let publication = no_symlink_parents(&root, &config.installation.directory)?;
        let published = recipe::read_json(&publication, "receipt.json")?;
        let lineage: receipt::Lineage =
            serde_json::from_value(published["lineage"].clone()).map_err(error)?;
        if !publication_lineage(
            lineage.kind == receipt::Kind::Github,
            &[&lineage.job, &lineage.run_id, &lineage.attempt],
            &[&selected.job, &selected.run_id, &selected.attempt],
        ) {
            return Err(error("selected publication lineage differs"));
        }
        let declared = loaded
            .recipe
            .native_frontends
            .get(native)
            .ok_or("unknown installation frontend")?;
        let selected = select(&declared.job, &needs, run, attempt)?;
        crate::frontend::validate(
            &root,
            &no_symlink_parents(&root, &declared.directory)?,
            declared,
            &crate::bootstrap::native_platform(loaded.recipe.limits.unit_seconds)?,
            &crate::bootstrap::SourceObservation {
                commit: Some(commit.clone()),
                tree: Some(tree.clone()),
                dirty: Some(false),
                error: None,
            },
            &selected,
            Some(&std::env::current_exe().map_err(error)?),
            loaded.recipe.limits.unit_seconds,
        )?;
        let platform = &config
            .packages
            .get(native)
            .ok_or("unknown installation platform")?
            .platform;
        let shell = crate::files::resolve_program(&root, &config.installation.shell, Some(search))?;
        let curl = crate::files::resolve_program(&root, &config.curl, Some(search))?;
        let public_launcher = format!(
            "https://github.com/{}/releases/download/{}/install.sh",
            config.publication.repository, identity.version
        );
        let installed = install_release(
            &publication,
            &output.join("host"),
            &identity,
            platform,
            &loaded.plan.assets.keys().cloned().collect(),
            shell.to_str().ok_or("invalid shell path")?,
            curl.to_str().ok_or("invalid curl path")?,
            &config.publication.repository,
            &public_launcher,
            &mut executor,
        );
        finish_installation(&commit, &tree, installed, || source(&mut executor))
    })();
    write_delivery(&report, executor.report, outcome.map(Some))
}

/// 晋升沿用本发布者；IO 编排不另建发布入口。
#[cfg(not(verus_keep_ghost))]
pub mod promotion {
    use crate::files::{file_identity, no_symlink_parents};
    use crate::{
        delivery::{self, Package},
        execution::Environment,
        identity::{self, Channel, Identity},
        publication::{self, Asset, Commands},
        receipt::Selection,
        recipe::{self, Loaded},
        verified_recipe::delivery as policy,
    };
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        ffi::OsStr,
        fs,
        path::Path,
    };

    #[derive(Debug, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Config {
        pub workflow_id: u64,
        pub workflow_config: String,
    }

    pub struct Prepared {
        pub identity: Identity,
        pub packages: BTreeMap<String, Package>,
        pub selections: BTreeMap<String, Selection>,
        pub observation: Value,
    }

    // verus-boundary 4d893bb4802e46d538a053167156cabfb899af547463a5b3cd41ce35b1b5f5c9 Format the delivery error reported by the CLI.
    fn error(message: impl std::fmt::Display) -> String {
        format!("E_RELEASE_PROMOTION: {message}")
    }
    // verus-boundary 16be386227a81a6e1ae205b54ce01a69d58689ccaaea0d1e4f6a5acc65446dd1 Supply the named environment observation to promotion_environment.
    fn env<'a>(environment: &'a Environment, key: &str) -> Result<&'a str, String> {
        delivery::promotion_environment(
            environment.get(OsStr::new(key)).and_then(|v| v.to_str()),
            key,
        )
    }

    /// 固定 attempt 的成功终态包括原发布及两平台安装；不能只核 source SHA。
    // verus-boundary c0e95523ae6872afc6f2d9b1ea2ce2721fe360e6195fd633cd65370371890fd9 Feed the GitHub run observations to promotion_run.
    pub(crate) fn verify_run(
        run: &Value,
        repository: &str,
        workflow_id: u64,
        path: &str,
        id: u64,
        attempt: u64,
    ) -> Result<(), String> {
        if !policy::promotion_run(
            &[
                (run["id"].as_u64(), id),
                (run["run_attempt"].as_u64(), attempt),
                (run["workflow_id"].as_u64(), workflow_id),
            ],
            &[
                (run["path"].as_str(), path),
                (run["repository"]["full_name"].as_str(), repository),
                (run["status"].as_str(), "completed"),
                (run["conclusion"].as_str(), "success"),
            ],
            run["event"].as_str(),
            run["head_sha"].as_str().map(str::as_bytes),
        ) {
            return Err(error(
                "original preview workflow attempt is not successful or has another identity",
            ));
        }
        Ok(())
    }

    // verus-boundary 4c1c6aede473758386f98d9ddbb6782601d55c109df78f934849ebf3df114612 Project the JSON count, array length and first row for both artifact reads.
    fn artifact_list(list: &Value) -> delivery::ArtifactList<'_> {
        let rows = &list["artifacts"];
        let row = &rows[0];
        delivery::ArtifactList {
            total: list["total_count"].as_u64(),
            rows: rows.as_array().map(Vec::len),
            id: row["id"].as_u64(),
            size: row["size_in_bytes"].as_u64(),
            expired: row["expired"].as_bool(),
            name: row["name"].as_str(),
            run: row["workflow_run"]["id"].as_u64(),
            head: row["workflow_run"]["head_sha"].as_str(),
        }
    }

    // verus-boundary 1df9ad20596da9033283271b9812826a663aed16999144f272a775ce9558cd9b Read the API and directory, run gh and supply raw JSON equality to select_artifact and confirm_artifact.
    pub(crate) fn download(
        repository: &str,
        run: &Value,
        name: &str,
        destination: &Path,
        expected: Option<&str>,
        commands: &mut impl Commands,
    ) -> Result<Option<Value>, String> {
        let id = delivery::artifact_run(destination.exists(), run["id"].as_u64())?;
        let endpoint =
            format!("repos/{repository}/actions/runs/{id}/artifacts?name={name}&per_page=100");
        let list = publication::read_api(commands, endpoint.clone())?;
        let artifact = &list["artifacts"][0];
        let first = delivery::select_artifact(
            &artifact_list(&list),
            name,
            id,
            run["head_sha"].as_str(),
            artifact["workflow_run"]["head_sha"] == run["head_sha"],
            expected,
        )?;
        delivery::transfer_artifact(
            first,
            commands,
            |commands, run_id, artifact_name| {
                let reply = commands.execute(
                    "gh",
                    &[
                        "run".into(),
                        "download".into(),
                        run_id.to_string(),
                        "--repo".into(),
                        repository.into(),
                        "--name".into(),
                        artifact_name.into(),
                        "--dir".into(),
                        destination
                            .to_str()
                            .ok_or_else(|| error("invalid download path"))?
                            .into(),
                    ],
                );
                delivery::command_output(reply.map(|r| (r.exit, ())), |code| {
                    error(format!("original artifact download exited {code}"))
                })?;
                Ok((commands, destination.is_dir()))
            },
            |commands, pin| {
                let confirmed = publication::read_api(commands, endpoint)?;
                let same = &confirmed["artifacts"][0] == artifact;
                let original =
                    delivery::confirm_artifact(pin, &artifact_list(&confirmed), same, artifact)?;
                Ok(original.clone())
            },
        )
    }

    // verus-boundary 8ba26dfe2029a486d1c3bac96bb36153e85dbabe8429e67048705664e0b0c635 Project the workflow job IDs in order and the artifact name at the verified index.
    pub(crate) fn artifact_name(
        workflow: &Value,
        job_id: &str,
        run: &str,
        attempt: &str,
    ) -> Result<String, String> {
        let jobs = &workflow["jobs"];
        let ids = jobs.as_array().map(|rows| {
            rows.iter()
                .map(|row| row["id"].as_str())
                .collect::<Vec<_>>()
        });
        delivery::registered_artifact(ids.as_deref(), job_id, run, attempt, |i| {
            jobs[i]["artifact_name"].as_str()
        })
    }

    // verus-boundary 1c2cb1344b8c908a817d4207c95fe736caab93f8d72dbf407f7706d79dc8bcf5 Supply the declared workflow read, environment, preview resolution and origin reader to prepare_promotion.
    pub fn prepare(
        root: &Path,
        output: &Path,
        config: &delivery::Config,
        loaded: &Loaded,
        stable: &Identity,
        environment: &Environment,
        commands: &mut impl Commands,
    ) -> Result<Prepared, String> {
        delivery::prepare_promotion(
            &stable.channel,
            config
                .promotion
                .as_ref()
                .map(|promotion| (promotion.workflow_id, promotion.workflow_config.as_str())),
            [
                &loaded.plan.version,
                &stable.source_commit,
                &stable.source_tree,
            ],
            |path| recipe::read_json(root, path),
            |key| env(environment, key),
            |[version, commit, tree]| {
                let mut preview_environment = environment.clone();
                preview_environment.insert("CHRONO_RELEASE_CHANNEL".into(), "preview".into());
                preview_environment.remove(OsStr::new("CHRONO_RELEASE_VERSION"));
                identity::resolve(version, commit, tree, &preview_environment)
            },
            |workflow, preview, run_id, attempt| {
                read_preview_origin(
                    root, output, config, loaded, &preview, &workflow, run_id, attempt, commands,
                )
            },
        )
    }

    /// 晋升和增量预发布均从同一公开测试版的原发布记录中选平台包。
    // verus-boundary 077ca33efdadc15330f89ed13c3b3e0b31f3602c4d9dc47d0b84c3b3f4f41688 Project workflow fields into origin_request, read publication and package facts and supply inventory observations to attempt_endpoint, load_origin, preview_receipt, package_name, ordered_members and asset_bytes.
    pub(crate) fn read_preview_origin(
        root: &Path,
        output: &Path,
        config: &delivery::Config,
        loaded: &Loaded,
        preview: &Identity,
        workflow: &Value,
        run_id: &str,
        attempt: &str,
        commands: &mut impl Commands,
    ) -> Result<Option<Prepared>, String> {
        let delivery::OriginRequest {
            workflow_id,
            run_id,
            attempt,
            run_number,
            attempt_number,
            path,
            publisher,
        } = delivery::origin_request(
            config.promotion.as_ref().map(|p| p.workflow_id),
            run_id,
            attempt,
            workflow["workflow_path"].as_str(),
            workflow["delivery"]["publisher"].as_str(),
        )?;
        let origin = output.join("origin");
        let original_publication = origin.join("publication");
        delivery::load_origin(
            commands,
            run_id,
            attempt,
            |commands, run_id, attempt| {
                let run = publication::read_api(
                    commands,
                    delivery::attempt_endpoint(&config.publication.repository, run_id, attempt),
                )?;
                if delivery::unavailable(
                    &[
                        (run["id"].as_u64(), run_number),
                        (run["run_attempt"].as_u64(), attempt_number),
                        (run["workflow_id"].as_u64(), workflow_id),
                    ],
                    run["repository"]["full_name"].as_str(),
                    &config.publication.repository,
                    run["status"].as_str(),
                    run["conclusion"].as_str(),
                ) {
                    return Ok(None);
                }
                verify_run(
                    &run,
                    &config.publication.repository,
                    workflow_id,
                    path,
                    run_number,
                    attempt_number,
                )?;
                let workflow_identity = identity::verify_workflow_commits(
                    path,
                    &preview.source_commit,
                    run["head_sha"].as_str().unwrap(),
                    commands,
                )?;
                Ok(Some((commands, run, workflow_identity)))
            },
            |(commands, run, workflow_identity), run_id, attempt| {
                fs::create_dir(&origin).map_err(error)?;
                let name = artifact_name(&workflow, publisher, run_id, attempt)?;
                let Some(publication_artifact) = download(
                    &config.publication.repository,
                    &run,
                    &name,
                    &original_publication,
                    None,
                    commands,
                )?
                else {
                    return Ok(None);
                };
                let published = recipe::read_json(&original_publication, "receipt.json")?;
                if !delivery::preview_receipt(
                    published["schema"] == "chrono-release-publication/v1",
                    published["status"] == "passed",
                    published["identity"] == serde_json::to_value(&preview).map_err(error)?,
                    published["result"]["release"]["draft"].as_bool(),
                    published["result"]["release"]["tag_name"] == preview.version,
                    published["lineage"]
                        == json!({"kind":"github","run_id":run_id,"attempt":attempt,"job":publisher}),
                    published["result"]["release"]["prerelease"].as_bool(),
                ) {
                    return Err(error(
                        "original publication is not the matching successful preview",
                    ));
                }
                delivery::verify_publication_processes(
                    &original_publication,
                    &published,
                    &preview,
                    &config.publication.repository,
                )?;
                Ok(Some((
                    commands,
                    run,
                    workflow_identity,
                    published,
                    publication_artifact,
                )))
            },
            |(commands, run, workflow_identity, published, publication_artifact),
             run_id,
             attempt| {
                let mut packages = BTreeMap::new();
                let mut selections = BTreeMap::new();
                let mut package_artifacts = BTreeMap::new();
                fs::create_dir(origin.join("platforms")).map_err(error)?;
                for (native, package) in &config.packages {
                    let job_id = &loaded.recipe.native_jobs[native][&loaded.recipe.collector.id];
                    let selection =
                        delivery::select(job_id, &published["dependencies"], run_id, attempt)?;
                    let name = artifact_name(&workflow, job_id, run_id, &selection.attempt)?;
                    let destination = origin.join("platforms").join(native);
                    let Some(artifact) = download(
                        &config.publication.repository,
                        &run,
                        &name,
                        &destination,
                        Some(&selection.artifact_id),
                        commands,
                    )?
                    else {
                        return Ok(None);
                    };
                    packages.insert(
                        native.clone(),
                        Package {
                            platform: package.platform.clone(),
                            directory: destination
                                .strip_prefix(root)
                                .map_err(error)?
                                .to_str()
                                .ok_or_else(|| error("invalid origin path"))?
                                .into(),
                        },
                    );
                    selections.insert(native.clone(), selection);
                    package_artifacts.insert(native.clone(), artifact);
                }
                // 公开版本、完整资产、标签和原 CI 均沿现有发布者的只读判法复核。
                let asset_root = original_publication.join("release");
                let declared = published["result"]["assets"]
                    .as_object()
                    .ok_or_else(|| error("missing original publication assets"))?;
                let mut names =
                    BTreeSet::from(["install.sh".to_owned(), "release.json".to_owned()]);
                for package in config.packages.values() {
                    for asset in loaded.plan.assets.keys() {
                        names.insert(delivery::package_name(asset, &package.platform));
                    }
                }
                let mut actual = declared.keys().map(String::as_str).collect::<Vec<_>>();
                actual.sort_unstable();
                let assets = delivery::origin_assets(
                    &names.iter().map(String::as_str).collect::<Vec<_>>(),
                    &actual,
                    error("original publication asset membership differs"),
                    |name| {
                        let declaration = &declared[name];
                        let path = no_symlink_parents(&asset_root, name)?;
                        let (sha256, size) = file_identity(&path)?;
                        if !declaration["sha256"]
                            .as_str()
                            .zip(declaration["size"].as_u64())
                            .is_some_and(|(hash, length)| {
                                publication::asset_bytes(&sha256, size, hash, length)
                            })
                        {
                            return Err(error("original publication asset bytes differ"));
                        }
                        Ok(Asset {
                            path: path
                                .to_str()
                                .ok_or_else(|| error("invalid original path"))?
                                .into(),
                            sha256,
                            size,
                        })
                    },
                )?
                .into_iter()
                .map(|(name, asset)| (name.to_owned(), asset))
                .collect::<BTreeMap<_, _>>();
                let release = recipe::read_json(&asset_root, "release.json")?;
                if release["schema"] != "chrono-release/v1"
                    || !delivery::release_matches(
                        release["version"] == preview.version,
                        release["source_commit"] == preview.source_commit,
                        release["source_tree"] == preview.source_tree,
                        release["platforms"].as_object().is_some_and(|p| {
                            p.keys().collect::<BTreeSet<_>>()
                                == config.packages.values().map(|p| &p.platform).collect()
                        }),
                    )
                {
                    return Err(error(
                        "original public manifest identity or platforms differ",
                    ));
                }
                recipe::check_rows(&packages.values().collect::<Vec<_>>(), |_, package| {
                    let package_release = recipe::read_json(
                        &no_symlink_parents(root, &package.directory)?,
                        "release.json",
                    )?;
                    if release["platforms"][&package.platform]
                        != package_release["platforms"][&package.platform]
                    {
                        return Err(error(
                            "original package differs from the public preview binaries",
                        ));
                    }
                    Ok(())
                })?;
                let public = publication::verify_published(
                    &config.publication,
                    &preview,
                    &assets,
                    commands,
                )?;
                if !delivery::published_id(
                    published["result"]["release"]["id"].as_u64(),
                    public["release"]["id"].as_u64(),
                ) {
                    return Err(error("original public release was replaced"));
                }
                let (receipt_sha256, receipt_size) =
                    file_identity(&original_publication.join("receipt.json"))?;
                Ok(Some(Prepared {
                    identity: preview.clone(),
                    packages,
                    selections,
                    observation: json!({
                        "schema":"chrono-release-promotion/v1","identity":preview,"run":run,"workflow":workflow_identity,
                        "publication_artifact":publication_artifact,"package_artifacts":package_artifacts,
                        "publication_receipt":{"path":"origin/publication/receipt.json","sha256":receipt_sha256,"size":receipt_size},
                        "verified_publication":public,
                    }),
                }))
            },
        )
    }
}

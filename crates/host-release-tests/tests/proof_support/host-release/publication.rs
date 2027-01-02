#[cfg(verus_keep_ghost)]
use super::policy::native_delivery as delivery;

#[cfg(verus_keep_ghost)]
use super::policy::{delivery as verified_fields, publication};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {
#[cfg(verus_keep_ghost)]
fn previous_preview_keeps_the_exact_public_record(record: u64) {
    use publication::previous_record;
    let read = |method:&str, repo:&str, tag:&str, body:Option<u64>, absent:bool|
        -> (r:Result<Option<u64>,String>)
        requires method@ == "GET"@ && repo@ == "org/repo"@ && tag@ == "v1-pre"@ && body is None && absent
        ensures r == Ok(Some(record)) { Ok(Some(record)) };
    let public = previous_record("org/repo", "v1-pre", read,
        |seen:&u64| -> (r:(Result<u64,String>,Option<bool>))
            requires *seen == record ensures r == (Ok(17u64),Some(false)) { (Ok(17u64),Some(false)) });
    assert(public == Ok(Some(record)));
    let draft = previous_record("org/repo", "v1-pre", read,
        |seen:&u64| -> (r:(Result<u64,String>,Option<bool>))
            requires *seen == record ensures r == (Ok(17u64),Some(true)) { (Ok(17u64),Some(true)) });
    assert(draft == Ok(None));
    let conflict = previous_record("org/repo", "v1-pre", read,
        |seen:&u64| -> (r:(Result<u64,String>,Option<bool>))
            requires *seen == record ensures r.0 is Err && r.0->Err_0@ == "conflict"@ && r.1 == Some(true)
            { (Err("conflict".to_string()),Some(true)) });
    assert(conflict is Err && conflict->Err_0@ == "conflict"@);
}

#[cfg(verus_keep_ghost)]
fn previous_preview_does_not_inspect_missing_or_failed_reads() {
    use publication::previous_record;
    let inspect = |_:&u64| -> (r:(Result<u64,String>,Option<bool>))
        requires false { (Ok(17u64), Some(false)) };
    let missing = previous_record("org/repo", "v1-pre",
        |_:&str, _:&str, _:&str, _:Option<u64>, _:bool| -> (r:Result<Option<u64>,String>)
            ensures r == Ok(None) { Ok(None) }, inspect);
    assert(missing == Ok(None));
    let failed = previous_record("org/repo", "v1-pre",
        |_:&str, _:&str, _:&str, _:Option<u64>, _:bool| -> (r:Result<Option<u64>,String>)
            ensures r is Err && r->Err_0@ == "read"@ { Err("read".to_string()) }, inspect);
    assert(failed is Err && failed->Err_0@ == "read"@);
}

#[cfg(verus_keep_ghost)]
fn release_headers_keep_the_original_positive_id(id: u64, draft: bool)
    requires id > 0,
{
    use super::policy::workflow_identity::Channel;
    use publication::{ReleaseHeader, release_header_id};
    let preview = ReleaseHeader { tag:Some("v2-pre"), target:Some("sha"),
        prerelease:Some(true), draft:Some(draft), id:Some(id) };
    let preview_id = release_header_id(preview, "v2-pre", "sha", &Channel::Preview);
    assert(preview_id == Ok((id, draft)));
    let stable = ReleaseHeader { tag:Some("v2"), target:Some("sha"),
        prerelease:Some(false), draft:Some(draft), id:Some(id) };
    let stable_id = release_header_id(stable, "v2", "sha", &Channel::Stable);
    assert(stable_id == Ok((id, draft)));
}

#[cfg(verus_keep_ghost)]
fn header_conflicts_precede_an_unusable_id() {
    use super::policy::workflow_identity::Channel;
    use publication::{ReleaseHeader, release_header_id};
    let conflict = ReleaseHeader { tag:Some("v2"), target:Some("other"),
        prerelease:Some(false), draft:Some(true), id:None };
    let missing = ReleaseHeader { tag:Some("v2"), target:Some("sha"),
        prerelease:Some(false), draft:Some(true), id:Some(0u64) };
    let rejected = release_header_id(conflict, "v2", "sha", &Channel::Stable);
    let invalid = release_header_id(missing, "v2", "sha", &Channel::Stable);
    assert(rejected == Err("existing release has another source, tag or channel"));
    assert(invalid == Err("missing release ID"));
}

#[cfg(verus_keep_ghost)]
fn only_an_explicit_null_release_means_absence() {
    use publication::{ReleaseLookup, lookup_id};
    let absent = lookup_id(Some(ReleaseLookup { has_errors:false, selected:Some((true,None)) }));
    let partial = lookup_id(Some(ReleaseLookup { has_errors:true, selected:None }));
    let missing = lookup_id(Some(ReleaseLookup { has_errors:false, selected:None }));
    let zero = lookup_id(Some(ReleaseLookup { has_errors:false, selected:Some((false,Some(0u64))) }));
    assert(absent == Ok(None));
    assert(partial == Err("E_RELEASE_PUBLICATION: GitHub reported errors looking up the release"));
    assert(missing == Err("E_RELEASE_PUBLICATION: incomplete release lookup"));
    assert(zero == Err("E_RELEASE_PUBLICATION: invalid release database ID"));
    let unavailable = lookup_id(None);
    assert(unavailable == Err("E_RELEASE_PUBLICATION: missing release lookup"));
}

#[cfg(verus_keep_ghost)]
fn pending_lookup_preserves_the_exact_session_and_record() {
    use publication::{ReleaseLookup, pending_record};
    let query = |s:u8, owner:&str, repo:&str, tag:&str|
        -> (r:Result<(u8,Option<ReleaseLookup>),String>)
        requires s == 1 && owner@ == "org"@ && repo@ == "project"@ && tag@ == "v1"@
        ensures r == Ok((2u8,Some(ReleaseLookup { has_errors:false, selected:Some((false,Some(81u64))) })))
        { Ok((2u8,Some(ReleaseLookup { has_errors:false, selected:Some((false,Some(81u64))) }))) };
    let ok = pending_record(1u8, Some(("org","project")), "v1", query,
        |s:u8, id:u64| -> (r:Result<(u8,Option<u64>),String>)
            requires s == 2 && id == 81 ensures r == Ok((3u8,Some(81u64))) { Ok((3u8,Some(id))) });
    assert(ok == Ok(Some(3u8)));
    let wrong = pending_record(1u8, Some(("org","project")), "v1", query,
        |s:u8, id:u64| -> (r:Result<(u8,Option<u64>),String>)
            requires s == 2 && id == 81 ensures r == Ok((3u8,Some(47u64))) { Ok((3u8,Some(47u64))) });
    assert(wrong is Err && wrong->Err_0@ == "E_RELEASE_PUBLICATION: release ID differs from lookup"@);
    let failed = pending_record(1u8, Some(("org","project")), "v1",
        |_:u8, _:&str, _:&str, _:&str| -> (r:Result<(u8,Option<ReleaseLookup>),String>)
            ensures r is Err && r->Err_0@ == "query"@ { Err("query".to_string()) },
        |_:u8, _:u64| -> (r:Result<(u8,Option<u64>),String>) requires false { Ok((3u8,None)) });
    assert(failed is Err && failed->Err_0@ == "query"@);
}

#[cfg(verus_keep_ghost)]
fn tag_lookup_keeps_the_requested_object_and_the_first_failure(oid: &str) {
    use publication::{release_commit, TagObject};
    if !verified_fields::valid_release_oid(oid.as_bytes()) { return; }
    let commit = release_commit(3u8, (Some(oid.to_string()), Some("commit".to_string())),
        |_:u8, _:String| -> (r:Result<(u8,TagObject), &'static str>)
            ensures r == Err("unexpected") { Err("unexpected") },
        |why:&'static str| -> (r:&'static str) ensures r == why { why });
    assert(commit is Ok && commit->Ok_0@ == oid@);
    let failed = release_commit(3u8, (Some(oid.to_string()), Some("tag".to_string())),
        |session:u8, id:String| -> (r:Result<(u8,TagObject), &'static str>)
            ensures session == 3 && id@ == oid@ ==> r == Err("lookup") { Err("lookup") },
        |why:&'static str| -> (r:&'static str) ensures r == why { why });
    assert(failed == Err("lookup"));
    let invalid = release_commit(3u8, (None, Some("tree".to_string())),
        |_:u8, _:String| -> (r:Result<(u8,TagObject), &'static str>)
            ensures r == Err("unexpected") { Err("unexpected") },
        |why:&'static str| -> (r:&'static str) ensures r == why { why });
    assert(invalid == Err("invalid tag object identity"));
}

#[cfg(verus_keep_ghost)]
fn tag_readback_needs_the_exact_source() {
    use publication::check_reference;
    let absent = check_reference(Ok(None), "wanted",
        |_:u8| -> (r:Result<String,String>) requires false { Err("unexpected".to_string()) });
    let failed = check_reference(Err("missing".to_string()), "wanted",
        |_:u8| -> (r:Result<String,String>) requires false { Err("unexpected".to_string()) });
    assert(absent == Ok(()) && failed is Err && failed->Err_0@ == "missing"@);
    let wrong = check_reference(Ok(Some(7u8)), "wanted",
        |id:u8| -> (r:Result<String,String>) requires id == 7
            ensures r is Ok && r->Ok_0@ == "other"@ { Ok("other".to_string()) });
    assert(wrong is Err && wrong->Err_0@ == "E_RELEASE_PUBLICATION: release tag points at another source"@);
    let correct = check_reference(Ok(Some(8u8)), "wanted",
        |id:u8| -> (r:Result<String,String>) requires id == 8
            ensures r is Ok && r->Ok_0@ == "wanted"@ { Ok("wanted".to_string()) });
    assert(correct == Ok(()));
}

#[cfg(verus_keep_ghost)]
fn cleanup_preserves_foreign_records_and_uses_readback() {
    use publication::{Removal, cleanup_candidate, remove_release, remove_tag};
    let replaced = cleanup_candidate(7, Some((8, true)));
    let retargeted = cleanup_candidate(7, Some((7, false)));
    assert(!replaced && !retargeted);
    let absent = remove_release(7, None, || -> (r: Result<(i32, bool), u8>) requires false { Err(1u8) });
    let foreign = remove_release(7, Some((Some(8), true, true)), || -> (r: Result<(i32, bool), u8>) requires false { Err(2u8) });
    let changed = remove_release(7, Some((Some(7), true, false)), || -> (r: Result<(i32, bool), u8>) requires false { Err(3u8) });
    assert(absent == Ok(Removal::Gone));
    assert(foreign == Ok(Removal::Preserve) && changed == Ok(Removal::Preserve));
    let remaining = remove_release(7, Some((Some(7), true, true)), || -> (r: Result<(i32, bool), u8>) ensures r == Ok((0, true)) { Ok((0, true)) });
    let removed = remove_release(7, Some((Some(7), true, true)), || -> (r: Result<(i32, bool), u8>) ensures r == Ok((1, false)) { Ok((1, false)) });
    assert(remaining == Ok(Removal::StillOwned(0)));
    assert(removed == Ok(Removal::Gone));

    let failed = publication::tag_after_release(Removal::StillOwned(0), Some("tag"));
    let replaced = publication::tag_after_release(Removal::Preserve, Some("tag"));
    let no_ref = publication::tag_after_release(Removal::Gone, None);
    let proceed = publication::tag_after_release(Removal::Gone, Some("tag"));
    assert(failed == Err(0) && replaced == Ok(None) && no_ref == Ok(None));
    assert(proceed == Ok(Some("tag")));

    let claimed = publication::inspect_tag(true, || -> (r: Result<bool, u8>) requires false { Err(6u8) });
    let moved = publication::inspect_tag(false, || -> (r: Result<bool, u8>) ensures r == Ok(false) { Ok(false) });
    let unavailable = publication::inspect_tag(false, || -> (r: Result<bool, u8>) ensures r == Err(7u8) { Err(7u8) });
    assert(claimed == Ok(false) && moved == Ok(false) && unavailable == Err(7u8));

    let missing = remove_tag(&[Some("ref"), Some("tag"), Some("commit"), Some("oid"), None],
        "ref", "tag", "oid", "receipt", || -> (r: Result<(i32, bool), u8>) requires false { Err(4u8) });
    assert(missing == Ok(Removal::Preserve));
    let fields = [Some("ref"), Some("tag"), Some("commit"), Some("oid"), Some("receipt")];
    let refused = remove_tag(&fields, "ref", "tag", "oid", "receipt", || -> (r: Result<(i32, bool), u8>) ensures r == Err(5u8) { Err(5u8) });
    let retained = remove_tag(&fields, "ref", "tag", "oid", "receipt", || -> (r: Result<(i32, bool), u8>) ensures r == Ok((0, true)) { Ok((0, true)) });
    assert(refused == Err(5u8));
    assert(retained == Ok(Removal::StillOwned(0)));
}

#[cfg(verus_keep_ghost)]
fn publication_stops_before_lookup_creation_or_patch() {
    let drift = publication::pending_release(0u8, true,
        |s:u8| -> (r:Result<(u8,u8),String>) requires s == 0 ensures r is Err { Err("drift".to_string()) },
        |s:u8, b:Option<u8>| -> (r:Result<u8,String>) requires false { Ok(1u8) });
    assert(drift is Err);
    let existing = publication::select_draft(0u8, Some((47u64, false)), true,
        |s:u8, allow:bool| -> (r:Result<u8,String>) requires false { Ok(1u8) },
        |s:u8, draft:bool, preview:bool, latest:&'static str| -> (r:Result<u64,String>)
            requires false { Ok(48u64) });
    assert(existing == Ok(47u64));
    let failed = publication::finish_draft(Err("failed".to_string()), 47, true,
        |s:u8, id:u64| -> (r:Result<(u8,usize),String>) requires false { Ok((2u8,0usize)) },
        |s:u8, allow:bool| -> (r:Result<u8,String>) requires false { Ok(3u8) },
        |s:u8, id:u64, draft:bool, latest:&'static str| -> (r:Result<u64,String>) requires false { Ok(47u64) });
    assert(failed is Err && failed->Err_0@ == "failed"@);
    let partial = publication::finish_draft(Ok(1u8), 47, false,
        |s:u8, id:u64| -> (r:Result<(u8,usize),String>) requires s == 1 && id == 47
            ensures r == Ok((2u8,1usize)) { Ok((2u8,1usize)) },
        |s:u8, allow:bool| -> (r:Result<u8,String>) requires false { Ok(3u8) },
        |s:u8, id:u64, draft:bool, latest:&'static str| -> (r:Result<u64,String>) requires false { Ok(47u64) });
    assert(partial is Err);
}

#[cfg(verus_keep_ghost)]
fn publication_rechecks_the_original_id_and_requires_the_public_tag() {
    let published = publication::finish_draft(Ok(1u8), 47, true,
        |s:u8, id:u64| -> (r:Result<(u8,usize),String>) requires s == 1 && id == 47
            ensures r == Ok((2u8,0usize)) { Ok((2u8,0usize)) },
        |s:u8, allow:bool| -> (r:Result<u8,String>) requires s == 2 && allow
            ensures r == Ok(3u8) { Ok(3u8) },
        |s:u8, id:u64, draft:bool, latest:&'static str| -> (r:Result<u64,String>)
            requires s == 3 && id == 47 && !draft && latest == "true" ensures r == Ok(47u64) { Ok(id) });
    assert(published == Ok(47u64));
    let confirmed = publication::confirm_public(4u8, 47, 47, Some(false), Some(false),
        |s:u8, id:u64| -> (r:Result<(u8,usize),String>) requires s == 4 && id == 47
            ensures r == Ok((5u8,0usize)) { Ok((5u8,0usize)) },
        |s:u8, allow:bool| -> (r:Result<(),String>) requires s == 5 && !allow
            ensures r is Err { Err("missing tag".to_string()) });
    assert(confirmed is Err);
}

#[cfg(verus_keep_ghost)]
fn publishing_needs_complete_stable_evidence() {
    let last = publication::validator_request(99, true, 1, true, true, true);
    let next = publication::validator_request(100, true, 1, true, true, true);
    let ambiguous = publication::validator_request(1, true, 2, true, true, true);
    let build = publication::publication_request(true, true, 1);
    let empty = publication::publication_request(false, true, 0);
    assert(last && !next && !ambiguous && !build && !empty);

    let pinned = publication::draft_target(Some("sha"), "sha", "dev", true);
    let missing = publication::draft_target(None, "sha", "dev", false);
    let branch = publication::draft_target(Some("dev"), "sha", "dev", true);
    let mutable = publication::draft_target(Some("dev"), "sha", "dev", false);
    proof { reveal_strlit("sha"); reveal_strlit("dev"); assert("sha"@[0] != "dev"@[0]); }
    assert(pinned && !missing && !branch && mutable);

    let changed = publication::stable_validation(7, 7, true, true, true, false);
    let replaced = publication::stable_validation(7, 8, true, false, true, true);
    let reverted = publication::stable_validation(7, 7, false, true, true, true);
    let published = publication::stable_validation(7, 7, true, false, false, false);
    assert(!changed && !replaced && !reverted && published);

    let partial = publication::asset_bytes("x", 2, "x", 3);
    let unknown = publication::public_readback(7, 7, Some(false), None);
    let same = publication::public_readback(7, 7, Some(false), Some(false));
    assert(!partial && !unknown && same);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn original_run_and_attempt_must_both_be_positive_and_canonical() {
    let valid = publication::publication_attempt(4567, 3);
    let absent_run = publication::publication_attempt(0, 3);
    let absent_attempt = publication::publication_attempt(4567, 0);
    let number = delivery::canonical_positive(3, true);
    let padded = delivery::canonical_positive(3, false);
    let zero = delivery::canonical_positive(0, true);
    if !(valid && !absent_run && !absent_attempt && number && !padded && !zero) { panic!(); }
}

#[cfg(verus_keep_ghost)]
fn content_visibility_requires_fresh_complete_validated_assets(draft:bool, complete:bool, approved:bool, same:bool) {
    let action=publication::asset_visibility_action(draft,complete,approved,same);
    assert((action == 1 || action == 2) == (approved && complete && same));
    assert(action == 1 ==> draft);
    assert(action == 2 ==> !draft);
}
#[cfg(verus_keep_ghost)]
fn cleanup_requires_a_confirmed_matching_release(id: u64, seen: Option<u64>, visible: bool, tag: bool, target: bool) {
    let created=publication::confirmed_draft_id(seen,Some(!visible),tag,target);
    let owned=publication::matches_cleanup_release(id,seen,tag,target);
    assert(created is Some ==> !visible && tag && target);
    assert(owned ==> seen == Some(id) && id > 0 && tag && target);
}

#[cfg(verus_keep_ghost)]
fn temporary_branch_target_requires_the_requested_ref_and_a_commit_oid(
    expected: &str, observed: Option<&str>, kind: Option<&str>, oid: &[u8]
) {
    let fields = [(observed, expected), (kind, "commit")];
    let matches = verified_fields::text_fields(&fields);
    let valid = verified_fields::valid_release_oid(oid);
    assert(matches && valid ==> verified_fields::text_pair(fields@[0])
        && verified_fields::text_pair(fields@[1]) && verified_fields::release_oid(oid@));
}

#[cfg(verus_keep_ghost)]
fn qualification_requires_its_public_release(tag: &str, other: &str)
    requires tag@ != other@,
{
    let accepted = publication::qualification_release(9, Some(9), Some(false), Some(tag), tag);
    let different = publication::qualification_release(9, Some(3), Some(false), Some(tag), tag);
    let renamed = publication::qualification_release(9, Some(9), Some(false), Some(other), tag);
    let draft = publication::qualification_release(9, Some(9), Some(true), Some(tag), tag);
    assert(accepted && !different && !renamed && !draft);
}

#[cfg(verus_keep_ghost)]
fn page_changes_require_a_public_exact_tag_and_preserve_current_pages(tag: &str, other: &str)
    requires tag@ != other@,
{
    let exact = publication::public_page_id(Some(73), Some(false), Some(tag), tag);
    let wrong = publication::public_page_id(Some(73), Some(false), Some(other), tag);
    let draft = publication::public_page_id(Some(73), Some(true), Some(tag), tag);
    assert(exact == Some(73u64) && wrong.is_none() && draft.is_none());
    let current = publication::public_page_change(Some(tag), tag, true);
    let rename = publication::public_page_change(Some(other), tag, true);
    let prepend = publication::public_page_change(Some(tag), tag, false);
    assert(current is Current && rename is Rename && prepend is Prepend);
}

}

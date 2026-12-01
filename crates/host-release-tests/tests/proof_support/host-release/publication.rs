#[cfg(verus_keep_ghost)]
use super::policy::native_delivery as delivery;

#[cfg(verus_keep_ghost)]
use super::policy::publication;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {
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

}

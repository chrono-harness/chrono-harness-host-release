#[cfg(verus_keep_ghost)]
#[path = "../../host-release/src/verified_recipe.rs"]
mod policy;

#[cfg(verus_keep_ghost)]
use policy::command;

use policy::delivery;

use policy::{DependencyResult, Invocation};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[cfg(verus_keep_ghost)]
mod identity;
#[cfg(verus_keep_ghost)]
mod originals;
#[cfg(verus_keep_ghost)]
mod query_tool;
#[cfg(verus_keep_ghost)]
mod registrations;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/host-release/publication.rs"]
mod publication_fixture;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/host-release/recipe.rs"]
mod recipe;

#[path = "proof_support/host-release/support/execution.rs"]
mod execution_fixture;

use execution_fixture::expect_recipe;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/host-release/support/frontend.rs"]
mod frontend_fixture;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/host-release/staging.rs"]
mod staging_fixture;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/host-release/support/release_tool.rs"]
mod tool_fixture;

verus! {
#[cfg(verus_keep_ghost)]
fn publication_declaration_precedes_the_original_path(sample:u8) {
    use policy::publication::{config_scope, declared_path};
    let repository = Some(("org","repo"));
    let workflow = if sample == 0 { 0u64 } else { 11u64 };
    let scope = config_scope(repository, workflow, true, "dev", "main");
    let path = if sample < 2 { ".github/workflows/sub/../check.yml" } else { ".github/workflows/check.yml" };
    let checked = declared_path(repository, workflow, true, "dev", "main", path,
        || -> (out:String)
            requires !scope,
            ensures out@ == "declaration error"@,
        { "declaration error".to_string() },
        |original:&str| -> (out:Result<(),String>)
            requires scope, original == path,
            ensures if sample == 1 { out matches Err(e) && e@ == "path error"@ }
                else { out == Ok(()) },
        { if sample == 1 { Err("path error".to_string()) } else { Ok(()) } },
    );
    if !scope { assert(checked matches Err(e) && e@ == "declaration error"@); }
    else if sample == 1 { assert(checked matches Err(e) && e@ == "path error"@); }
    else { assert(checked == Ok(())); }
}

#[cfg(verus_keep_ghost)]
fn publication_ownership_sync_requires_the_successful_original_event(sample:u8) {
    use policy::publication::append_ownership;
    let event = 17u8;
    let result = append_ownership(
        if sample == 0 { None } else { Some(31u8) }, &event,
        |writer:u8, value:&u8| -> (out:Result<u8,String>)
            requires sample > 0, writer == 31, *value == 17,
            ensures if sample == 1 { out matches Err(e) && e@ == "write error"@ }
                else { out == Ok(37u8) },
        { if sample == 1 { Err("write error".to_string()) } else { Ok(37) } },
        |writer:u8| -> (out:Result<(),String>)
            requires sample > 1, writer == 37,
            ensures if sample == 2 { out matches Err(e) && e@ == "sync error"@ }
                else { out == Ok(()) },
        { if sample == 2 { Err("sync error".to_string()) } else { Ok(()) } },
    );
    if sample == 1 { assert(result matches Err(e) && e@ == "write error"@); }
    else if sample == 2 { assert(result matches Err(e) && e@ == "sync error"@); }
    else { assert(result == Ok(())); }
}

#[cfg(verus_keep_ghost)]
fn plan_rows_keep_field_order_and_stop_at_the_first_line_error(fault:u8) {
    use policy::roadmap::{visit, visited};
    let fields = &[
        ("mode", "preview".to_string()),
        ("sha", "trusted".to_string()),
        ("tag", "v1.2.3".to_string()),
    ];
    let fields = fields.as_slice();
    let step = |writer:u8, field:&(&str,String)| -> (out:Result<u8,String>)
        ensures
            if writer == 0 && field.0@ == "mode"@ && field.1@ == "preview"@ {
                out == Ok(1u8)
            } else if writer == 1 && field.0@ == "sha"@ && field.1@ == "trusted"@ {
                if fault == 1 { out matches Err(e) && e@ == "write sha"@ } else { out == Ok(2u8) }
            } else if writer == 2 && field.0@ == "tag"@ && field.1@ == "v1.2.3"@ {
                if fault == 2 { out matches Err(e) && e@ == "write tag"@ } else { out == Ok(3u8) }
            } else { out matches Err(e) && e@ == "wrong field"@ },
    {
        let (key,value) = field;
        if writer == 0 && policy::same_text(key,"mode") && policy::same_text(value.as_str(),"preview") {
            Ok(1)
        } else if writer == 1 && policy::same_text(key,"sha") && policy::same_text(value.as_str(),"trusted") {
            if fault == 1 { Err("write sha".to_string()) } else { Ok(2) }
        } else if writer == 2 && policy::same_text(key,"tag") && policy::same_text(value.as_str(),"v1.2.3") {
            if fault == 2 { Err("write tag".to_string()) } else { Ok(3) }
        } else { Err("wrong field".to_string()) }
    };
    let result = visit(0u8, fields, step);
    assert forall|path:Seq<u8>, n:nat, last:u8|
        #[trigger] visited(0u8,fields@,step,path,n,last)
        implies last == n && (n >= 2 ==> fault != 1) && (n >= 3 ==> fault != 2) by {
        assert forall|j:int| 0 <= j < n implies
            #[trigger] step.ensures((path[j], &fields@[j]), Ok(path[j+1])) by {}
        if n >= 1 {
            let j = 0int;
            assert(0 <= j < n);
            assert(step.ensures((path[j], &fields@[j]), Ok(path[j+1])));
        }
        if n >= 2 {
            let j = 1int;
            assert(0 <= j < n);
            assert(step.ensures((path[j], &fields@[j]), Ok(path[j+1])));
        }
        if n >= 3 {
            let j = 2int;
            assert(0 <= j < n);
            assert(step.ensures((path[j], &fields@[j]), Ok(path[j+1])));
        }
    }
    if fault == 1 { assert(result matches Err(e) && e@ == "write sha"@); }
    else if fault == 2 { assert(result matches Err(e) && e@ == "write tag"@); }
    else { assert(result == Ok(3u8)); }
}

#[cfg(verus_keep_ghost)]
fn install_input_uses_only_the_successfully_read_bytes(bad_read: bool, bad_json: bool) {
    use policy::template_run::decode_input;
    let mut bytes = Vec::new();
    bytes.push(42u8);
    let input = if bad_read { Err("stream error".to_string()) } else { Ok(bytes) };
    let decoded = decode_input(
        input,
        |bytes: Vec<u8>| -> (out: Result<u8,String>)
            requires !bad_read, bytes@ == seq![42u8],
            ensures if bad_json { out matches Err(e) && e@ == "JSON error"@ } else { out == Ok(17u8) },
        { if bad_json { Err("JSON error".to_string()) } else { Ok(17) } },
    );
    if bad_read { assert(decoded matches Err(e) && e@ == "stream error"@); }
    else if bad_json { assert(decoded matches Err(e) && e@ == "JSON error"@); }
    else { assert(decoded == Ok(17u8)); }
}

#[cfg(verus_keep_ghost)]
struct InstallSyntaxFixture {
    sample: u8,
}

#[cfg(verus_keep_ghost)]
impl policy::template_run::InstallTagSyntax for InstallSyntaxFixture {
    type Pre = u8;

    closed spec fn prefix_spec<'a>(&self, tag:&'a str) -> Option<&'a str> {
        if self.sample == 0 { None } else { Some("2.0.0-rc.7+build") }
    }
    closed spec fn split_spec<'a>(&self, text:&'a str, delimiter:char) -> Option<(&'a str,&'a str)> {
        if text@ == "2.0.0-rc.7+build"@ && delimiter == '+' {
            Some(("2.0.0-rc.7", if self.sample == 1 { "" } else { "build" }))
        } else if text@ == "2.0.0-rc.7"@ && delimiter == '-' && self.sample != 6 {
            Some(("2.0.0", if self.sample == 3 { "" } else { "rc.7" }))
        } else { None }
    }
    closed spec fn build_spec(&self, text:&str) -> bool { text@ == "build"@ && self.sample != 2 }
    closed spec fn pre_spec(&self, text:&str) -> Option<u8> {
        if text@ == "rc.7"@ && self.sample != 4 { Some(7u8) } else { None }
    }

    fn prefix<'a>(&self, tag:&'a str) -> Option<&'a str> {
        if self.sample == 0 { None } else { Some("2.0.0-rc.7+build") }
    }
    fn split<'a>(&self, text:&'a str, delimiter:char) -> Option<(&'a str,&'a str)> {
        if policy::same_text(text,"2.0.0-rc.7+build") && delimiter == '+' {
            Some(("2.0.0-rc.7", if self.sample == 1 { "" } else { "build" }))
        } else if policy::same_text(text,"2.0.0-rc.7") && delimiter == '-' && self.sample != 6 {
            Some(("2.0.0", if self.sample == 3 { "" } else { "rc.7" }))
        } else { None }
    }
    fn build(&self, text:&str) -> bool { policy::same_text(text,"build") && self.sample != 2 }
    fn pre(&self, text:&str) -> Option<u8> {
        if policy::same_text(text,"rc.7") && self.sample != 4 { Some(7) } else { None }
    }
}

#[cfg(verus_keep_ghost)]
fn install_tag_preserves_the_build_and_prerelease_decisions(sample: u8) {
    use policy::template_run::{InstallTagSyntax, build_core, install_tag};
    let syntax = InstallSyntaxFixture { sample };
    let tag = install_tag(&syntax, "v2.0.0-rc.7+build", 0u8);
    assert(syntax.prefix_spec("v2.0.0-rc.7+build") == if sample == 0 { None } else { Some("2.0.0-rc.7+build") });
    if sample <= 4 { assert(tag.is_none()); }
    else {
        assert(syntax.split_spec("2.0.0-rc.7+build", '+') == Some(("2.0.0-rc.7", "build")));
        proof { reveal_strlit("build"); reveal_strlit("rc.7"); }
        assert(syntax.build_spec("build"));
        assert(build_core(&syntax,"2.0.0-rc.7+build") == Some("2.0.0-rc.7"));
        assert(syntax.split_spec("2.0.0-rc.7", '-') ==
            if sample == 6 { None } else { Some(("2.0.0", "rc.7")) });
        if sample == 6 {
            assert(tag matches Some((core,0u8)) && core@ == "2.0.0-rc.7"@);
        } else {
            assert(syntax.pre_spec("rc.7") == Some(7u8));
            assert(tag matches Some((core,7u8)) && core@ == "2.0.0"@);
        }
    }
}

#[cfg(verus_keep_ghost)]
struct InstallRowFixture {
    sample: u8,
    rows: &'static [u8],
}

#[cfg(verus_keep_ghost)]
impl policy::template_run::InstallRow for InstallRowFixture {
    type Asset = u8;
    closed spec fn tag_spec(&self) -> Option<&str> {
        if self.sample == 1 { None } else { Some("v2.0.0") }
    }
    closed spec fn assets_spec(&self) -> Option<&[u8]> {
        if self.sample == 2 { None } else { Some(self.rows) }
    }
    closed spec fn asset_names(rows: &[u8]) -> Seq<Option<&str>> { seq![Some("named"), None] }
    fn tag(&self) -> Option<&str> {
        if self.sample == 1 { None } else { Some("v2.0.0") }
    }
    fn assets(&self) -> Option<&[u8]> {
        if self.sample == 2 { None } else { Some(self.rows) }
    }
    fn names(rows:&[u8]) -> Vec<Option<&str>> {
        let mut names = Vec::new();
        names.push(Some("named"));
        names.push(None);
        names
    }
}

#[cfg(verus_keep_ghost)]
fn install_assets_come_from_the_selected_row_in_platform_order(sample: u8) {
    use policy::template_run::resolve_assets;
    let row = InstallRowFixture { sample, rows: &[11u8, 19u8] };
    let selected = if sample == 0 { Err("selection".to_string()) } else { Ok(&row) };
    let assets = resolve_assets(
        selected, "x/y", "linux-bin", "mac-bin",
        |repo:&str, tag:&str, name:&str, rows:&[u8], names:&[Option<&str>]| -> (out:Result<u8,String>)
            requires repo@ == "x/y"@, tag@ == "v2.0.0"@, rows@ == seq![11u8,19u8],
                names@ == seq![Some("named"),None], sample > 2,
                name@ == "linux-bin"@ || (sample > 3 && name@ == "mac-bin"@),
            ensures if name@ == "linux-bin"@ {
                if sample == 3 { out matches Err(e) && e@ == "linux first"@ } else { out == Ok(11u8) }
            } else if sample == 4 { out matches Err(e) && e@ == "mac second"@ } else { out == Ok(19u8) },
        {
            if policy::same_text(name,"linux-bin") {
                if sample == 3 { Err("linux first".to_string()) } else { Ok(11) }
            } else if sample == 4 { Err("mac second".to_string()) } else { Ok(19) }
        },
    );
    if sample == 0 { assert(assets matches Err(e) && e@ == "selection"@); }
    else if sample == 1 { assert(assets matches Err(e) && e@ == "missing release tag"@); }
    else if sample == 2 { assert(assets matches Err(e) && e@ == "missing release assets array"@); }
    else if sample == 3 { assert(assets matches Err(e) && e@ == "linux first"@); }
    else if sample == 4 { assert(assets matches Err(e) && e@ == "mac second"@); }
    else { assert(assets matches Ok((tag,11,19)) && tag@ == "v2.0.0"@); }
}

#[cfg(verus_keep_ghost)]
fn install_login_cannot_replace_an_explicit_result_or_decode_a_failed_exit(sample: u8) {
    use policy::template_run::{LoginToken, page_credentials};
    let token = page_credentials(
        |key:&'static str| -> (out:Option<u8>)
            requires key == "GITHUB_TOKEN" || (key == "GH_TOKEN" && sample > 0),
            ensures if key == "GITHUB_TOKEN" { out == if sample == 0 { Some(1u8) } else { None } }
                else { out == if sample == 1 { Some(2u8) } else { None } },
        {
            if policy::same_text(key,"GITHUB_TOKEN") {
                if sample == 0 { Some(1) } else { None }
            } else if sample == 1 { Some(2) } else { None }
        },
        || -> (out:LoginToken<u8>)
            requires sample > 1,
            ensures out == if sample == 2 { LoginToken::Absent }
                else if sample == 3 { LoginToken::Unavailable }
                else if sample == 4 { LoginToken::Output(Some(1),7u8) }
                else if sample == 5 { LoginToken::Output(Some(2),7u8) }
                else { LoginToken::Output(Some(0),7u8) },
        {
            if sample == 2 { LoginToken::Absent }
            else if sample == 3 { LoginToken::Unavailable }
            else if sample == 4 { LoginToken::Output(Some(1),7) }
            else if sample == 5 { LoginToken::Output(Some(2),7) }
            else { LoginToken::Output(Some(0),7) }
        },
        |value:u8| -> (out:Result<Option<String>,String>)
            requires (sample == 0 && value == 1) || (sample == 1 && value == 2),
            ensures if value == 1 { out matches Err(e) && e@ == "explicit invalid"@ }
                else { out matches Ok(Some(v)) && v@ == "explicit valid"@ },
        { if value == 1 { Err("explicit invalid".to_string()) } else { Ok(Some("explicit valid".to_string())) } },
        |value:u8| -> (out:Result<Option<String>,String>)
            requires value == 7,
            ensures out matches Ok(Some(v)) && v@ == "login stdout"@,
        { Ok(Some("login stdout".to_string())) },
    );
    if sample == 0 { assert(token matches Err(e) && e@ == "explicit invalid"@); }
    else if sample == 1 { assert(token matches Ok(Some(v)) && v@ == "explicit valid"@); }
    else if sample == 2 || sample == 4 { assert(token == Ok(None)); }
    else if sample == 3 { assert(token matches Err(e) && e@ == "could not run gh auth token"@); }
    else if sample == 5 { assert(token matches Err(e) && e@ == "gh auth token failed"@); }
    else { assert(token matches Ok(Some(v)) && v@ == "login stdout"@); }
}

#[cfg(verus_keep_ghost)]
fn install_curl_reaps_and_prioritizes_the_child_observation(sample: u8, write_error: bool) {
    use policy::template_run::finish_page_curl;
    let wrote = if write_error { Err(17u8) } else { Ok(()) };
    let status = finish_page_curl(wrote, || -> (out:Result<(Option<i32>,Option<i32>),u8>)
        ensures out == if sample == 0 { Err(29u8) }
            else if sample == 1 { Ok((Some(23i32),None)) }
            else if sample == 2 { Ok((None,Some(6i32))) }
            else if sample == 3 { Ok((None,None)) }
            else { Ok((Some(0i32),None)) },
    {
        if sample == 0 { Err(29) }
        else if sample == 1 { Ok((Some(23),None)) }
        else if sample == 2 { Ok((None,Some(6))) }
        else if sample == 3 { Ok((None,None)) }
        else { Ok((Some(0),None)) }
    });
    assert(status == if sample == 0 { Err(29u8) }
        else if sample == 1 { Ok(23i32) }
        else if sample == 2 { Ok(134i32) }
        else if sample == 3 { Ok(2i32) }
        else if write_error { Err(17u8) }
        else { Ok(0i32) });
}

#[cfg(verus_keep_ghost)]
fn pinned_git_chooses_the_descriptor_route_only_when_supplied(capability: bool) {
    use policy::committed::source_git;
    let fds = if capability { Some(71u8) } else { None };
    let invoke = source_git(
        fds,
        || -> (r: Result<u8, u8>)
            requires !capability,
            ensures r == Ok(11u8),
        { Ok(11) },
        |original: u8| -> (r: Result<u8, u8>)
            requires capability, original == 71,
            ensures r == Err(13u8),
        { Err(13) },
    );
    assert(invoke == if capability { Err(13u8) } else { Ok(11u8) });
}

#[cfg(verus_keep_ghost)]
fn update_cli_passes_only_the_inputs_after_the_original_event(fault: u8) {
    use policy::compatible_update::update_inputs;
    let input = update_inputs(
        |key: &'static str| -> (r: Result<String, String>)
            requires key == "GITHUB_EVENT_PATH" || (fault != 0 && key == "UPDATES")
                || (fault > 1 && key == "GITHUB_REPOSITORY"),
            ensures if key == "GITHUB_EVENT_PATH" { r matches Ok(v) && v@ == "event"@ }
                else if key == "UPDATES" { fault > 0 && (r matches Ok(v) && v@ == "updates"@) }
                else { fault > 1 && (r matches Ok(v) && v@ == "org/repo"@) },
        {
            if key == "GITHUB_EVENT_PATH" { Ok("event".to_string()) }
            else if key == "UPDATES" { Ok("updates".to_string()) }
            else { Ok("org/repo".to_string()) }
        },
        |path: String| -> (r: Result<u8, String>)
            requires path@ == "event"@,
            ensures if fault == 0 { r matches Err(e) && e@ == "pull error"@ } else { r == Ok(41u8) },
        { if fault == 0 { Err("pull error".to_string()) } else { Ok(41) } },
        |raw: String| -> (r: Result<u8, String>)
            requires fault > 0, raw@ == "updates"@,
            ensures if fault == 1 { r matches Err(e) && e@ == "update error"@ } else { r == Ok(42u8) },
        { if fault == 1 { Err("update error".to_string()) } else { Ok(42) } },
    );
    if fault == 0 {
        assert(input matches Err(e) && e@ == "pull error"@);
    } else if fault == 1 {
        assert(input matches Err(e) && e@ == "update error"@);
    } else {
        assert(input matches Ok((r, p, u)) && r@ == "org/repo"@ && p == 41 && u == 42);
    }
}

#[cfg(verus_keep_ghost)]
fn retained_stream_open_requires_the_original_parent(fault: u8) {
    use policy::process::open_retention;
    let opened = open_retention(
        21u8,
        "processes/3.stderr",
        |root: u8, dir: &str| -> (r: Result<(), u8>)
            requires root == 21, dir@ == "processes"@,
            ensures r == if fault == 0 { Err(5u8) } else { Ok(()) },
        { if fault == 0 { Err(5) } else { Ok(()) } },
        |root: u8, path: &str| -> (r: Result<u8, u8>)
            requires fault > 0, root == 21, path@ == "processes/3.stderr"@,
            ensures r == if fault == 1 { Err(17u8) } else { Ok(9u8) },
        { if fault == 1 { Err(17) } else { Ok(9) } },
    );
    assert(opened == if fault == 0 { Err(5u8) } else if fault == 1 { Err(17u8) } else { Ok(9u8) });
}

#[cfg(verus_keep_ghost)]
fn retained_read_checks_the_returned_file_and_subsecond_identity(fault: u8) {
    use policy::evidence::{FileIdentity, publish_observed, read_observed};
    let before = FileIdentity { dev: 1, ino: 20, len: 2, mtime: 4, mtime_nsec: 100 };
    let after = FileIdentity { mtime_nsec: 300, ..before };
    let read = read_observed(
        7u8,
        19,
        |file: u8, limit: u64| -> (r: Result<&[u8], String>)
            requires file == 7, limit == 19,
            ensures if fault == 0 { r matches Err(e) && e@ == "read error"@ }
                else { r matches Ok(bytes) && bytes@ == seq![2u8, 3u8] },
        { if fault == 0 { Err("read error".to_string()) } else { Ok(&[2, 3]) } },
        |file: u8| -> (r: Result<FileIdentity, String>)
            requires fault != 0, file == 7,
            ensures if fault == 1 { r matches Err(e) && e@ == "metadata error"@ } else { r == Ok(after) },
        { if fault == 1 { Err("metadata error".to_string()) } else { Ok(after) } },
    );
    match read {
        Err(error) => {
            assert(fault < 2);
            assert(error@ == if fault == 0 { "read error"@ } else { "metadata error"@ });
        },
        Ok((body, actual)) => {
            assert(fault > 1 && actual == after && body@ == seq![2u8, 3u8]);
            let mut used = 4u64;
            let copied = publish_observed(before, actual, body, &mut used, 6,
                |_: &[u8]| -> (r: Result<(), u8>) requires false, ensures r == Ok(()), { Ok(()) });
            assert(copied == Ok(false) && used == 4);
        },
    }
}

#[cfg(verus_keep_ghost)]
fn http_observations_keep_the_signed_magnitude_and_first_line() {
    use policy::release_document::{header_break, http_line, http_status_prefix, unix_seconds};
    let before = unix_seconds(Err(1));
    let after = unix_seconds(Ok(1));
    let epoch = unix_seconds(Err(0));
    let limit = unix_seconds(Err(u64::MAX));
    assert(before == -1 && after == 1 && epoch == 0 && limit == -(u64::MAX as int));
    let raw = [b'H', b'\n', b'\r', b'\n', 255u8, 0u8, b'\n'];
    let at = http_line(&raw);
    assert(at == 2) by {
        if at < 2 { assert(raw@[at as int - 1] != 10); }
        if at > 2 { assert(raw@[1] == 10); }
    }
    let crlf_input = [13u8, 10u8];
    let lf_input = [10u8];
    let space_input = [32u8, 10u8];
    let valid_input = [72u8, 84u8, 84u8, 80u8, 47u8, 50u8];
    let invalid_input = [72u8, 84u8, 84u8, 80u8, 50u8];
    let crlf = header_break(&crlf_input);
    let lf = header_break(&lf_input);
    let space = header_break(&space_input);
    let valid = http_status_prefix(&valid_input);
    let invalid = http_status_prefix(&invalid_input);
    assert(crlf_input@ =~= seq![13u8, 10u8]);
    assert(lf_input@ =~= seq![10u8]);
    assert(valid_input@.take(5) =~= seq![72u8, 84u8, 84u8, 80u8, 47u8]);
    assert(crlf);
    assert(lf);
    assert(!space);
    assert(valid);
    assert(!invalid);
}

#[cfg(verus_keep_ghost)]
fn http_response_keeps_the_original_failure<H: policy::release_document::ResponseHeaders>(
    headers: H, raw: &[u8], fault: u8,
)
    requires
        raw@ == (if fault == 0 { Seq::<u8>::empty() }
            else if fault == 3 { seq![83u8, 10u8] }
            else { seq![83u8, 10u8, 88u8, 10u8, 10u8, 89u8, 10u8] }),
{
    use policy::release_document::{decoded_header, empty_header_line, exact_line, read_response};
    let ghost initial = headers.observed();
    let decode = |line: &[u8]| -> (result: Result<(String, &str), String>)
        ensures result matches Err(e) && e@ == if line.len() > 0 && line@[0] == 88u8 {
            "first header error"@
        } else { "later header error"@ },
    {
        if !line.is_empty() && line[0] == b'X' { Err("first header error".to_string()) }
        else { Err("later header error".to_string()) }
    };
    let (out, Ghost(trace)) = read_response(
        raw, headers,
        |_: &[u8]| -> (result: Result<u16, String>)
            ensures if fault == 1 { result matches Err(e) && e@ == "status error"@ }
                else { result == Ok(200u16) },
        { if fault == 1 { Err("status error".to_string()) } else { Ok(200) } },
        decode,
    );
    proof {
        if let Some((first, status)) = trace.status {
            assert(first.len() == 2) by {
                assert(exact_line(raw@, 0, first));
                assert(raw@.skip(0) =~= raw@);
                if first.len() == 1 { assert(raw@[0] != 10); }
                if first.len() > 2 { assert(raw@[1] == 10); }
            }
            if status is Ok {
                assert(trace.rows.len() == 0) by {
                    if trace.rows.len() > 0 {
                        assert(decoded_header::<H, _>(raw@, decode, trace.rows[0], 2, initial));
                    }
                }
                if let Some(last) = trace.stop {
                    assert(exact_line(raw@, 2, last));
                    assert(fault == 2 || fault >= 4);
                    assert(last.len() == 2) by {
                        assert(raw@.skip(2)[0] == 88 && raw@.skip(2)[1] == 10);
                    }
                    assert(last@[0] == 88);
                    assert(!empty_header_line(last@));
                }
            }
        }
        assert(out matches Err(e) && e@ == if fault == 0 { "missing GitHub response"@ }
            else if fault == 1 { "status error"@ }
            else if fault == 3 { "incomplete GitHub response headers"@ }
            else { "first header error"@ });
    }
}

#[cfg(verus_keep_ghost)]
fn publication_origins_query_keeps_the_check_prefix_and_original_values(fault: u8) {
    use policy::component_cli::diagnostic::Failure;
    use policy::template_publish::{OriginsQuery, read_origins_query};
    let out = read_origins_query(
        |key: &'static str| -> (r: Result<u64, Failure>)
            requires key == "id" || (fault > 0 && key == "run_attempt"),
            ensures if key == "id" {
                if fault == 0 { r matches Err(e) && e.reason@ == "id error"@ } else { r == Ok(3u64) }
            } else {
                if fault == 1 { r matches Err(e) && e.reason@ == "attempt error"@ } else { r == Ok(2u64) }
            },
        {
            if key == "id" {
                if fault == 0 { Err(Failure::plain("ValueError", "id error".to_string())) } else { Ok(3) }
            } else if fault == 1 { Err(Failure::plain("ValueError", "attempt error".to_string())) }
            else { Ok(2) }
        },
        |key: &'static str| -> (r: Result<u64, Failure>)
            requires (fault > 1 && key == "GITHUB_RUN_ID") || (fault > 4 && key == "GITHUB_RUN_ATTEMPT"),
            ensures if key == "GITHUB_RUN_ID" {
                if fault == 2 { r matches Err(e) && e.reason@ == "run id error"@ } else { r == Ok(5u64) }
            } else {
                if fault == 5 { r matches Err(e) && e.reason@ == "run attempt error"@ } else { r == Ok(7u64) }
            },
        {
            if key == "GITHUB_RUN_ID" {
                if fault == 2 { Err(Failure::plain("KeyError", "run id error".to_string())) } else { Ok(5) }
            } else if fault == 5 { Err(Failure::plain("KeyError", "run attempt error".to_string())) }
            else { Ok(7) }
        },
        |key: &'static str| -> (r: Result<&'static str, Failure>)
            requires fault > 2, key == "file",
            ensures if fault == 3 { r matches Err(e) && e.reason@ == "workflow error"@ }
                else { r == Ok("check.yml") }
        {
            if fault == 3 { Err(Failure::plain("ValueError", "workflow error".to_string())) }
            else { Ok("check.yml") }
        },
        |id: u64, attempt: u64| -> (r: Result<u8, Failure>)
            requires fault > 3, id == 3, attempt == 2,
            ensures if fault == 4 { r matches Err(e) && e.reason@ == "check request error"@ }
                else { r == Ok(11u8) }
        {
            if fault == 4 { Err(Failure::plain("HTTPError", "check request error".to_string())) }
            else { Ok(11) }
        },
        |key: &'static str| -> (r: Result<&'static str, Failure>)
            requires fault > 5, key == "GITHUB_SHA",
            ensures if fault == 6 { r matches Err(e) && e.reason@ == "workflow sha error"@ }
                else { r == Ok("workflow-sha") }
        {
            if fault == 6 { Err(Failure::plain("KeyError", "workflow sha error".to_string())) }
            else { Ok("workflow-sha") }
        },
        |input: OriginsQuery<'static, u8>| -> (query: u8)
            requires fault > 6, input.check_id == 3, input.check_attempt == 2, input.run_id == 5,
                input.workflow == "check.yml", input.check == 11, input.current_attempt == 7,
                input.workflow_sha == "workflow-sha",
            ensures query == 19u8
        { 19 },
        |key: &'static str| -> (r: Result<u8, Failure>)
            requires fault > 6, key == "BUILD_RECEIPTS",
            ensures if fault == 7 { r matches Err(e) && e.reason@ == "receipts error"@ }
                else { r == Ok(23u8) }
        {
            if fault == 7 { Err(Failure::plain("KeyError", "receipts error".to_string())) }
            else { Ok(23) }
        },
    );
    match fault {
        0 => assert(out matches Err(e) && e.reason@ == "id error"@),
        1 => assert(out matches Err(e) && e.reason@ == "attempt error"@),
        2 => assert(out matches Err(e) && e.reason@ == "run id error"@),
        3 => assert(out matches Err(e) && e.reason@ == "workflow error"@),
        4 => assert(out matches Err(e) && e.reason@ == "check request error"@),
        5 => assert(out matches Err(e) && e.reason@ == "run attempt error"@),
        6 => assert(out matches Err(e) && e.reason@ == "workflow sha error"@),
        7 => assert(out matches Err(e) && e.reason@ == "receipts error"@),
        _ => assert(out == Ok((5u64, 19u8, 23u8))),
    }
}

#[cfg(verus_keep_ghost)]
fn publication_notes_require_the_original_reference_and_landing(stable: bool, landing: bool, binary: bool, fault: u8) {
    use policy::component_cli::diagnostic::Failure;
    use policy::template_publish::notes_after_ref;
    let out = notes_after_ref(
        "tags/v1", "source", 7u8, stable, landing, binary,
        |name: &str, sha: &str, reference: u8| -> (r: Result<(), Failure>)
            requires name == "tags/v1", sha == "source", reference == 7,
            ensures if fault == 0 { r matches Err(e) && e.reason@ == "reference failure"@ }
                else { r == Ok(()) }
        {
            if fault == 0 { Err(Failure::plain("ValueError", "reference failure".to_string())) }
            else { Ok(()) }
        },
        |is_stable: bool, sha: &str| -> (r: Result<String, Failure>)
            requires fault > 0, is_stable == stable, sha == "source",
            ensures if fault == 1 { r matches Err(e) && e.reason@ == "base failure"@ }
                else { r matches Ok(notes) && notes@ == "base notes"@ }
        {
            if fault == 1 { Err(Failure::plain("KeyError", "base failure".to_string())) }
            else { Ok("base notes".to_string()) }
        },
        |key: &'static str| -> (r: Result<u8, Failure>)
            requires landing, !binary, fault > 1, key == "LANDING",
            ensures if fault == 2 { r matches Err(e) && e.reason@ == "decode failure"@ }
                else { r == Ok(17u8) }
        {
            if fault == 2 { Err(Failure::plain("json.decoder.JSONDecodeError", "decode failure".to_string())) }
            else { Ok(17) }
        },
        |receipt: &u8, sha: &str| -> (same: bool)
            requires landing, !binary, fault > 2, *receipt == 17, sha == "source",
            ensures same == (fault != 3)
        { fault != 3 },
        |sha: &str, receipt: &u8, pretty: bool| -> (r: Result<String, Failure>)
            requires landing, !binary, fault > 3, sha == "source", *receipt == 17, !pretty,
            ensures if fault == 4 { r matches Err(e) && e.reason@ == "render failure"@ }
                else { r matches Ok(notes) && notes@ == "landing notes"@ }
        {
            if fault == 4 { Err(Failure::plain("ValueError", "render failure".to_string())) }
            else { Ok("landing notes".to_string()) }
        },
    );
    if fault == 0 {
        assert(out matches Err(e) && e.reason@ == "reference failure"@);
    } else if fault == 1 {
        assert(out matches Err(e) && e.reason@ == "base failure"@);
    } else if !landing {
        assert(out matches Ok(notes) && notes@ == "base notes"@);
    } else if binary {
        assert(out matches Err(e) && e.reason@ == "unexpected dependency landing for binary publication"@);
    } else if fault == 2 {
        assert(out matches Err(e) && e.reason@ == "decode failure"@);
    } else if fault == 3 {
        assert(out matches Err(e) && e.reason@ == "landing preview source differs from publication"@);
    } else if fault == 4 {
        assert(out matches Err(e) && e.reason@ == "render failure"@);
    } else {
        assert(out matches Ok(notes) && notes@ == "landing notes"@);
    }
}

#[cfg(verus_keep_ghost)]
fn publication_product_precedes_dist_and_returns_original_inputs(config: &'static u8, sample: u8)
    requires *config == 11,
{
    use policy::component_cli::diagnostic::Failure;
    use policy::template_publish::publication_inputs;
    proof {
        reveal_strlit(""); reveal_strlit("other"); reveal_strlit("copier"); reveal_strlit("binary");
        assert(""@ != "copier"@ && ""@ != "binary"@);
        assert("other"@ != "copier"@ && "other"@ != "binary"@);
        assert("copier"@ != "binary"@);
    }
    let kind = match sample {
        0 => None,
        1 => Some(""),
        2 => Some("other"),
        3 => Some("copier"),
        _ => Some("binary"),
    };
    let binary = match sample {
        4 => None,
        5 => Some(""),
        _ => Some("release-bin"),
    };
    let out = publication_inputs(
        config,
        |row: &'static u8, key: &'static str| -> (r: Option<&'static str>)
            requires *row == 11, key == "kind" || (sample >= 4 && key == "binary"),
            ensures r == if key == "kind" { kind } else { binary },
        { if key == "kind" { kind } else { binary } },
        |key: &'static str| -> (r: Result<&'static str, Failure>)
            requires key == "DIST", sample == 3 || sample >= 5,
            ensures if sample == 6 {
                r matches Err(e) && e.class == "KeyError" && e.reason@ == "'DIST'"@
                    && e.frames@ == seq!["main.dist"]
            } else { r == Ok("output-directory") },
        {
            if sample == 6 {
                proof {
                    reveal_strlit("'"); reveal_strlit("DIST"); reveal_strlit("'DIST'");
                    assert("'"@ + "DIST"@ + "'"@ =~= "'DIST'"@);
                }
                let error = Failure::key(key).at("main.dist");
                assert(error.frames@ =~= seq!["main.dist"]);
                Err(error)
            } else { Ok("output-directory") }
        },
    );
    match sample {
        0 => assert(out matches Err(e) && e.class == "ValueError" && e.reason@ == "missing "@ + "kind"@),
        1 | 2 => assert(out matches Err(e) && e.class == "ValueError" && e.reason@ == "unsupported product"@),
        3 => assert(out matches Ok((None, directory)) && directory == "output-directory"),
        4 => assert(out matches Err(e) && e.class == "ValueError" && e.reason@ == "missing "@ + "binary"@),
        5 => assert(out matches Ok((Some(name), directory)) && name == "" && directory == "output-directory"),
        6 => assert(out matches Err(e) && e.class == "KeyError" && e.reason@ == "'DIST'"@
            && e.frames@ == seq!["main.dist"]),
        _ => assert(out matches Ok((Some(name), directory)) && name == "release-bin" && directory == "output-directory"),
    }
}

#[cfg(verus_keep_ghost)]
fn publication_inputs_keep_provider_spelling_and_key_errors(key: &str) {
    use policy::template_publish::{required_number, required_text};
    let missing = required_text(None, key);
    let empty = required_text(Some(""), key);
    assert(missing.unwrap_err()@ == "missing "@ + key@ && empty == Ok(""));
    let native = required_number(Some(0), Some("1"), key);
    let invalid = required_number(None, None, key);
    assert(native == Ok(0) && invalid.unwrap_err()@ == "invalid "@ + key@);
    let padded = required_number(None, Some("+003"), key);
    let signed = required_number(None, Some("-3"), key);
    let bare = required_number(None, Some("+"), key);
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof {
        reveal_strlit("+003"); reveal_strlit("-3"); reveal_strlit("+");
        assert(vstd::string::is_ascii("+003") && vstd::string::is_ascii("-3") && vstd::string::is_ascii("+"));
        reveal_with_fuel(policy::native_delivery::decimal_value, 4);
        assert("+003".spec_bytes() =~= seq![43u8, 48, 48, 51]);
        assert("-3".spec_bytes() =~= seq![45u8, 51]);
        assert("+".spec_bytes() =~= seq![43u8]);
    }
    assert(padded == Ok(3));
    assert(signed.unwrap_err()@ == "invalid "@ + key@ && bare.unwrap_err()@ == "invalid "@ + key@);
}

#[cfg(verus_keep_ghost)]
fn publication_judges_require_the_exact_command() {
    use policy::template_publish::{Judge, select_judge};
    let publication = select_judge("template-publication-v1");
    let release = select_judge("template-release-v1");
    let origins = select_judge("template-binary-origins-v1");
    let wrong = select_judge("template-release-v1 ");
    assert(publication == Ok(Judge::Publication) && release == Ok(Judge::Release));
    assert(origins == Ok(Judge::Origins));
    proof {
        reveal_strlit("template-release-v1 "); reveal_strlit("template-release-v1");
        reveal_strlit("template-publication-v1"); reveal_strlit("template-binary-origins-v1");
        assert("template-release-v1 "@ != "template-release-v1"@);
        assert("template-release-v1 "@ != "template-publication-v1"@);
        assert("template-release-v1 "@ != "template-binary-origins-v1"@);
    }
    assert(wrong is Err && wrong->Err_0@ == "unknown publication judge "@ + "template-release-v1 "@);
}

#[cfg(verus_keep_ghost)]
fn publication_dispatch_preserves_the_request_and_selected_reply() {
    use policy::template_publish::dispatch_judge;
    let request: &[u8] = &[123u8,125u8];
    let unused = |_:&[u8]| -> (r:Result<u8,String>) requires false { Ok(0) };
    let no_release = |_:&[u8]| -> (r:Result<(),String>) requires false { Ok(()) };
    proof {
        reveal_strlit("template-publication-v1");
        reveal_strlit("template-release-v1");
        reveal_strlit("template-binary-origins-v1");
        reveal_strlit("template-release-v1 ");
    }
    let publication = dispatch_judge("template-publication-v1",request,0u8,
        |input:&[u8]| -> (r:Result<u8,String>)
            requires input@ == request@, ensures r == Ok(11u8) { Ok(11) },
        no_release,unused);
    assert(publication == Ok(11u8));
    let origins = dispatch_judge("template-binary-origins-v1",request,0u8,
        unused,no_release,
        |input:&[u8]| -> (r:Result<u8,String>)
            requires input@ == request@, ensures r == Ok(23u8) { Ok(23) });
    assert(origins == Ok(23u8));
    let release = dispatch_judge("template-release-v1",request,0u8,
        unused,
        |input:&[u8]| -> (r:Result<(),String>)
            requires input@ == request@, ensures r == Ok(()) { Ok(()) },
        unused);
    assert(release == Ok(0u8));
    let refused = dispatch_judge("template-release-v1",request,0u8,
        unused,
        |input:&[u8]| -> (r:Result<(),String>)
            requires input@ == request@, ensures r matches Err(e) && e@ == "release refused"@
            { Err("release refused".to_string()) },
        unused);
    assert(refused matches Err(e) && e@ == "release refused"@);
    let wrong = dispatch_judge("template-release-v1 ",request,0u8,unused,no_release,unused);
    assert(wrong matches Err(e) && e@ == "unknown publication judge "@ + "template-release-v1 "@);
}

#[cfg(verus_keep_ghost)]
fn platform_uses_last_job_and_original_upload(sha:&[u8], digest:&str, fault:u8)
    requires delivery::release_oid(sha@), digest.spec_bytes().len()==64,
        delivery::lower_hex(digest.spec_bytes()), digest@ != ""@,
{
    use policy::template_run::{BuildJob,BuildReceipt,Upload,OriginError,build_origin};
    let r = BuildReceipt {
        run:9, selected:if fault==0 { 7 } else { 9 }, current:3,
        attempt:if fault==1 { 4 } else { 2 }, artifact:61, head:"H", archive:digest,
        file:digest, downloaded:if fault <= 5 { "" } else { digest },
    };
    let upload = Upload { id:Some(if fault<=4 { 62 } else { 61 }), expired:Some(false),
        size:Some(1), run:Some(9), texts:&[] };
    let names = [Some("Build"),None,Some("Build")];
    let read = |i:usize| -> (job:BuildJob<'static>)
        ensures job.id==Some(31), job.run==Some(9), job.attempt==Some(2),
            job.evidence.passes("Build","H","Build and exercise the release binary"),
            job.evidence.passes("Build","H","Upload the exercised binary") == (i!=2 || fault>3),
    {
        let mut steps = Vec::new();
        steps.push((Some("Build and exercise the release binary"),Some("success")));
        if i!=2 || fault>3 {
            steps.push((Some("Upload the exercised binary"),Some("success")));
        }
        proof {
            assert(delivery::exercised_step(steps@,"Build and exercise the release binary"))
                by { assert(steps@[0].1==Some("success")); }
            if i!=2 || fault>3 {
                assert(delivery::exercised_step(steps@,"Upload the exercised binary"))
                    by { assert(steps@[1].1==Some("success")); }
            } else {
                reveal_strlit("Build and exercise the release binary");
                reveal_strlit("Upload the exercised binary");
            }
        }
        BuildJob { id:Some(31), run:Some(9), attempt:Some(2),
            evidence:delivery::JobEvidence { name:Some("Build"), conclusion:Some("success"), head:Some("H"), steps } }
    };
    let result = build_origin(&r,Some(9),Some(if fault==2 { 3 } else { 2 }),&[],
        Some("workflow_run"),Some(sha),&names,"Build",read,&upload);
    assert(names@[2]==Some("Build"));
    if fault<=1 { assert(result==Err(OriginError::Selection)); }
    else if fault==2 { assert(result==Err(OriginError::Workflow)); }
    else if fault==3 { assert(result==Err(OriginError::Job)); }
    else if fault==4 { assert(result==Err(OriginError::Artifact)); }
    else if fault==5 { assert(result==Err(OriginError::Download)); }
    else { assert(result==Ok(2usize)); }
}

#[cfg(verus_keep_ghost)]
fn check_precedes_macos_then_linux() {
    use policy::template_run::origin_pair;
    let never=|| -> (out:Result<u8,String>) requires false { Ok(0) };
    let mismatch = origin_pair(5,2,Some(5),Some(1),never,never);
    assert(mismatch matches Err(e) && e@=="different check attempt"@);
    let mac_error = origin_pair(5,2,Some(5),Some(2),
        || -> (out:Result<u8,String>) ensures out matches Err(e) && e@=="mac"@ { Err("mac".to_string()) },
        never);
    assert(mac_error matches Err(e) && e@=="mac"@);
    let first=|| -> (out:Result<u8,String>) ensures out==Ok(21u8) { Ok(21) };
    let linux_error=origin_pair(5,2,Some(5),Some(2),first,
        || -> (out:Result<u8,String>) ensures out matches Err(e) && e@=="lin"@ { Err("lin".to_string()) });
    assert(linux_error matches Err(e) && e@=="lin"@);
    let ok=origin_pair(5,2,Some(5),Some(2),first,
        || -> (out:Result<u8,String>) ensures out==Ok(42u8) { Ok(42) });
    assert(ok matches Ok(rows) && rows@[0]==21 && rows@[1]==42);
}

#[cfg(verus_keep_ghost)]
fn note_separators_follow_escaped_quotes_and_backslash_pairs() {
    use policy::template_publish::{NoteWrite, note_step};
    let open = note_step('"', false, false, false);
    assert(open == (NoteWrite::Copy, true, false));
    let one = note_step('\\', false, open.1, open.2);
    let two = note_step('\\', false, one.1, one.2);
    assert(one == (NoteWrite::Copy, true, true));
    assert(two == (NoteWrite::Copy, true, false));

    let end = note_step('"', false, two.1, two.2);
    assert(end == (NoteWrite::Copy, false, false));
    let comma = note_step(',', false, end.1, end.2);
    assert(comma == (NoteWrite::CopySpace, false, false));
    let nested = note_step('{', false, comma.1, comma.2);
    assert(nested == (NoteWrite::Copy, false, false));
    let colon = note_step(':', false, false, false);
    let indent = note_step(':', true, false, false);
    let newline = note_step(',', true, false, false);
    assert(colon == (NoteWrite::CopySpace, false, false));
    assert(indent == (NoteWrite::Copy, false, false));
    assert(newline == (NoteWrite::Copy, false, false));

    let three = note_step('\\', false, two.1, two.2);
    let quote = note_step('"', false, three.1, three.2);
    assert(three == (NoteWrite::Copy, true, true));
    assert(quote == (NoteWrite::Copy, true, false));
    let inner = note_step(',', false, quote.1, quote.2);
    let value = note_step(':', false, inner.1, inner.2);
    assert(inner == (NoteWrite::Copy, true, false));
    assert(value == (NoteWrite::Copy, true, false));

    // The transition preserves even a pending escape for DEL and non-ASCII.
    let del = note_step('\x7f', false, true, true);
    let wide = note_step('\u{1f600}', true, true, true);
    let tilde = note_step('~', false, true, false);
    assert(del == (NoteWrite::Utf16, true, true));
    assert(wide == (NoteWrite::Utf16, true, true));
    assert(tilde == (NoteWrite::Copy, true, false));
}

#[cfg(verus_keep_ghost)]
fn note_text_keeps_character_order_and_escape_state() {
    use policy::template_publish::{note_prefix, note_text};
    let raw = "\"\\\\\\\",:\",";
    let compact = note_text(raw, false);
    let pretty = note_text(raw, true);
    let encoded = note_text("é😀", false);
    proof {
        reveal_strlit("\"\\\\\\\",:\",");
        reveal_strlit("é😀");
        reveal_with_fuel(note_prefix, 10);
        assert(raw@ =~= seq!['"', '\\', '\\', '\\', '"', ',', ':', '"', ',']);
        assert("é😀"@ =~= seq!['é', '😀']);
        assert(compact@ =~= seq!['"', '\\', '\\', '\\', '"', ',', ':', '"', ',', ' ']);
        assert(pretty@ == raw@);
        assert(encoded@ =~= seq!['\\','u','0','0','e','9','\\','u','d','8','3','d',
            '\\','u','d','e','0','0']);
    }
}

#[cfg(verus_keep_ghost)]
fn reuse_both_observations_only_for_the_same_run_and_attempt(other_run:bool,fault:u8) {
    use policy::template_publish::attempt_records;
    let cached = Some(((7u64,2u64),11u8,12u8));
    let hit = attempt_records(0u8,7,2,cached,
        |_:u8,_:u64,_:u64| -> (out:Result<(u8,u8),u8>) requires false { Err(1) },
        |_:u8,_:u64,_:u64| -> (out:Result<u8,u8>) requires false { Err(2) });
    assert(hit == Ok(((7u64,2u64),11u8,12u8)));
    let id=if other_run { 8u64 } else { 7u64 };
    let attempt=if other_run { 2u64 } else { 3u64 };
    let fresh = attempt_records(1u8,id,attempt,cached,
        |s:u8,r:u64,a:u64| -> (out:Result<(u8,u8),u8>)
            requires s==1,r==id,a==attempt,
            ensures out==if fault==0 {Err(4u8)} else {Ok((2u8,21u8))},
        { if fault==0 {Err(4)} else {Ok((2,21))} },
        |s:u8,r:u64,a:u64| -> (out:Result<u8,u8>)
            requires fault!=0,s==2,r==id,a==attempt,
            ensures out==if fault==1 {Err(5u8)} else {Ok(22u8)},
        { if fault==1 {Err(5)} else {Ok(22)} });
    if fault==0 { assert(fresh==Err(4u8)); }
    else if fault==1 { assert(fresh==Err(5u8)); }
    else { assert(fresh==Ok(((id,attempt),21u8,22u8))); }
}

#[cfg(verus_keep_ghost)]
fn preview_skips_other_serials_and_failed_runs(found:bool) {
    use policy::template_plan::{first_preview,preview_attempt};
    let numbers=
        |i:usize| -> (n:Option<u64>) ensures n==if i==0 {Some(7u64)} else {Some(15u64)}
            { if i==0 {Some(7)} else {Some(15)} };
    let tested=|i:usize| -> (ok:bool) ensures ok==(i!=1 && found) { i!=1 && found };
    let chosen=first_preview(4,15,numbers,tested);
    assert(!tested.ensures((2usize,),false) || !found);
    if found {
        assert(chosen is Some && chosen.unwrap()<=2usize) by {
            if chosen is None || chosen.unwrap()>2 {
                assert((exists|n:Option<u64>| numbers.ensures((2usize,),n) && n!=Some(15u64)) || tested.ensures((2usize,),false));
            }
        }
    }
    if found { assert(chosen==Some(2usize)); } else { assert(chosen is None); }
    let id=preview_attempt(None,None);
    let missing=preview_attempt(Some(0),None);
    let invalid=preview_attempt(Some(3),Some(0));
    let good=preview_attempt(Some(3),Some(2));
    assert(id==Err("invalid id") && missing==Err("invalid attempt"));
    assert(invalid==Err("invalid preview attempt") && good==Ok((3u64,2u64)));
}

#[cfg(verus_keep_ghost)]
fn final_page_and_missing_publication_time(broken:bool) {
    use policy::template_plan::{following_page,release_history};
    let next=following_page(1,100);
    let end=following_page(2,1);
    let overflow=following_page(u64::MAX,100);
    assert(next==Ok(Some(2u64)) && end==Ok(None) && overflow==Err("release page limit"));
    let rows=release_history(101,|i:usize| -> (row:[Option<usize>;4])
        ensures row@.len()==4, row@[0]==Some(i),row@[1]==Some(8usize),row@[2]==Some(9usize),
            row@[3]==if broken && i==100 {None} else {Some(10usize)},
    { [Some(i),Some(8),Some(9),if broken && i==100 {None} else {Some(10)}] });
    if broken {
        if let Ok(list)=rows { assert(list@[100]@[0]==100); }
        assert(rows matches Err(e) && e@=="invalid release listing"@);
    } else {
        assert(rows is Ok);
        if let Ok(list)=rows {
            assert(list.len()==101 && list@[0]@[0]==0 && list@[100]@[0]==100 && list@[100]@[3]==10);
        }
    }
}

#[cfg(verus_keep_ghost)]
fn branch_comparison_precedes_the_judge(repo: &str, base: &str, head: &str, sample: u8, fault: u8) {
    let result = policy::template_plan::require_branch(repo, base, head,
        |repository: &str, from: &str, to: &str| -> (r: Result<u8, u8>)
            requires repository@ == repo@, from@ == base@, to@ == head@,
            ensures r == if fault == 0 { Err(7u8) } else { Ok(sample) },
        { if fault == 0 { Err(7) } else { Ok(sample) } },
        |kind: &str, seen: u8| -> (r: Result<(), u8>)
            requires fault != 0, kind@ == "contains"@, seen == sample,
            ensures r == if fault == 1 { Err(13u8) } else { Ok(()) },
        { if fault == 1 { Err(13) } else { Ok(()) } });
    if fault == 0 { assert(result == Err(7u8)); }
    else if fault == 1 { assert(result == Err(13u8)); }
    else { assert(result == Ok(())); }
}

#[cfg(verus_keep_ghost)]
fn stable_ref_must_precede_ancestry(fault:u8, sha:&str)
    requires sha.spec_bytes().len()==40, delivery::lower_hex(sha.spec_bytes()),
{
    use policy::template_plan::{direct_commit,stable_revision};
    let direct=direct_commit(Some("commit"),sha);
    let missing=direct_commit(None,sha);
    assert(direct && !missing);
    let stable=stable_revision(1u8,"v1.0.0",
        |s:u8,tag:&str| -> (out:Result<(u8,String),u8>)
            requires s==1,tag@=="v1.0.0"@,
            ensures if fault==0 {out==Err(8u8)} else {out matches Ok((n,c)) && n==2 && c@==sha@},
        {if fault==0 {Err(8)} else {Ok((2,sha.to_string()))}},
        |s:u8,base:&String,head:&str| -> (out:Result<(),u8>)
            requires s==2,base@==sha@,head@=="main"@,fault!=0,
            ensures out==if fault==1 {Err(9u8)} else {Ok(())},
        {if fault==1 {Err(9)} else {Ok(())}});
    if fault==0 {assert(stable==Err(8u8));}
    else if fault==1 {assert(stable==Err(9u8));}
    else {assert(stable matches Ok(s) && s@==sha@);}
}

#[cfg(verus_keep_ghost)]
fn covered_candidates_finish_at_stable(fault:u8) {
    use policy::template_plan::completed_release;
    let none=completed_release(None,"new",
        |_:&str,_:&str| -> (out:Result<bool,u8>) requires false { Ok(true) });
    assert(none==Ok(None));
    let action=completed_release(Some(("tag","old")),"new",
        |base:&str,head:&str| -> (out:Result<bool,u8>)
            requires base@=="old"@, head@=="new"@,
            ensures out==if fault==0 {Err(1u8)} else {Ok(fault==1)},
        { if fault==0 {Err(1)} else {Ok(fault==1)} });
    if fault==0 {assert(action==Err(1u8));}
    else if fault==1 {assert(action==Ok(Some(("tag","old"))));}
    else {assert(action==Ok(None));}
}

#[cfg(verus_keep_ghost)]
fn only_the_stable_action_consumes_the_preview_tag() {
    use policy::template_plan::{plan_fields,ReleaseOutput};
    let skip=plan_fields(ReleaseOutput::Ignore);
    assert(skip.len()==1 && skip@[0].1@=="complete"@);
    let complete=plan_fields(ReleaseOutput::Complete("S".to_string(),"v1".to_string()));
    assert(complete.len()==3 && complete@[0].1@=="complete"@ && complete@[1].1@=="S"@ && complete@[2].1@=="v1"@);
    let plain=plan_fields(ReleaseOutput::Preview("D".to_string(),"alpha".to_string(),None));
    assert(plain.len()==3 && plain@[0].1@=="preview"@);
    let preview=plan_fields(ReleaseOutput::Preview("D".to_string(),"alpha".to_string(),Some("receipt".to_string())));
    assert(preview.len()==4 && preview@[3].0=="landing" && preview@[3].1@=="receipt"@);
    let stable=plan_fields(ReleaseOutput::Stable("D".to_string(),"v2".to_string(),"alpha".to_string()));
    assert(stable.len()==4 && stable@[0].1@=="stable"@ && stable@[3].0=="preview" && stable@[3].1@=="alpha"@);
}

#[cfg(verus_keep_ghost)]
fn plan_output_stops_at_the_first_failure(fields: &[(&'static str, String)], fault: u8) {
    use policy::template_plan::emit_plan;
    let result = emit_plan(
        fields,
        |rows: &[(&'static str, String)]| -> (r: Result<(), u8>)
            requires rows@ == fields@,
            ensures r == if fault == 0 { Err(1u8) } else { Ok(()) }
        { if fault == 0 { Err(1) } else { Ok(()) } },
        || -> (r: Result<u8, u8>)
            requires fault != 0,
            ensures r == if fault == 1 { Err(2u8) } else { Ok(7u8) }
        { if fault == 1 { Err(2) } else { Ok(7) } },
        |path: &u8| -> (r: Result<u8, u8>)
            requires fault > 1, *path == 7,
            ensures r == if fault == 2 { Err(3u8) } else { Ok(8u8) }
        { if fault == 2 { Err(3) } else { Ok(8) } },
        |file: u8, rows: &[(&'static str, String)]| -> (r: Result<u8, u8>)
            requires fault > 2, file == 8, rows@ == fields@,
            ensures r == if fault == 3 { Err(4u8) } else { Ok(9u8) }
        { if fault == 3 { Err(4) } else { Ok(9) } },
        |file: u8, path: &u8| -> (r: Result<(), u8>)
            requires fault > 3, file == 9, *path == 7,
            ensures r == if fault == 4 { Err(5u8) } else { Ok(()) }
        { if fault == 4 { Err(5) } else { Ok(()) } },
    );
    match fault {
        0 => assert(result == Err(1u8)),
        1 => assert(result == Err(2u8)),
        2 => assert(result == Err(3u8)),
        3 => assert(result == Err(4u8)),
        4 => assert(result == Err(5u8)),
        _ => assert(result == Ok(())),
    }
}

#[cfg(verus_keep_ghost)]
fn binary_reads_keep_platform_order_and_the_complete_file_row(fault:u8) {
    use policy::template_publish::checksum_files;
    proof {
        reveal_strlit("mac"); reveal_strlit("linux"); reveal_strlit("NOTICE");
        assert("mac"@ != "linux"@ && "mac"@ != "NOTICE"@ && "linux"@ != "NOTICE"@);
    }
    let files = [("NOTICE", &[7u8] as &[u8])];
    let read = |name:&str| -> (out:Result<String,String>)
        ensures
            if name@ == "mac"@ {
                if fault == 0 { out matches Err(e) && e@ == "mac"@ }
                else { out matches Ok(v) && v@ == "mac"@ }
            } else if name@ == "linux"@ {
                if fault <= 1 { out matches Err(e) && e@ == "linux"@ }
                else { out matches Ok(v) && v@ == "linux"@ }
            } else {
                if fault <= 2 { out matches Err(e) && e@ == "file"@ }
                else { out matches Ok(v) && v@ == "fixed"@ }
            },
    {
        if policy::same_text(name,"mac") {
            if fault == 0 { Err("mac".to_string()) } else { Ok("mac".to_string()) }
        } else if policy::same_text(name,"linux") {
            if fault <= 1 { Err("linux".to_string()) } else { Ok("linux".to_string()) }
        } else {
            if fault <= 2 { Err("file".to_string()) } else { Ok("fixed".to_string()) }
        }
    };
    let rows = checksum_files(["mac","linux"], &files, read,
        |_:&[u8]| -> (s:String) ensures s@=="fixed"@ { "fixed".to_string() });
    match fault {
        0 => assert(rows matches Err(e) && e@=="mac"@),
        1 => assert(rows matches Err(e) && e@=="linux"@),
        2 => {
            assert(rows is Ok ==> rows.unwrap()@[2].0 == "NOTICE");
            assert(rows matches Err(e) && e@=="file"@);
        },
        _ => assert(rows matches Ok(r) && r.len()==3
            && r@[0].0=="mac" && r@[0].1@=="mac"@
            && r@[1].0=="linux" && r@[1].1@=="linux"@
            && r@[2].0=="NOTICE" && r@[2].1@=="fixed"@),
    }
}

#[cfg(verus_keep_ghost)]
fn platform_names_and_digest_rows_keep_the_exact_keys(bin:&str, a:&str,b:&str) {
    use policy::template_publish::{binary_names,release_assets};
    let pair=binary_names(bin);
    assert(pair[0]@ == bin@ + "-macos-aarch64"@);
    assert(pair[1]@ == bin@ + "-linux-x86_64"@);
    let rows=release_assets(&[("NOTICE",a),("SHA256SUMS",b)]);
    assert(rows.len()==2);
    assert(rows@[0].0=="NOTICE" && rows@[0].1@ == "sha256:"@ + a@);
    assert(rows@[1].0=="SHA256SUMS" && rows@[1].1@ == "sha256:"@ + b@);
}

#[cfg(verus_keep_ghost)]
fn preview_uses_the_first_matching_row_even_if_a_later_duplicate_has_a_pin() {
    use policy::template_plan::preview_pin;
    proof { reveal_strlit("missing"); reveal_strlit("tool"); }
    let broken = [(None,None),(Some("tool"),None),(Some("tool"),Some("later"))];
    let bad = preview_pin(&broken,"tool");
    assert(broken@[1].0 == Some("tool"));
    assert(bad matches Err(e) && e@=="missing digest"@);
    let good = [(Some("tool"),Some("one")),(Some("tool"),None)];
    let found = preview_pin(&good,"tool");
    assert(good@[0].0 == Some("tool"));
    assert(found == Ok("one"));
    let absent=preview_pin(&[(Some("tool"),None)],"missing");
    assert(absent matches Err(e) && e@=="missing preview asset "@+"missing"@);
}

#[cfg(verus_keep_ghost)]
fn preview_files_wait_for_publication_and_both_platforms(bin:&str) {
    use policy::template_plan::public_preview;
    proof { reveal_strlit(""); reveal_strlit("now"); }
    let never=|| -> (r:Result<u8,String>) requires false { Ok(0) };
    let private=public_preview(Some(""),false,None,None,never);
    assert(private matches Err(e) && e@=="preview has not been published"@);
    let plain=public_preview(Some("now"),false,None,None,never);
    assert(plain==Ok(None));
    let shape=public_preview(Some("now"),true,None,None,never);
    assert(shape matches Err(e) && e@=="missing preview assets"@);
    let no_tool=public_preview(Some("now"),true,Some(&[]),None,never);
    assert(no_tool matches Err(e) && e@=="missing binary"@);
    let no_mac=public_preview(Some("now"),true,Some(&[]),Some(bin),never);
    assert(no_mac matches Err(e) && e@ == "missing preview asset "@ + (bin@ + "-macos-aarch64"@));
}

#[cfg(verus_keep_ghost)]
fn preview_pairs_platforms_by_name_and_propagates_the_file_error(fail:bool) {
    use policy::template_plan::public_preview;
    proof {
        reveal_strlit("x"); reveal_strlit("-macos-aarch64"); reveal_strlit("-linux-x86_64");
        reveal_strlit("x-macos-aarch64"); reveal_strlit("x-linux-x86_64"); reveal_strlit("");
        assert("x-macos-aarch64"@ =~= "x"@ + "-macos-aarch64"@);
        assert("x-linux-x86_64"@ =~= "x"@ + "-linux-x86_64"@);
        assert("x-macos-aarch64"@[2] != "x-linux-x86_64"@[2]);
    }
    let rows=[(Some("x-linux-x86_64"),Some("L")),(Some("x-macos-aarch64"),Some("M"))];
    assert(rows@[0].0 == Some("x-linux-x86_64") && rows@[1].0 == Some("x-macos-aarch64"));
    let out=public_preview(Some("x"),true,Some(&rows),Some("x"),
        || -> (v:Result<u8,String>) ensures if fail {v matches Err(e) && e@=="read"@} else {v==Ok(8u8)}
        { if fail {Err("read".to_string())} else {Ok(8)} });
    if fail { assert(out matches Err(e) && e@=="read"@); }
    else {
        assert(out matches Ok(Some((pins,extra,sum))) && pins[0].1=="M" && pins[1].1=="L"
            && extra==8 && sum==("SHA256SUMS",None));
    }
}

#[cfg(verus_keep_ghost)]
fn downloaded_bytes_must_match_before_later_errors() {
    use policy::template_publish::{DigestRow, checked_prefix, checksum_files};
    proof { reveal_strlit("X"); reveal_strlit("Y"); }
    let files = [("B",&[1u8] as &[u8]),("A",&[2u8] as &[u8])];
    let read = |_:&str| -> (v:Result<String,String>) ensures v matches Ok(s) && s@=="X"@
        { Ok("X".to_string()) };
    let hash = |_:&[u8]| -> (s:String) ensures s@=="Y"@ { "Y".to_string() };
    let rows=checksum_files(["mac","linux"], &files, read, hash);
    proof {
        assert forall|checked:Seq<DigestRow>, i:int|
            #[trigger] checked_prefix(files@,read,hash,checked,i) implies i == 0 by {
            if i > 0 {
                assert(checked[2].0 == files@[0].0);
                assert(hash.ensures((files@[0].1,),checked[2].1));
                assert("X"@[0] != "Y"@[0]);
            }
        }
    }
    assert(rows matches Err(e) && e@ == "release file differs from fixed source: "@ + "B"@);
}

#[cfg(verus_keep_ghost)]
fn manifest_read_and_line_check_preserve_the_first_error(original:bool,fault:u8) {
    use policy::template_publish::checksums;
    let files:Result<u8,String> = if fault==0 { Err("files".to_string()) } else { Ok(3) };
    let result=checksums(files,original,
        |name:&'static str| -> (r:Result<(u8,u8),String>) requires fault>0, name=="SHA256SUMS",
            ensures if fault==1 { r matches Err(e) && e@=="open"@ } else {r==Ok((4u8,5u8))}
            {if fault==1 {Err("open".to_string())} else {Ok((4,5))}},
        |t:u8,l:u8| -> (r:Result<(),String>) requires fault>1,original,t==3,l==4,
            ensures if fault==2 {r matches Err(e) && e@=="script"@} else {r==Ok(())}
            {if fault==2 {Err("script".to_string())} else {Ok(())}},
        |t:u8,l:u8| -> (r:Result<(),String>) requires fault>1,!original,t==3,l==4,
            ensures if fault==2 {r matches Err(e) && e@=="local"@} else {r==Ok(())}
            {if fault==2 {Err("local".to_string())} else {Ok(())}},
        |m:u8| -> (s:String) ensures m==5 ==> s@=="raw"@ {"raw".to_string()});
    match fault {
        0=>assert(result matches Err(e) && e@=="files"@),
        1=>assert(result matches Err(e) && e@=="open"@),
        2=>assert(result matches Err(e) && e@==(if original {"script"@} else {"local"@})),
        _=>assert(result matches Ok((name,d)) && name=="SHA256SUMS" && d@=="raw"@),
    }
}

#[cfg(verus_keep_ghost)]
fn local_command_keeps_the_checkout_and_job() {
    use policy::local::{checkout_args,child_command,child_environment};
    let (clone,checkout) = checkout_args("git".to_string(),"a b".to_string(),"work dir".to_string(),"pin");
    assert(clone.len() == 6 && clone@[2]@ == "--no-hardlinks"@ && clone@[3]@ == "--no-checkout"@);
    assert(clone@[4]@ == "a b"@ && clone@[5]@ == "work dir"@);
    assert(checkout.len() == 4 && checkout@[2]@ == "--detach"@ && checkout@[3]@ == "pin"@);
    let env = child_environment("r","j","{}");
    assert(env[1] == ("CHRONO_RELEASE_RUN","r") && env[3] == ("CHRONO_RELEASE_JOB","j"));
    assert(env[4] == ("CHRONO_RELEASE_DEPENDENCIES","{}"));
    let unit = child_command("bin".to_string(),"dir".to_string(),"out".to_string(),"j",false);
    assert(unit.len() == 5 && unit@[3]@ == "--unit"@ && unit@[4]@ == "j"@);
    let collector = child_command("bin".to_string(),"dir".to_string(),"out".to_string(),"k",true);
    assert(collector.len() == 4 && collector@[3]@ == "--collect"@);
}

#[cfg(verus_keep_ghost)]
fn local_handoff_and_metadata_keep_first_errors() {
    use policy::local::{stage_handoff,write_dependencies};
    proof { reveal_strlit("success"); reveal_strlit("failure"); }
    let skip = stage_handoff("b",Some("failure"),
        |_:&str| -> (out:Result<(),u8>) requires false { Ok(()) });
    assert(skip == Ok(()));
    let refused = stage_handoff("b",Some("success"),
        |s:&str| -> (out:Result<(),u8>) requires s@ == "b"@ ensures out == Err(1u8) { Err(1u8) });
    assert(refused == Err(1u8));
    let ordinary = write_dependencies(false,|| -> (out:Result<(),u8>) requires false { Ok(()) });
    let metadata = write_dependencies(true,|| -> (out:Result<(),u8>) ensures out == Err(2u8) { Err(2u8) });
    assert(ordinary == Ok(()) && metadata == Err(2u8));
}

#[cfg(verus_keep_ghost)]
fn local_receipt_is_exact_and_cleanup_is_secondary() {
    use policy::local::{child_receipt,finish_child};
    let valid = [Some("local"),Some("r"),Some("1"),Some("j")];
    proof { reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("r"); reveal_strlit("j"); }
    expect_recipe(child_receipt(Some("passed"),Some("a"),&valid,Some(4),"a","r","j"));
    expect_recipe(!child_receipt(Some("passed"),Some("b"),&valid,Some(4),"a","r","j"));
    expect_recipe(!child_receipt(Some("passed"),Some("a"),&valid,Some(4),"a","j","r"));
    expect_recipe(!child_receipt(Some("passed"),Some("a"),&valid,Some(5),"a","r","j"));
    expect_recipe(!child_receipt(None,Some("a"),&valid,Some(4),"a","r","j"));
    let failed = finish_child(Err::<u8,u8>(3u8),
        || -> (out:Result<(),u8>) requires false { Ok(()) },
        || -> (out:bool) ensures out { true });
    assert(failed == Err((3u8,true)));
    let success = finish_child(Ok(5u8),
        || -> (out:Result<(),u8>) ensures out == Err(6u8) { Err(6u8) },
        || -> (out:bool) requires false { false });
    assert(success == Ok((5u8,Err(6u8))));
}


#[cfg(verus_keep_ghost)]
fn binding_args_strict() {
    use policy::native_delivery::{adoption_args,adoption_pair};
    let members = ["alpha","beta"];
    let args = adoption_args("h 1","m","d",&members);
    assert(args.len() == 11);
    assert(args@[0]@ == "adopt"@ && args@[1]@ == "--host-root"@ && args@[2]@ == "h 1"@);
    assert(args@[3]@ == "--manifest"@ && args@[4]@ == "m"@);
    assert(args@[5]@ == "--source-dir"@ && args@[6]@ == "d"@);
    assert(adoption_pair(args@,members@,0) && adoption_pair(args@,members@,1));
    assert(args@[7]@ == "--tool"@ && args@[8]@ == "alpha"@);
    assert(args@[9]@ == "--tool"@ && args@[10]@ == "beta"@);
}

#[cfg(verus_keep_ghost)]
fn binding_issuer_strict() {
    use policy::native_delivery::{selected_delivery,publication_lineage};
    proof {
        reveal_strlit("1"); reveal_strlit("01"); reveal_strlit("2");
        reveal_strlit("r"); reveal_strlit("s"); reveal_strlit("p");
    }
    let issuer = ["p","r","1"];
    expect_recipe(publication_lineage(true,&issuer,&issuer));
    expect_recipe(!publication_lineage(false,&issuer,&issuer));
    expect_recipe(!publication_lineage(true,&["p","r","01"],&issuer));
    expect_recipe(!publication_lineage(true,&["p","r","2"],&issuer));
    expect_recipe(!publication_lineage(true,&["p","s","1"],&issuer));
    expect_recipe(!publication_lineage(true,&["s","r","1"],&issuer));
    let previous = selected_delivery(Some("success"),"r","r",2,
        || -> (r:Result<u64,u8>) ensures r == Ok(1u64) { Ok(1u64) },
        || -> (r:Result<(),u8>) ensures r == Ok(()) { Ok(()) });
    assert(previous == Ok(true));
    let foreign = selected_delivery(Some("success"),"r","s",2,
        || -> (r:Result<u64,u8>) requires false { Err(1u8) },
        || -> (r:Result<(),u8>) requires false { Err(2u8) });
    assert(foreign == Ok(false));
    let future = selected_delivery(Some("success"),"r","r",2,
        || -> (r:Result<u64,u8>) ensures r == Ok(3u64) { Ok(3u64) },
        || -> (r:Result<(),u8>) requires false { Err(2u8) });
    assert(future == Ok(false));
    let bad_id = selected_delivery(Some("success"),"r","r",2,
        || -> (r:Result<u64,u8>) ensures r == Ok(2u64) { Ok(2u64) },
        || -> (r:Result<(),u8>) ensures r == Err(7u8) { Err(7u8) });
    assert(bad_id == Err(7u8));
}

#[cfg(verus_keep_ghost)]
fn delivery_ids_bind_the_publisher_and_dependency_row() {
    use policy::native_delivery::{decimal_value,delivery_numbers,delivery_outputs,positive};
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof {
        reveal_strlit("42"); reveal_strlit("2"); reveal_strlit("1");
        reveal_strlit("3"); reveal_strlit("8"); reveal_strlit("+8");
        reveal_strlit("success"); reveal_strlit("failure");
        assert(vstd::string::is_ascii("42") && vstd::string::is_ascii("2") &&
            vstd::string::is_ascii("1") && vstd::string::is_ascii("3") &&
            vstd::string::is_ascii("8") && vstd::string::is_ascii("+8"));
        assert(delivery::decimal("42".spec_bytes(),false));
        assert(delivery::decimal("2".spec_bytes(),false));
        assert(delivery::decimal("1".spec_bytes(),false));
        assert(delivery::decimal("3".spec_bytes(),false));
        assert(delivery::decimal("8".spec_bytes(),false));
        assert("+8".spec_bytes()[0] == 43);
        assert(!delivery::decimal("+8".spec_bytes(),false));
        reveal_with_fuel(decimal_value,3);
    }
    let invalid = "E_RELEASE_DELIVERY: invalid run, attempt or artifact identity";
    let signed = positive("+8");
    let pair = delivery_numbers("42","2");
    assert(signed == Err(invalid) && pair == Ok((42u64,2u64)));
    let bad_run = delivery_outputs("+8","2",None,None,None,None);
    let missing = delivery_outputs("42","2",None,None,None,None);
    assert(bad_run == Err(invalid) && missing == Err("E_RELEASE_DELIVERY: missing artifact_id"));
    let failed = delivery_outputs("42","2",Some("failure"),Some("+8"),Some("42"),Some("+8"));
    let future = delivery_outputs("42","2",Some("success"),Some("+8"),Some("42"),Some("3"));
    let bad = delivery_outputs("42","2",Some("success"),Some("+8"),Some("42"),Some("1"));
    assert(failed == Ok(None) && future == Ok(None) && bad == Err(invalid));
    let earlier = delivery_outputs("42","2",Some("success"),Some("8"),Some("42"),Some("1"));
    assert(earlier == Ok(Some(("8","42","1"))));
}

#[cfg(verus_keep_ghost)]
fn binding_command_strict() {
    use policy::native_delivery::command_output;
    let error = command_output(Err::<(i32,u8),i32>(32i32),
        |_:i32| -> (e:i32) requires false { 0 });
    assert(error == Err(32i32));
    let failure = command_output(Ok((37i32,1u8)),
        |code:i32| -> (e:i32) requires code == 37 ensures e == code { code });
    assert(failure == Err(37i32));
    let ok = command_output(Ok((0i32,4u8)),
        |_:i32| -> (e:i32) requires false { 0 });
    assert(ok == Ok(4u8));
}

#[cfg(verus_keep_ghost)]
fn binding_source_strict() {
    use policy::native_delivery::delivery_source;
    let revision = |i:u8, rev:&'static str| -> (r:Result<(u8,String),String>)
        requires (i == 0 && rev@ == "HEAD"@) || (i == 1 && rev@ == "HEAD^{tree}"@)
        ensures r is Ok && (r->Ok_0).0 == i+1 &&
            (r->Ok_0).1@ == (if i == 0 { "c"@ } else { "t"@ })
    {
        Ok((i+1, if i == 0 { "c".to_string() } else { "t".to_string() }))
    };
    let clean = delivery_source(0u8,revision,
        |n:u8| -> (r:Result<String,String>) requires n == 2
            ensures r is Ok && (r->Ok_0)@.len() == 0 { Ok(String::new()) });
    assert(clean is Ok && (clean->Ok_0).0@ == "c"@ && (clean->Ok_0).1@ == "t"@);
    proof { reveal_strlit("\n"); }
    let dirty = delivery_source(0u8,revision,
        |n:u8| -> (r:Result<String,String>) requires n == 2
            ensures r is Ok && (r->Ok_0)@ == "\n"@ { Ok("\n".to_string()) });
    assert(dirty is Err && (dirty->Err_0)@ == "E_RELEASE_DELIVERY: delivery requires fixed clean source"@);
}

#[cfg(verus_keep_ghost)]
fn binding_final_check_strict() {
    use policy::native_delivery::finish_installation;
    proof { reveal_strlit("c"); reveal_strlit("t"); reveal_strlit("x"); }
    let no_read = finish_installation("c","t",Err::<u8,String>("install".to_string()),
        || -> (o:Result<(String,String),String>) requires false { Err("git".to_string()) });
    assert(no_read is Err && (no_read->Err_0)@ == "install"@);
    let failed = finish_installation("c","t",Ok(5u8),
        || -> (o:Result<(String,String),String>) ensures o is Err && (o->Err_0)@ == "git"@
            { Err("git".to_string()) });
    assert(failed is Err && (failed->Err_0)@ == "git"@);
    let observe = || -> (o:Result<(String,String),String>)
        ensures o is Ok && (o->Ok_0).0@ == "c"@ && (o->Ok_0).1@ == "t"@
        { Ok(("c".to_string(),"t".to_string())) };
    let same = finish_installation("c","t",Ok(5u8),observe);
    let commit = finish_installation("x","t",Ok(5u8),observe);
    let tree = finish_installation("c","x",Ok(5u8),observe);
    assert(same == Ok(5u8));
    assert(commit is Err && (commit->Err_0)@ == "E_RELEASE_DELIVERY: source changed during installation"@);
    assert(tree is Err && (tree->Err_0)@ == "E_RELEASE_DELIVERY: source changed during installation"@);
}

#[cfg(verus_keep_ghost)]
fn delivery_outcome_strict() {
    use policy::native_delivery::finish_delivery;
    let selection = finish_delivery(Ok(None::<u8>),
        |status:&'static str,result:Option<u8>,failure:Option<String>| -> (w:Result<(),String>)
            requires status@ == "passed"@, result is None, failure is None,
            ensures w is Ok,
        { Ok(()) });
    assert(selection == Ok(0i32));
    let success = finish_delivery(Ok(Some(7u8)),
        |status:&'static str,result:Option<u8>,failure:Option<String>| -> (w:Result<(),String>)
            requires status@ == "passed"@, result == Some(7u8), failure is None,
            ensures w is Ok,
        { Ok(()) });
    assert(success == Ok(0i32));
    let io = finish_delivery(Ok(Some(9u8)),
        |status:&'static str,result:Option<u8>,failure:Option<String>| -> (w:Result<(),String>)
            requires status@ == "passed"@, result == Some(9u8), failure is None,
            ensures w is Err && (w->Err_0)@ == "write"@,
        { Err("write".to_string()) });
    assert(io is Err && (io->Err_0)@ == "write"@);
    let failed = finish_delivery(Err::<Option<u8>,String>("git".to_string()),
        |status:&'static str,result:Option<u8>,failure:Option<String>| -> (w:Result<(),String>)
            requires status@ == "failed"@, result is None, failure is Some,
                (failure->Some_0)@ == "git"@,
            ensures w is Ok,
        { Ok(()) });
    assert(failed is Err && (failed->Err_0)@ == "git"@);
    let both = finish_delivery(Err::<Option<u8>,String>("install".to_string()),
        |status:&'static str,result:Option<u8>,failure:Option<String>| -> (w:Result<(),String>)
            requires status@ == "failed"@, result is None, failure is Some,
                (failure->Some_0)@ == "install"@,
            ensures w is Err && (w->Err_0)@ == "disk"@,
        { Err("disk".to_string()) });
    assert(both is Err && (both->Err_0)@ == "install"@ + "\nreceipt.json: "@ + "disk"@);
}

#[cfg(verus_keep_ghost)]
fn installation_adoption_strict() {
    use policy::native_delivery::adopted_host;
    let lock = Some(".chrono-harness/distribution.json");
    let launcher = Some(".chrono-harness/install.sh");
    proof {
        reveal_strlit("v"); reveal_strlit("w");
        reveal_strlit(".chrono-harness/distribution.json");
        reveal_strlit(".chrono-harness/install.sh");
    }
    expect_recipe(adopted_host("v",Some("v"),lock,launcher));
    expect_recipe(!adopted_host("v",Some("w"),lock,launcher));
    expect_recipe(!adopted_host("v",Some("v"),None,launcher));
    expect_recipe(!adopted_host("v",Some("v"),lock,lock));
}

#[cfg(verus_keep_ghost)]
fn installation_files_strict() {
    use policy::native_delivery::{installation_entry,installation_files};
    proof {
        reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("-");
        reveal_strlit("p"); reveal_strlit("a-p"); reveal_strlit("b-p");
        assert("a-p"@ =~= "a"@ + "-"@ + "p"@);
        assert("b-p"@ =~= "b"@ + "-"@ + "p"@);
    }
    let first = ("a",Some("a-p"));
    let entries = [first,("b",Some("b-p"))];
    let names = installation_files("p",&entries);
    assert(names is Some);
    let files = names.unwrap();
    assert(files.len() == 4 && files@[0]@ == "release.json"@ && files@[1]@ == "install.sh"@);
    assert(files@[2]@ == "a-p"@ && files@[3]@ == "b-p"@);
    let missing = [first,("b",None)];
    let wrong = [first,("b",Some("a-p"))];
    let absent = installation_files("p",&missing);
    let swapped = installation_files("p",&wrong);
    assert(!installation_entry(missing@[1],"p"));
    assert(!installation_entry(wrong@[1],"p"));
    assert(absent is None && swapped is None);
}

#[cfg(verus_keep_ghost)]
fn installation_launcher_strict() {
    use policy::native_delivery::install_launcher;
    use policy::workflow_identity::Channel;
    let local = install_launcher(&Channel::Build,1u8,
        |n:u8| -> (r:Result<(u8,u8),u8>) requires n == 1 ensures r == Ok((2u8,3u8)) { Ok((2u8,3u8)) },
        |a:u8| -> (r:Result<(),u8>) requires a == 3 ensures r == Ok(()) { Ok(()) },
        |_:u8| -> (r:Result<u8,u8>) requires false { Ok(0u8) });
    assert(local == Ok((2u8,".chrono-harness/install.sh")));
    let invalid = install_launcher(&Channel::Build,1u8,
        |_:u8| -> (r:Result<(u8,u8),u8>) ensures r == Ok((2u8,3u8)) { Ok((2u8,3u8)) },
        |_:u8| -> (r:Result<(),u8>) ensures r == Err(4u8) { Err(4u8) },
        |_:u8| -> (r:Result<u8,u8>) requires false { Ok(0u8) });
    assert(invalid == Err(4u8));
    let published = install_launcher(&Channel::Preview,1u8,
        |_:u8| -> (r:Result<(u8,u8),u8>) requires false { Err(1u8) },
        |_:u8| -> (r:Result<(),u8>) requires false { Err(2u8) },
        |n:u8| -> (r:Result<u8,u8>) requires n == 1 ensures r == Ok(5u8) { Ok(5u8) });
    assert(published is Ok && (published->Ok_0).0 == 5 && (published->Ok_0).1@ == "install.sh"@);
    let failed = install_launcher(&Channel::Stable,1u8,
        |_:u8| -> (r:Result<(u8,u8),u8>) requires false { Err(1u8) },
        |_:u8| -> (r:Result<(),u8>) requires false { Err(2u8) },
        |_:u8| -> (r:Result<u8,u8>) ensures r == Err(7u8) { Err(7u8) });
    assert(failed == Err(7u8));
}

#[cfg(verus_keep_ghost)]
fn installation_inventory_strict() {
    use policy::native_delivery::installation_inventory;
    proof { reveal_strlit("a"); reveal_strlit("b"); }
    let pair = (Some("a"),"a");
    let fields = [pair,pair,pair,pair,pair];
    let expected:&[&str] = &["a","b"];
    expect_recipe(installation_inventory(&fields,2,expected,expected));
    expect_recipe(!installation_inventory(&fields,3,expected,expected));
    expect_recipe(!installation_inventory(&fields,2,&["a","a"],expected));
    let wrong = [pair,pair,pair,pair,(None,"")];
    expect_recipe(!installation_inventory(&wrong,2,expected,expected));
}

#[cfg(verus_keep_ghost)]
fn installation_file_strict() {
    use policy::native_delivery::installed_file;
    proof { reveal_strlit("s"); reveal_strlit("x"); }
    let row = (Some("p"),Some("s"),Some(9u64));
    let asset = (Some("s"),Some(9u64));
    let executable = installed_file("p","s",9,row,asset,
        || -> (r:Result<u32,u8>) ensures r == Ok(0o100001u32) { Ok(0o100001u32) });
    assert((0o100001u32 & 73u32) != 0) by(bit_vector);
    assert(executable == Ok(true));
    let denied = installed_file("p","s",9,row,asset,
        || -> (r:Result<u32,u8>) ensures r == Err(7u8) { Err(7u8) });
    assert(denied == Err(7u8));
    let changed = installed_file("p","s",9,row,(Some("x"),Some(9)),
        || -> (r:Result<u32,u8>) ensures r == Err(7u8) { Err(7u8) });
    assert(changed == Ok(false));
    let truncated = installed_file("p","s",9,row,(Some("s"),Some(8)),
        || -> (r:Result<u32,u8>) ensures r == Err(7u8) { Err(7u8) });
    assert(truncated == Ok(false));
}

#[cfg(verus_keep_ghost)]
fn installation_records_strict() {
    use policy::native_delivery::installation_records;
    use policy::workflow_identity::Channel;
    let first:&[u8] = &[1u8];
    let second:&[u8] = &[2u8];
    let build = installation_records(&Channel::Build,&[first],
        |_:&[u8]| -> (r:Result<(),String>) requires false { Ok(()) },
        |s:&[u8]| -> (r:Result<u8,String>) requires s.len() == 1
            ensures r == Ok(s[0]) { Ok(s[0]) });
    assert(build == Ok(1u8));
    let published = installation_records(&Channel::Stable,&[first,second],
        |s:&[u8]| -> (r:Result<(),String>) requires s == first ensures r == Ok(()) { Ok(()) },
        |s:&[u8]| -> (r:Result<u8,String>) requires s.len() == 1
            ensures r == Ok(s[0]) { Ok(s[0]) });
    assert(published == Ok(2u8));
    let failed = installation_records(&Channel::Preview,&[first,second],
        |_:&[u8]| -> (r:Result<(),String>) ensures r is Err && (r->Err_0)@ == "prior"@
            { Err("prior".to_string()) },
        |_:&[u8]| -> (r:Result<u8,String>) ensures r == Ok(9u8) { Ok(9u8) });
    assert(failed is Err && (failed->Err_0)@ == "prior"@);
}

#[cfg(verus_keep_ghost)]
fn delivery_inventory_and_output_bind_platform_names() {
    use policy::native_delivery::{registered_delivery,assembled,package_name,publication_route,Route};
    use policy::workflow_identity::Channel;
    proof {
        reveal_strlit("gh"); reveal_strlit("git"); reveal_strlit("a"); reveal_strlit("b");
        reveal_strlit("t"); reveal_strlit("v"); reveal_strlit("c");
        reveal_strlit("chrono-release-delivery/v1");
    }
    let names:&[&str] = &["a","b"];
    let schema = "chrono-release-delivery/v1";
    expect_recipe(registered_delivery(schema,names,names,&["gh","git"]));
    expect_recipe(!registered_delivery(schema,names,&["a","a"],&["gh","git"]));
    expect_recipe(!registered_delivery(schema,names,names,&["gh","gh"]));
    expect_recipe(!registered_delivery("a",names,names,&["gh","git"]));
    let fields = [Some("v"),Some("c"),Some("t")];
    expect_recipe(assembled(&fields,"v","c","t",names,names));
    expect_recipe(!assembled(&fields,"v","t","c",names,names));
    expect_recipe(!assembled(&fields,"v","c","t",names,&["a"]));
    expect_recipe(!assembled(&[None,Some("c"),Some("t")],"","c","t",names,names));
    let key = package_name("a","b");
    assert(key@ == "a"@ + "-"@ + "b"@);
    expect_recipe(matches!(publication_route(&Channel::Build,"c","t","c","t"),Route::AssembleOnly));
    expect_recipe(matches!(publication_route(&Channel::Preview,"c","t","c","t"),Route::PublishPreview));
    expect_recipe(matches!(publication_route(&Channel::Stable,"c","t","c","t"),Route::PromotePreview));
    expect_recipe(matches!(publication_route(&Channel::Stable,"c","t","c","b"),Route::Reject));
    expect_recipe(matches!(publication_route(&Channel::Preview,"c","t","a","t"),Route::Reject));
}

#[cfg(verus_keep_ghost)]
fn delivery_keeps_the_selected_producer() {
    use policy::native_delivery::{load_promotion,selected_package};
    use policy::workflow_identity::Channel;
    let never = || -> (o:Result<u8,u8>) requires false { Err(1u8) };
    let current = load_promotion(&Channel::Preview,never);
    assert(current == Ok(None));
    let stable = load_promotion(&Channel::Stable,
        || -> (o:Result<u8,u8>) ensures o == Ok(7u8) { Ok(7u8) });
    assert(stable == Ok(Some(7u8)));
    let prior = selected_package(stable.unwrap(),"job","9","2",
        |_:&str,_:&str,_:&str| -> (o:Result<u8,u8>) requires false { Err(2u8) },
        |s:u8| -> (o:Result<u8,u8>) requires s == 7u8 ensures o == Ok(s) { Ok(s) });
    assert(prior == Ok(7u8));
    let failed = selected_package(current.unwrap(),"job","9","2",
        |job:&str,r:&str,a:&str| -> (o:Result<u8,u8>)
            requires job@ == "job"@ && r@ == "9"@ && a@ == "2"@
            ensures o == Err(4u8) { Err(4u8) },
        |_:u8| -> (o:Result<u8,u8>) requires false { Ok(0u8) });
    assert(failed == Err(4u8));
}

#[cfg(verus_keep_ghost)]
fn assembly_arguments_preserve_paths_and_versions() {
    use policy::native_delivery::{assemble_args,assemble_input};
    let paths:&[&str] = &["first dir","last dir"];
    let build = assemble_args(None,"v",paths,"out","x/y","curl");
    assert(build.len() == 11 && build@[0]@ == "assemble"@);
    assert(assemble_input(build@,1,paths@,0));
    assert(assemble_input(build@,1,paths@,1));
    assert(build@[1]@ == "--input"@ && build@[2]@ == "first dir"@);
    assert(build@[3]@ == "--input"@ && build@[4]@ == "last dir"@);
    let stable = assemble_args(Some("v-rc"),"v",paths,"out","x/y","my curl");
    assert(stable.len() == 15 && stable@[1]@ == "--from-version"@ && stable@[2]@ == "v-rc"@);
    assert(stable@[3]@ == "--version"@ && stable@[4]@ == "v"@);
    assert(assemble_input(stable@,5,paths@,0));
    assert(assemble_input(stable@,5,paths@,1));
    assert(stable@[6]@ == "first dir"@ && stable@[8]@ == "last dir"@);
    assert(stable@[9]@ == "--output"@ && stable@[10]@ == "out"@);
    assert(stable@[11]@ == "--base-url"@ && stable@[12]@
        == "https://github.com/"@ + "x/y"@ + "/releases/download/"@ + "v"@);
    assert(stable@[13]@ == "--curl"@ && stable@[14]@ == "my curl"@);
}


#[cfg(verus_keep_ghost)]
fn producer_ambiguity_precedes_syntax() {
    use policy::recipe::preview::{producer_at,producer_link};
    proof { reveal_strlit("Release run: "); }
    let empty = producer_link(&[],"x/y".as_bytes());
    assert(empty == Ok(None));
    let marker = "Release run: ".as_bytes();
    let mut body = Vec::new();
    body.extend_from_slice(marker);
    body.push(10u8);
    let second = body.len();
    body.extend_from_slice(marker);
    assert(producer_at(body@,0) && producer_at(body@,second as int));
    let duplicate = producer_link(body.as_slice(),"x/y".as_bytes());
    assert(duplicate == Err("ambiguous preview producer link"));
}

#[cfg(verus_keep_ghost)]
fn producer_keeps_the_suffix_after_the_first_separator(body: &[u8], repo: &[u8])
    requires body@ == "Release run: https://github.com/".spec_bytes()
        + repo@ + "/actions/runs/".spec_bytes()
        + "/attempts/".spec_bytes() + seq![51u8] + "/attempts/".spec_bytes() + seq![52u8],
        policy::workflow_identity::segment(body@,0,"Release run: ".spec_bytes()),
        forall|i:int| 0 <= i < body.len() ==> body@[i] != 10,
{
    use policy::recipe::preview::{producer_at,producer_link,producer_text};
    let ghost host = "Release run: https://github.com/".spec_bytes();
    let ghost path = "/actions/runs/".spec_bytes();
    let ghost sep = "/attempts/".spec_bytes();
    let ghost tail = sep + seq![51u8] + sep + seq![52u8];
    assert(producer_at(body@,0));
    assert forall|i:int| producer_at(body@,i) implies i == 0 by {
        if i > 0 { assert(body@[i-1] != 10); }
    }
    let out = producer_link(body,repo);
    assert(producer_text(body@,0,body.len() as int) =~= body@);
    assert(policy::recipe::preview::parsed_producer(body@,repo@,out));
    assert(policy::workflow_identity::segment(body@,0,host));
    assert(policy::workflow_identity::segment(body@,host.len() as int,repo@));
    assert(policy::workflow_identity::segment(body@,(host.len()+repo.len()) as int,path));
    assert(body@.skip((host.len()+repo.len()+path.len()) as int) =~= tail);
    assert(tail.take(sep.len() as int) =~= sep);
    assert(policy::roadmap::marker_at(tail,sep,0));
    assert(tail.skip(sep.len() as int) =~= seq![51u8] + sep + seq![52u8]);
    assert(out matches Ok(Some((run,attempt))) && run@.len() == 0
        && attempt@ == seq![51u8] + sep + seq![52u8]);
}

#[cfg(verus_keep_ghost)]
fn prior_run_rejects_before_later_observations() {
    use policy::recipe::preview::retained_workflow;
    let high = retained_workflow(3, Some(2), Some("head"), None, "dev", "old", "wf",
        |_:u64| -> (v:Result<(),String>) requires false { Ok(()) },
        |_:&str,_:&str| -> (v:Result<Vec<u8>,String>) requires false { Ok(Vec::new()) },
        |_:&str| -> (v:Result<Vec<u8>,String>) requires false { Ok(Vec::new()) });
    assert(high matches Err(e) && e@ == "previous package attempt exceeds published run"@);
    let invalid = retained_workflow(1, Some(2), Some("head"), None, "dev", "old", "wf",
        |n:u64| -> (v:Result<(),String>) requires n == 2,
            ensures v matches Err(e) && e@ == "bad run"@ { Err("bad run".to_string()) },
        |_:&str,_:&str| -> (v:Result<Vec<u8>,String>) requires false { Ok(Vec::new()) },
        |_:&str| -> (v:Result<Vec<u8>,String>) requires false { Ok(Vec::new()) });
    assert(invalid matches Err(e) && e@ == "bad run"@);
    let wrong_branch = retained_workflow(1, Some(1), Some("head"), None, "dev", "old", "wf",
        |n:u64| -> (v:Result<(),String>) requires n == 1, ensures v == Ok(()) { Ok(()) },
        |_:&str,_:&str| -> (v:Result<Vec<u8>,String>) requires false { Ok(Vec::new()) },
        |_:&str| -> (v:Result<Vec<u8>,String>) requires false { Ok(Vec::new()) });
    assert(wrong_branch matches Err(e) && e@ == "previous workflow differs from the released source"@);
    let pinned = retained_workflow(1, Some(1), Some("head"), Some("dev"), "dev", "head", "wf",
        |n:u64| -> (v:Result<(),String>) requires n == 1, ensures v == Ok(()) { Ok(()) },
        |_:&str,_:&str| -> (v:Result<Vec<u8>,String>) requires false { Ok(Vec::new()) },
        |_:&str| -> (v:Result<Vec<u8>,String>) requires false { Ok(Vec::new()) });
    assert(pinned == Ok("head"));
}

#[cfg(verus_keep_ghost)]
fn prior_workflow_uses_both_pinned_files(producer:Vec<u8>, source:Vec<u8>) {
    use policy::recipe::preview::retained_workflow;
    proof { reveal_strlit("head"); reveal_strlit("source"); }
    let ghost a = producer@;
    let ghost b = source@;
    let result = retained_workflow(1,Some(2),Some("head"),Some("dev"),"dev","source","wf",
        |n:u64| -> (v:Result<(),String>) requires n == 2, ensures v == Ok(()) { Ok(()) },
        |h:&str,p:&str| -> (v:Result<Vec<u8>,String>)
            requires h == "head", p == "wf", ensures v matches Ok(x) && x@ == a { Ok(producer) },
        |p:&str| -> (v:Result<Vec<u8>,String>)
            requires p == "wf", ensures v matches Ok(x) && x@ == b { Ok(source) });
    assert(a == b ==> result == Ok("head"));
    assert(a != b ==> (result matches Err(e) && e@ == "previous workflow differs from the released source"@));
}

#[cfg(verus_keep_ghost)]
fn prior_workflow_returns_the_first_read_error() {
    use policy::recipe::preview::retained_workflow;
    proof { reveal_strlit("head"); reveal_strlit("source"); }
    let first = retained_workflow(1,Some(2),Some("head"),Some("dev"),"dev","source","wf",
        |_:u64| -> (v:Result<(),String>) ensures v == Ok(()) { Ok(()) },
        |_:&str,_:&str| -> (v:Result<Vec<u8>,String>)
            ensures v matches Err(e) && e@ == "producer"@ { Err("producer".to_string()) },
        |_:&str| -> (v:Result<Vec<u8>,String>) requires false { Ok(Vec::new()) });
    assert(first matches Err(e) && e@ == "producer"@);
    let second = retained_workflow(1,Some(2),Some("head"),Some("dev"),"dev","source","wf",
        |_:u64| -> (v:Result<(),String>) ensures v == Ok(()) { Ok(()) },
        |_:&str,_:&str| -> (v:Result<Vec<u8>,String>) ensures v is Ok { Ok(Vec::new()) },
        |_:&str| -> (v:Result<Vec<u8>,String>)
            ensures v matches Err(e) && e@ == "fixed"@ { Err("fixed".to_string()) });
    assert(second matches Err(e) && e@ == "fixed"@);
}

#[cfg(verus_keep_ghost)]
fn retained_platform_binds_system_and_architecture() {
    use policy::recipe::preview::retained_platform;
    proof {
        reveal_strlit("Linux"); reveal_strlit("linux-"); reveal_strlit("x64");
        reveal_strlit("linux-x64"); reveal_strlit("linux-aarch64");
        reveal_strlit("macos-"); reveal_strlit("macos-aarch64"); reveal_strlit("macos-x64");
        reveal_strlit("Darwin"); reveal_strlit("aarch64"); reveal_strlit("arm64");
    }
    assert("linux-x64"@ =~= "linux-"@ + "x64"@);
    assert("macos-x64"@ =~= "macos-"@ + "x64"@);
    assert("macos-aarch64"@ =~= "macos-"@ + "aarch64"@);
    let linux = retained_platform(Some("Linux"),Some("x64"),"linux-x64");
    let mac = retained_platform(Some("Darwin"),Some("aarch64"),"macos-aarch64");
    let intel = retained_platform(Some("Darwin"),Some("x64"),"macos-x64");
    let other = retained_platform(Some("Linux"),Some("x64"),"linux-aarch64");
    let absent = retained_platform(Some("Darwin"),None,"macos-x64");
    assert(linux == Some(("Linux","x64")) && mac == Some(("Darwin","arm64")));
    assert(intel == Some(("Darwin","x64")) && other == None && absent == None);
}

#[cfg(verus_keep_ghost)]
fn public_names_fail_in_source_order_even_without_a_package() {
    use policy::recipe::preview::{PublicAsset, verify_assets};
    let listed = PublicAsset { name:Some("x"), state:None, size:&ToolField(1), digest:None };
    let repeat = PublicAsset { name:Some("x"), state:None, size:&ToolField(2), digest:None };
    let unnamed = PublicAsset { name:None, state:None, size:&ToolField(0), digest:None };
    let rows = [listed,repeat,unnamed];
    let dup = verify_assets(Some(&rows),None);
    assert(rows@[0].name == Some("x") && rows@[1].name == Some("x"));
    assert(dup matches Err(e) && e@ == "duplicate public asset"@);

    let bad = [
        PublicAsset { name:None, state:None, size:&ToolField(1), digest:None },
        PublicAsset { name:Some("x"), state:None, size:&ToolField(2), digest:None },
        PublicAsset { name:Some("x"), state:None, size:&ToolField(3), digest:None },
    ];
    let absent = verify_assets(Some(&bad),None);
    assert(bad@[0].name == None);
    assert(absent matches Err(e) && e@ == "missing public asset name"@);
    let empty = verify_assets::<ToolField>(Some(&[]),None);
    assert(empty matches Err(e) && e@ == "missing previous package assets"@);
    let missing = verify_assets::<ToolField>(None,None);
    assert(missing matches Err(e) && e@ == "missing published assets"@);
}

#[cfg(verus_keep_ghost)]
fn package_paths_bind_the_correct_row_and_the_first_failure() {
    use policy::recipe::preview::{PackagedAsset, PublicAsset, verify_assets, indexed, asset_result,
        package_result, first_bad_name, public_index, check_asset};
    proof {
        reveal_strlit("x"); reveal_strlit("y"); reveal_strlit("z");
        reveal_strlit("sha256:"); reveal_strlit("sha256:a"); reveal_strlit("a");
    }
    assert("sha256:a"@ =~= "sha256:"@ + "a"@);
    let rows:&[PublicAsset<ToolField>] = &[
        PublicAsset { name:Some("x"), state:None, size:&ToolField(1), digest:None },
        PublicAsset { name:Some("y"), state:Some("uploaded"), size:&ToolField(2), digest:Some("sha256:a") },
    ];
    assert(rows@[0].name == Some("x") && rows@[1].name == Some("y"));
    proof {
        assert forall|slots:Map<Seq<char>,usize>| #[trigger] indexed(rows@,2,slots) implies
            slots.contains_key("x"@) && slots["x"@] == 0
            && slots.contains_key("y"@) && slots["y"@] == 1 && !slots.contains_key("z"@) by {
            assert(rows@[0].name == Some("x") && rows@[1].name == Some("y"));
            if slots.contains_key("z"@) {
                assert(slots["z"@] == 0 || slots["z"@] == 1);
            }
        }
    }
    let index = public_index(rows);
    assert(index is Ok);
    let slots = index.unwrap();
    let ok = verify_assets(Some(rows),Some(&[
        PackagedAsset { path:Some("y"), size:&ToolField(2), hash:Some("a") },
    ]));
    assert(ok is Ok);
    let files:&[PackagedAsset<ToolField>] = &[
        PackagedAsset { path:Some("y"), size:&ToolField(2), hash:Some("a") },
        PackagedAsset { path:Some("z"), size:&ToolField(2), hash:None },
        PackagedAsset { path:None, size:&ToolField(2), hash:None },
    ];
    let later = verify_assets(Some(rows),Some(files));
    proof {
        if later is Err { assert(!first_bad_name(rows@,(later->Err_0)@)); }
        let slots = choose|s:Map<Seq<char>,usize>| indexed(rows@,2,s)
            && package_result(rows@,s,Some(files),later);
        assert(indexed(rows@,2,slots) && package_result(rows@,slots,Some(files),later));
        if later is Ok {
            assert(asset_result(rows@,slots,&files[1],Ok(())));
        }
        assert(!asset_result(rows@,slots,&files[1],Ok(())));
        assert(policy::receipt::Field::equals(rows@[1].size,files@[0].size));
        assert(asset_result(rows@,slots,&files[0],Ok(())));
        assert(later is Err);
        assert(asset_result(rows@,slots,&files[1],later));
    }
    assert(later matches Err(e) && e@ == "missing public asset: "@ + "z"@);
    let missing = check_asset(rows,&slots,&PackagedAsset { path:Some("x"), size:&ToolField(1), hash:None });
    assert(missing matches Err(e) && e@ == "missing packaged asset digest"@);
    let wrong = check_asset(rows,&slots,&PackagedAsset { path:Some("y"), size:&ToolField(1), hash:Some("a") });
    assert(wrong matches Err(e) && e@ == "public asset differs from previous collector: "@ + "y"@);
}

#[cfg(verus_keep_ghost)]
fn public_size_and_receipt_identity_are_independent() {
    use policy::recipe::preview::{retained_public,retained_receipt,ReceiptError,retained_fields};
    proof {
        reveal_strlit("sha256:"); reveal_strlit("a"); reveal_strlit("b");
        reveal_strlit("sha256:a"); reveal_strlit("receipt.json");
    }
    assert("sha256:a"@ =~= "sha256:"@ + "a"@);
    let good = retained_public(Some("uploaded"),&ToolField(4),&ToolField(4),Some("sha256:a"),"a");
    let short = retained_public(Some("uploaded"),&ToolField(3),&ToolField(4),Some("sha256:a"),"a");
    let raw = retained_public(Some("uploaded"),&ToolField(4),&ToolField(4),Some("a"),"a");
    let missing = retained_public(None,&ToolField(4),&ToolField(4),Some("sha256:a"),"a");
    assert(good && !short && !raw && !missing);
    let stale = retained_fields(&[(&ToolField(1),&ToolField(1)),(&ToolField(2),&ToolField(3))]);
    assert(!stale) by {
        if stale {
            let fields = [(&ToolField(1),&ToolField(1)),(&ToolField(2),&ToolField(3))];
            assert(policy::receipt::Field::equals(fields@[1].0,fields@[1].1));
        }
    }
    let inherited = retained_receipt(Some("b"),None,None,"a");
    let current = retained_receipt(None,Some("receipt.json"),Some("b"),"a");
    let matched = retained_receipt(Some("a"),Some("receipt.json"),Some("a"),"a");
    assert(inherited == Err(ReceiptError::Inherited));
    assert(current == Err(ReceiptError::Declared) && matched == Ok(()));
}

#[cfg(verus_keep_ghost)]
fn recovery_trigger_and_first_registered_pair(github:bool, result:Option<&str>) {
    use policy::recipe::preview::{recovery_rows,recovery_consumer};
    proof { reveal_strlit("some"); reveal_strlit("other"); reveal_strlit("ok"); reveal_strlit("skipped"); }
    let invalid = recovery_rows(github,None);
    let rows = [("job",Some("ok")),("other",result)];
    let picked = recovery_rows(github,Some(&rows));
    let ghost trigger = github && (result matches Some(s) && s@ == "skipped"@);
    assert(invalid == Err("invalid release needs"));
    assert(trigger ==> (picked matches Ok(Some(r)) && r@ == rows@));
    assert(!trigger ==> picked == Ok(None));
    let bindings = [("x","other","a"),("y","some","b"),("z","some","c")];
    let consumer = recovery_consumer("some",&bindings);
    let missing = recovery_consumer("ok",&bindings);
    assert(consumer == Ok(("y","b")));
    assert(missing == Err("unregistered recovery consumer"));
}

#[cfg(verus_keep_ghost)]
fn recovery_source_stops_at_the_first_error(step:u8) {
    use policy::recipe::preview::pinned_plan;
    proof { reveal_strlit("old"); reveal_strlit("pin"); }
    let v = pinned_plan("linux","front","29","2",
        |job:&str,run:&str,attempt:&str| -> (r:Result<Option<&'static str>,String>)
            requires job == "front",run == "29",attempt == "2",
            ensures if step == 0 { r matches Err(e) && e@ == "front"@ }
                else if step == 1 { r == Ok(None) } else { r == Ok(Some("pin")) }
            { if step == 0 { Err("front".to_string()) }
                else if step == 1 { Ok(None) } else { Ok(Some("pin")) } },
        |platform:&str| -> (r:Result<Option<u8>,String>)
            requires step >= 2, platform == "linux",
            ensures if step == 2 { r matches Err(e) && e@ == "delivery"@ }
                else if step == 3 { r == Ok(None) } else { r == Ok(Some(7)) }
            { if step == 2 { Err("delivery".to_string()) }
                else if step == 3 { Ok(None) } else { Ok(Some(7u8)) } },
        |p:u8| -> (r:Result<(String,u8),String>)
            requires step >= 4, p == 7,
            ensures if step == 4 { r matches Err(e) && e@ == "read"@ }
                else { r matches Ok((hash,bytes)) && bytes == 19
                    && hash@ == (if step == 5 { "old"@ } else { "pin"@ }) }
            { if step == 4 { Err("read".to_string()) }
                else { Ok(((if step == 5 { "old" } else { "pin" }).to_string(),19u8)) } });
    assert(step == 0 ==> (v matches Err(e) && e@ == "front"@));
    assert(step == 1 ==> (v matches Err(e) && e@ == "missing frontend selection digest"@));
    assert(step == 2 ==> (v matches Err(e) && e@ == "delivery"@));
    assert(step == 3 ==> (v matches Err(e) && e@ == "unregistered recovery platform"@));
    assert(step == 4 ==> (v matches Err(e) && e@ == "read"@));
    assert(step == 5 ==> (v matches Err(e) && e@ == "preview decision differs from selected frontend"@));
    assert(step > 5 ==> v == Ok(19));
}

#[cfg(verus_keep_ghost)]
fn recovery_requires_each_header_field_before_decoding(schema:Option<&str>, name:Option<&str>,
    channel:Option<&str>, current:u8, start:Option<u64>) {
    use policy::recipe::preview::{PlanHeader,recovery_plan};
    let ghost applicable = (schema matches Some(s) && s@ == "chrono-release-preview-plan/v1"@)
        && (name matches Some(n) && n@ == "linux"@)
        && (channel matches Some(c) && c@ == "preview"@) && current == 9;
    let h = PlanHeader { schema, platform:name, current:&ToolField(current), channel };
    let v = recovery_plan(&[],"linux",&ToolField(9),h,
        || -> (r:Result<Vec<(String,u8)>,String>)
            requires applicable,
            ensures r matches Err(e) && e@ == "malformed origin"@,
            { Err("malformed origin".to_string()) }, start);
    assert(!applicable ==> (v matches Err(e)
        && e@ == "preview decision does not apply to this execution"@));
    assert(applicable ==> (v matches Err(e) && e@ == "malformed origin"@));
}

#[cfg(verus_keep_ghost)]
fn recovery_carries_both_matching_keys_and_the_exact_start(start:Option<u64>) {
    use policy::recipe::preview::{PlanHeader,recovery_plan,scoped_origins,in_needs};
    let h = PlanHeader { schema:Some("chrono-release-preview-plan/v1"), platform:Some("linux"),
        current:&ToolField(9), channel:Some("preview") };
    let rows = [("v",Some("success")),("b",Some("skipped"))];
    let v = recovery_plan(&rows,"linux",&ToolField(9),h,
        || -> (r:Result<Vec<(String,u8)>,String>)
            ensures r matches Ok(a) && a.len() == 3
                && a[0].0@ == "b"@ && a[0].1 == 11
                && a[1].0@ == "x"@ && a[1].1 == 22
                && a[2].0@ == "v"@ && a[2].1 == 33,
            { Ok(vec![("b".to_string(),11u8),("x".to_string(),22u8),("v".to_string(),33u8)]) }, start);
    proof {
        reveal_strlit("v"); reveal_strlit("b"); reveal_strlit("x");
        reveal_with_fuel(scoped_origins,4);
        assert(in_needs(rows@,"v"@)) by { assert(rows@[0].0@ == "v"@); }
        assert(in_needs(rows@,"b"@)) by { assert(rows@[1].0@ == "b"@); }
        assert(!in_needs(rows@,"x"@));
    }
    assert((start is None || start == Some(0u64)) ==>
        (v matches Err(e) && e@ == "missing original recovery start"@));
    assert((start matches Some(t) && t > 0) ==> (v matches Ok((a,n))
        && Some(n) == start && a.len() == 2 && a[0].0@ == "v"@ && a[0].1 == 33
        && a[1].0@ == "b"@ && a[1].1 == 11));
}

#[cfg(verus_keep_ghost)]
fn restored_receipt_needs_each_pin_and_exact_github_lineage(fields:Option<usize>,
    kind:Option<&str>,job:Option<&str>,run:Option<&str>,attempt:Option<&str>,
    digest:&str, unit:u8, release:u8) {
    use policy::recipe::preview::{RestoredLineage,restored_receipt};
    let row = RestoredLineage { fields,kind,job,run,attempt };
    let result = restored_receipt(digest,"digest",(&ToolField(unit),&ToolField(2)),
        (&ToolField(release),&ToolField(3)),row,"verify","29","1");
    let ghost accepted = digest@ == "digest"@ && unit == 2 && release == 3
        && fields == Some(4) && (kind matches Some(k) && k@ == "github"@)
        && (job matches Some(j) && j@ == "verify"@) && (run matches Some(r) && r@ == "29"@)
        && (attempt matches Some(a) && a@ == "1"@);
    assert(accepted ==> result == Ok(()));
    assert(!accepted ==> (result matches Err(e)
        && e@ == "restored original differs from the validated preview decision"@));
}

#[cfg(verus_keep_ghost)]
fn restored_member_stops_before_decoding(absent:bool, source:&u8) {
    use policy::recipe::preview::{RestoredMember,restore_member};
    proof { reveal_strlit("old"); reveal_strlit("out"); }
    let result = restore_member(if absent { None } else { Some("tool") },"linux",
        |key:&str| -> (m:RestoredMember<u8>)
            requires !absent, key == "tool",
            ensures m.path == Some("old"), m.destination == "out",
            { RestoredMember { identity:source, path:Some("old"),destination:"out" } },
        |_:&u8| -> (r:Result<u8,String>) requires false { Ok(0u8) },
        |_:String| -> (r:Result<u8,String>) requires false { Ok(0u8) },
        |_:u8,_:&str,_:u8| -> (r:Result<(),String>) requires false { Ok(()) });
    assert(absent ==> (result matches Err(e) && e@ == "expected a restored executable"@));
    assert(!absent ==> (result matches Err(e)
        && e@ == "restored member path differs from current release plan"@));
}

#[cfg(verus_keep_ghost)]
fn restored_member_uses_the_original_key_path_and_identity(source:&u8,invalid:bool,
    missing:bool,changed:bool) {
    use policy::recipe::preview::{RestoredMember,restore_member};
    proof {
        reveal_strlit("tool"); reveal_strlit("-"); reveal_strlit("linux"); reveal_strlit("tool-linux");
        assert("tool-linux"@ =~= "tool"@ + "-"@ + "linux"@);
    }
    let result = restore_member(Some("tool"),"linux",
        |key:&str| -> (m:RestoredMember<u8>)
            requires key == "tool",
            ensures m.identity == source, m.path == Some("out"), m.destination == "out",
            { RestoredMember { identity:source, path:Some("out"),destination:"out" } },
        |id:&u8| -> (r:Result<u8,String>)
            requires id == source,
            ensures if invalid { r matches Err(e) && e@ == "identity"@ } else { r == Ok(7u8) }
            { if invalid { Err("identity".to_string()) } else { Ok(7u8) } },
        |file:String| -> (r:Result<u8,String>)
            requires !invalid, file@ == "tool-linux"@,
            ensures if missing { r matches Err(e) && e@ == "lookup"@ } else { r == Ok(8u8) }
            { if missing { Err("lookup".to_string()) } else { Ok(8u8) } },
        |path:u8,destination:&str,expected:u8| -> (r:Result<(),String>)
            requires !invalid, !missing, path == 8, destination == "out", expected == 7,
            ensures if changed { r matches Err(e) && e@ == "copy"@ } else { r == Ok(()) }
            { if changed { Err("copy".to_string()) } else { Ok(()) } });
    assert(invalid ==> (result matches Err(e) && e@ == "identity"@));
    assert(!invalid && missing ==> (result matches Err(e) && e@ == "lookup"@));
    assert(!invalid && !missing && changed ==> (result matches Err(e) && e@ == "copy"@));
    assert(!invalid && !missing && !changed ==> result == Ok(("tool",source)));
}

#[cfg(verus_keep_ghost)]
fn previous_frontend_binds_revision_before_metadata(failed:bool) {
    use policy::recipe::preview::original_frontend;
    proof { reveal_strlit("other"); reveal_strlit("producer"); }
    let wrong = original_frontend("other","producer","commit","tree",60,
        |_:Option<(&str,&str)>,_:u64| -> (r:Result<u8,String>) requires false { Ok(0u8) });
    assert(wrong matches Err(e) && e@ == "previous unit consumed another platform frontend"@);
    let result = original_frontend("producer","producer","commit","tree",60,
        |rev:Option<(&str,&str)>,seconds:u64| -> (r:Result<u8,String>)
            requires rev == Some(("commit","tree")), seconds == 60,
            ensures if failed { r matches Err(e) && e@ == "query"@ } else { r == Ok(7u8) }
            { if failed { Err("query".to_string()) } else { Ok(7u8) } });
    assert(failed ==> (result matches Err(e) && e@ == "query"@));
    assert(!failed ==> result == Ok(7u8));
}

#[cfg(verus_keep_ghost)]
fn previous_pin_precedes_declaration_and_both_precede_member(stale:bool,
    unused:policy::recipe::preview::OriginalMember<ToolField>) {
    use policy::recipe::preview::{accept_original,OriginalMember};
    proof { reveal_strlit("a"); reveal_strlit("b"); }
    let result = accept_original("compile",if stale { Some("b") } else { None },
        None,None,"a",&1u8,Some("tool"),
        |_:&u8,_:&str| -> (m:OriginalMember<ToolField>) requires false { unused },
        |_:&u8| -> (r:Result<(),String>) requires false { Ok(()) });
    assert(stale ==> (result matches Err(e) && e@ == "retained receipt differs from its original collector"@));
    assert(!stale ==> (result matches Err(e) && e@ == "original receipt disagrees with previous collector: "@ + "compile"@));
}

#[cfg(verus_keep_ghost)]
fn previous_member_checks_packaged_mode_and_delivers_digest(mode:u8) {
    use policy::recipe::preview::{accept_original,OriginalMember};
    let member = OriginalMember {
        receipt:Some("digest"), selection:&ToolField(1), selected:ToolField(1),
        identity:&ToolField(2), expected:&ToolField(2),
        original:(&ToolField(3),&ToolField(4),&ToolField(5)),
        packaged:(&ToolField(3),&ToolField(4),&ToolField(mode)),
    };
    let ghost expected = member;
    let result = accept_original("compile",Some("digest"),Some("receipt.json"),Some("digest"),
        "digest",&7u8,Some("tool"),
        |original:&u8,name:&str| -> (m:OriginalMember<ToolField>)
            requires *original == 7, name == "tool",
            ensures m == expected,
            { member },
        |_:&u8| -> (r:Result<(),String>) requires false { Ok(()) });
    assert(mode == 5 ==> result == Ok("digest"));
    assert(mode != 5 ==> (result matches Err(e) && e@ == "previous platform member differs from its producer: "@ + "tool"@));
}

#[cfg(verus_keep_ghost)]
fn previous_verifier_delivers_consumption_error_or_digest(failed:bool,
    unused:policy::recipe::preview::OriginalMember<ToolField>) {
    use policy::recipe::preview::{accept_original,OriginalMember};
    let result = accept_original("verify",None,Some("receipt.json"),Some("digest"),
        "digest",&9u8,None,
        |_:&u8,_:&str| -> (m:OriginalMember<ToolField>) requires false { unused },
        |original:&u8| -> (r:Result<(),String>)
            requires *original == 9,
            ensures if failed { r matches Err(e) && e@ == "staging"@ } else { r == Ok(()) }
            { if failed { Err("staging".to_string()) } else { Ok(()) } });
    assert(failed ==> (result matches Err(e) && e@ == "staging"@));
    assert(!failed ==> result == Ok("digest"));
}

#[cfg(verus_keep_ghost)]
fn unit_job_precedes_the_directory_and_direct_uses_the_package() {
    use policy::recipe::preview::{OriginalContext,unit_source};
    proof { reveal_strlit("compile"); reveal_strlit("verify"); }
    let wrong = unit_source("compile","verify","29","aggregate",(1u8,2u8,3u8),None,
        || -> (r:Result<u8,String>) requires false { Ok(0u8) },
        |_:&u8,_:&u8| -> (r:Result<OriginalContext<u8>,String>) requires false { Err(String::new()) },
        |_:&str,_:&str| -> (r:Result<u8,String>) requires false { Ok(0u8) });
    assert(wrong matches Err(e) && e@ == "previous unit selected another job: "@ + "compile"@);
    let direct = unit_source("compile","compile","29","aggregate",(1u8,2u8,3u8),None,
        || -> (r:Result<u8,String>) ensures r == Ok(4u8) { Ok(4u8) },
        |_:&u8,_:&u8| -> (r:Result<OriginalContext<u8>,String>) requires false { Err(String::new()) },
        |_:&str,_:&str| -> (r:Result<u8,String>) requires false { Ok(0u8) });
    assert(direct == Ok((4u8,1u8,2u8,3u8)));
}

#[cfg(verus_keep_ghost)]
fn unit_collector_follows_the_path_and_precedes_context(blocked:bool) {
    use policy::recipe::preview::{OriginalContext,OriginPin,unit_source};
    use policy::workflow_identity::Channel;
    proof { reveal_strlit("aggregate"); reveal_strlit("compile"); }
    let pin = OriginPin { source:5u8, selected:true, channel:&Channel::Preview,
        job:"compile", run:"18", commit:"old", tree:"tree" };
    let result = unit_source("compile","compile","18","aggregate",(1u8,2u8,3u8),Some(pin),
        || -> (r:Result<u8,String>)
            ensures if blocked { r matches Err(e) && e@ == "path"@ } else { r == Ok(4u8) }
            { if blocked { Err("path".to_string()) } else { Ok(4u8) } },
        |_:&u8,_:&u8| -> (r:Result<OriginalContext<u8>,String>) requires false { Err(String::new()) },
        |_:&str,_:&str| -> (r:Result<u8,String>) requires false { Ok(0u8) });
    assert(blocked ==> (result matches Err(e) && e@ == "path"@));
    assert(!blocked ==> (result matches Err(e) && e@ == "previous collector retained a different original"@));
}

#[cfg(verus_keep_ghost)]
fn unit_context_must_match_before_loading_the_recipe(unreadable:bool) {
    use policy::recipe::preview::{OriginalContext,OriginPin,unit_source};
    use policy::workflow_identity::Channel;
    let pin = OriginPin { source:5u8, selected:true, channel:&Channel::Preview,
        job:"aggregate", run:"18", commit:"old", tree:"tree" };
    let result = unit_source("compile","compile","18","aggregate",(1u8,2u8,3u8),Some(pin),
        || -> (r:Result<u8,String>) ensures r == Ok(4u8) { Ok(4u8) },
        |d:&u8,s:&u8| -> (r:Result<OriginalContext<u8>,String>)
            requires *d == 4, *s == 5,
            ensures if unreadable { r matches Err(e) && e@ == "read"@ } else { r matches Ok(x) && !x.tree }
            { if unreadable { Err("read".to_string()) } else {
                Ok(OriginalContext {value:6u8,identity:true,commit:true,tree:false,system:true,machine:true})
            } },
        |_:&str,_:&str| -> (r:Result<u8,String>) requires false { Ok(0u8) });
    assert(unreadable ==> (result matches Err(e) && e@ == "read"@));
    assert(!unreadable ==> (result matches Err(e) && e@ == "retained producer source or platform differs"@));
}

#[cfg(verus_keep_ghost)]
fn unit_source_returns_the_original_context_and_exact_recipe(failed:bool) {
    use policy::recipe::preview::{OriginalContext,OriginPin,unit_source};
    use policy::workflow_identity::Channel;
    let pin = OriginPin { source:5u8, selected:true, channel:&Channel::Preview,
        job:"aggregate", run:"18", commit:"old", tree:"tree" };
    let result = unit_source("compile","compile","18","aggregate",(1u8,2u8,3u8),Some(pin),
        || -> (r:Result<u8,String>) ensures r == Ok(4u8) { Ok(4u8) },
        |d:&u8,s:&u8| -> (r:Result<OriginalContext<u8>,String>)
            requires *d == 4, *s == 5,
            ensures r matches Ok(x) && x.value == 6 && x.identity && x.commit && x.tree && x.system && x.machine
            { Ok(OriginalContext {value:6u8,identity:true,commit:true,tree:true,system:true,machine:true}) },
        |commit:&str,tree:&str| -> (r:Result<u8,String>)
            requires commit == "old", tree == "tree",
            ensures if failed { r matches Err(e) && e@ == "recipe"@ } else { r == Ok(7u8) }
            { if failed { Err("recipe".to_string()) } else { Ok(7u8) } });
    assert(failed ==> (result matches Err(e) && e@ == "recipe"@));
    assert(!failed ==> result == Ok((4u8,5u8,6u8,7u8)));
}

#[cfg(verus_keep_ghost)]
proof fn retained_job_order<'a,F>(rows:Seq<(&'a str,&'a u8)>,required:Set<Seq<char>>,
    read:F, path:Seq<u8>, values:Seq<(&'a str,u8)>)
    where F: Fn(u8,&'a str,&'a u8) -> Result<(u8,u8),String>,
    requires rows.len() == 2, path.len() == 3,
        !required.contains(rows[0].0@), required.contains(rows[1].0@),
        policy::recipe::preview::origin_prefix(rows,required,read,path,2,values),
    ensures values.len() == 1, values[0].0 == rows[1].0,
        path[1] == path[0],
        read.ensures((path[0],rows[1].0,rows[1].1),Ok((path[2],values[0].1))),
{
    use policy::recipe::preview::origin_prefix;
    reveal_with_fuel(origin_prefix,3);
    assert(values.len() > 0);
    assert(origin_prefix(rows,required,read,path.drop_last(),1,values.drop_last()));
    assert(origin_prefix(rows,required,read,path.drop_last().drop_last(),0,values.drop_last()));
}

#[cfg(verus_keep_ghost)]
fn artifact_uses_the_unique_job_and_the_selected_attempt() {
    use policy::native_delivery::{artifact_literal,registered_artifact};
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof {
        reveal_strlit("Pkg"); reveal_strlit("pkg"); reveal_strlit("A_0-x");
        reveal_strlit("-"); reveal_strlit("29"); reveal_strlit("1"); reveal_strlit("A_0-x-29-1");
        reveal_strlit("a.");
        assert(vstd::string::is_ascii("A_0-x") && vstd::string::is_ascii("a."));
    }
    let ids = [None, Some("Pkg"), Some("pkg")];
    let got = registered_artifact(Some(&ids),"pkg","29","1",
        |i:usize| -> (p:Option<&'static str>)
            requires i==2, ensures p==Some("A_0-x") { Some("A_0-x") });
    assert(artifact_literal("A_0-x".spec_bytes())) by {
        assert forall|i:int| 0 <= i < 5 implies
            policy::template_build::asset_byte(#[trigger] "A_0-x".spec_bytes()[i]) by {
            assert(i==0 || i==1 || i==2 || i==3 || i==4);
        }
    }
    assert("A_0-x-29-1"@ =~= "A_0-x"@ + "-"@ + "29"@ + "-"@ + "1"@);
    assert(got is Ok && (got->Ok_0)@ == "A_0-x-29-1"@);
    let dotted = registered_artifact(Some(&ids),"pkg","29","1",
        |i:usize| -> (p:Option<&'static str>)
            requires i==2, ensures p==Some("a.") { Some("a.") });
    assert("a.".spec_bytes()[1] == 46);
    assert(dotted is Err && (dotted->Err_0)@ ==
        "E_RELEASE_PROMOTION: artifact prefix must be an explicit literal name"@);
}

#[cfg(verus_keep_ghost)]
fn duplicate_jobs_reject_before_reading_either_prefix() {
    use policy::native_delivery::registered_artifact;
    let ids = [Some("pkg"), None, Some("pkg")];
    let got = registered_artifact(Some(&ids),"pkg","29","1",
        |_:usize| -> (p:Option<&'static str>) requires false, { None });
    assert(got is Err && (got->Err_0)@ == "E_RELEASE_PROMOTION: missing or ambiguous registered job "@ + "pkg"@);
}

#[cfg(verus_keep_ghost)]
fn missing_and_expired_are_only_optional_on_the_first_read() {
    use policy::native_delivery::{ArtifactList,ArtifactPin,select_artifact,confirm_artifact};
    proof { reveal_strlit("pkg"); reveal_strlit("src"); reveal_strlit("alt"); }
    let mut a = ArtifactList {
        total:Some(0),rows:Some(0),id:None,size:None,expired:None,
        name:None,run:None,head:None,
    };
    let first = select_artifact(&a,"pkg",29,Some("src"),false,None);
    assert(first == Ok(None));
    let gone = confirm_artifact(ArtifactPin {name:"pkg",run:29,head:"src",id:52},
        &a,false,7u8);
    assert(gone == Err("E_RELEASE_PROMOTION: original artifact is missing or ambiguous"));
    a.total = Some(1);
    a.rows = Some(1);
    a.expired = Some(true);
    a.run = Some(29);
    a.name = Some("pkg");
    a.head = Some("src");
    let expired = select_artifact(&a,"pkg",29,Some("src"),false,None);
    let other = select_artifact(&a,"pkg",29,Some("alt"),true,None);
    let again = confirm_artifact(ArtifactPin {name:"pkg",run:29,head:"src",id:52},
        &a,false,7u8);
    let wrong = "E_RELEASE_PROMOTION: original artifact identity, expiry or selected producer differs";
    assert(expired == Ok(None) && other == Err(wrong) && again == Err(wrong));
}

#[cfg(verus_keep_ghost)]
fn reread_requires_the_initial_id_and_the_entire_record() {
    use policy::native_delivery::{ArtifactList,ArtifactPin,select_artifact,confirm_artifact};
    let mut a = ArtifactList {
        total:Some(1),rows:Some(1),id:Some(52),size:Some(255),expired:Some(false),
        name:Some("pkg"),run:Some(29),head:Some("src"),
    };
    let first = select_artifact(&a,"pkg",29,Some("src"),true,None);
    assert(first == Ok(Some(ArtifactPin {name:"pkg",run:29,head:"src",id:52})));
    let same = confirm_artifact(first.unwrap().unwrap(),&a,true,7u8);
    assert(same == Ok(7u8));
    let changed = confirm_artifact(ArtifactPin {name:"pkg",run:29,head:"src",id:52},
        &a,false,7u8);
    assert(changed == Err("E_RELEASE_PROMOTION: original artifact metadata changed during download"));
    a.id = Some(53);
    let replaced = confirm_artifact(ArtifactPin {name:"pkg",run:29,head:"src",id:52},
        &a,false,7u8);
    assert(replaced == Err("E_RELEASE_PROMOTION: original artifact identity, expiry or selected producer differs"));
}

#[cfg(verus_keep_ghost)]
fn promotion_ids_reject_noncanonical_and_out_of_range_values() {
    use policy::native_delivery::{parse_promotion_number,decimal_value};
    let max = [49u8,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,53];
    let over = [49u8,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,54];
    proof {
        reveal_with_fuel(decimal_value,21);
        assert(decimal_value(max@,20) == 18446744073709551615);
        assert(decimal_value(over@,20) == 18446744073709551616);
        assert forall|i:int| 0 <= i < 20 implies 48 <= #[trigger] max@[i] <= 57 by {};
    }
    let maximum = parse_promotion_number(&max);
    let overflow = parse_promotion_number(&over);
    let zero = parse_promotion_number(&[48u8]);
    let padded = parse_promotion_number(&[48u8,49]);
    let signed = parse_promotion_number(&[43u8,49]);
    assert(maximum == Some(u64::MAX) && overflow == None);
    assert(zero == None && padded == None && signed == None);
}

#[cfg(verus_keep_ghost)]
fn preview_request_preserves_error_order_and_original_fields() {
    use policy::native_delivery::{origin_request,decimal_value};
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof {
        reveal_strlit("0"); reveal_strlit("3"); reveal_strlit("91");
        assert(vstd::string::is_ascii("0") && vstd::string::is_ascii("3") && vstd::string::is_ascii("91"));
        assert("91".spec_bytes() =~= seq![57u8,49u8]);
        assert(delivery::decimal("91".spec_bytes(),false));
        assert(delivery::decimal("3".spec_bytes(),false));
        assert(!delivery::decimal("0".spec_bytes(),false));
        reveal_with_fuel(decimal_value,3);
    }
    let missing = origin_request(None,"0","0",None,None);
    assert(missing == Err("missing original workflow registration"));
    let bad = origin_request(Some(2),"91","0",None,None);
    assert(bad == Err("E_RELEASE_PROMOTION: explicit positive preview run and attempt required"));
    let path = origin_request(Some(2),"91","3",None,None);
    assert(path == Err("E_RELEASE_PROMOTION: missing workflow path"));
    let publisher = origin_request(Some(2),"91","3",Some("flow"),None);
    assert(publisher == Err("E_RELEASE_PROMOTION: missing publisher"));
    let good = origin_request(Some(2),"91","3",Some("flow"),Some("publish"));
    assert(good matches Ok(r) && r.run_id == "91" && r.attempt == "3"
        && r.run_number == 91 && r.attempt_number == 3 && r.workflow_id == 2
        && r.path == "flow" && r.publisher == "publish");
}

#[cfg(verus_keep_ghost)]
fn origin_requires_the_same_attempt_and_publication() {
    use policy::native_delivery::{unavailable,preview_receipt,published_id};
    let request = policy::native_delivery::attempt_endpoint("x/y","29","2");
    proof {
        reveal_strlit("repos/"); reveal_strlit("x/y"); reveal_strlit("/actions/runs/");
        reveal_strlit("29"); reveal_strlit("/attempts/"); reveal_strlit("2");
        reveal_strlit("repos/x/y/actions/runs/29/attempts/2");
        assert(request@ =~= "repos/x/y/actions/runs/29/attempts/2"@);
    }
    let correct = [(Some(29u64),29u64), (Some(2u64),2u64), (Some(8u64),8u64)];
    let other = [(Some(29u64),29u64), (Some(1u64),2u64), (Some(8u64),8u64)];
    let unavailable_run = unavailable(&correct,Some("x/y"),"x/y",Some("completed"),None);
    let foreign = unavailable(&other,Some("x/y"),"x/y",Some("completed"),None);
    let ready = unavailable(&correct,Some("x/y"),"x/y",Some("completed"),Some("success"));
    assert(unavailable_run && !foreign && !ready);
    let pass = preview_receipt(true,true,true,Some(false),true,true,Some(true));
    let stale = preview_receipt(true,true,true,Some(false),true,false,Some(true));
    let no_flag = preview_receipt(true,true,true,Some(false),true,true,None);
    assert(pass && !stale && !no_flag);
    let same = published_id(Some(41),Some(41));
    let different = published_id(Some(41),Some(42));
    let absent = published_id(None,None);
    assert(same && !different && !absent);
}

#[cfg(verus_keep_ghost)]
fn origin_propagates_missing_input_and_the_original_error() {
    use policy::native_delivery::load_origin;
    let read = |_:u8,r:&str,a:&str| -> (o:Result<Option<u8>,u8>)
        requires r@ == "29"@ && a@ == "2"@
        ensures o == Ok(Some(5u8)) { Ok(Some(5u8)) };
    let receipt = |n:u8,r:&str,a:&str| -> (o:Result<Option<u8>,u8>)
        requires n == 5 && r@ == "29"@ && a@ == "2"@
        ensures o == Ok(Some(8u8)) { Ok(Some(8u8)) };
    let ok = load_origin(1u8,"29","2",read,receipt,
        |n:u8,r:&str,a:&str| -> (o:Result<Option<u8>,u8>)
            requires n == 8 && r@ == "29"@ && a@ == "2"@
            ensures o == Ok(Some(52u8)) { Ok(Some(52u8)) });
    assert(ok == Ok(Some(52u8)));
    let missing = load_origin(1u8,"29","2",read,
        |_:u8,_:&str,_:&str| -> (o:Result<Option<u8>,u8>) ensures o == Ok(None) { Ok(None) },
        |_:u8,_:&str,_:&str| -> (o:Result<Option<u8>,u8>) requires false { Err(1u8) });
    assert(missing == Ok(None));
    let error = load_origin(1u8,"29","2",
        |_:u8,_:&str,_:&str| -> (o:Result<Option<u8>,u8>) ensures o == Err(7u8) { Err(7u8) },
        receipt, |_:u8,_:&str,_:&str| -> (o:Result<Option<u8>,u8>) requires false { Ok(None) });
    assert(error == Err(7u8));
}

#[cfg(verus_keep_ghost)]
fn original_inventory_is_exact_and_ordered() {
    use policy::native_delivery::origin_assets;
    let names: &[&str] = &["a", "b"];
    proof { reveal_strlit("a"); reveal_strlit("b"); }
    let read = |_:&str| -> (v:Result<u8,u8>) ensures v == Ok(9u8) { Ok(9u8) };
    let exact = origin_assets(names,names,1u8,read);
    assert(exact is Ok);
    let rows = exact.unwrap();
    assert(rows.len() == 2 && rows@[0].0@ == "a"@ && rows@[1].0@ == "b"@ && rows@[1].1 == 9);
    let missing = origin_assets(names,&["a"],1u8,read);
    let other = origin_assets(names,&["a","a"],1u8,
        |_:&str| -> (v:Result<u8,u8>) ensures v == Err(3u8) { Err(3u8) });
    assert(missing == Err(1u8) && other == Err(1u8));
    let reject = |s:&str| -> (v:Result<u8,u8>)
        ensures v == if s@ == "a"@ { Err(4u8) } else { Err(5u8) }
        { if str::eq(s,"a") { Err(4u8) } else { Err(5u8) } };
    let failed = origin_assets(names,names,1u8,reject);
    assert(failed == Err(4u8)) by {
        match failed {
            Ok(rows) => { assert(reject.ensures((names[0],),Ok(rows@[0].1))); }
            Err(e) => {
                let i = choose|i:int| 0 <= i < names.len() && #[trigger] reject.ensures((names[i],),Err(e))
                    && forall|j:int| 0 <= j < i ==> #[trigger] policy::native_delivery::asset_read(reject,names[j]);
                if i > 0 {
                    assert(policy::native_delivery::asset_read(reject,names[0]));
                }
                assert(i == 0);
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
fn recipe_asset_lookup_precedes_admission() {
    use policy::recipe::{AssetError,bind_asset};
    let unknown = bind_asset(None::<u8>, || -> (b:bool) requires false { false },
        || -> (b:bool) requires false { false });
    assert(unknown == Err(AssetError::Unknown));
    let duplicate = bind_asset(Some(2u8), || -> (b:bool) ensures !b { false },
        || -> (b:bool) requires false { true });
    assert(duplicate == Err(AssetError::DuplicateOrInvalid));
    let invalid = bind_asset(Some(2u8), || -> (b:bool) ensures b { true },
        || -> (b:bool) ensures !b { false });
    assert(invalid == Err(AssetError::DuplicateOrInvalid));
    let valid = bind_asset(Some(2u8), || -> (b:bool) ensures b { true },
        || -> (b:bool) ensures b { true });
    assert(valid == Ok(2u8));
}

#[cfg(verus_keep_ghost)]
fn recipe_group_checks_reach_later_members() {
    use policy::recipe::path_conflict;
    let first: &[&str] = &[""];
    let second: &[&str] = &["", "x"];
    let groups: &[&[&str]] = &[first,second];
    proof { reveal_strlit("x"); reveal_strlit(""); }
    let same = |a:&str,b:&str| -> (hit:bool) ensures hit == (a@ == b@) { str::eq(a,b) };
    let conflict = path_conflict("x",groups,same);
    assert(conflict) by {
        if !conflict {
            assert(policy::recipe::clear_prefix("x",groups[1],same,groups[1].len() as int));
            assert(same.ensures(("x",groups[1][1]),false));
        }
    }
    let clear = path_conflict("x",groups,
        |_:&str,_:&str| -> (hit:bool) ensures !hit { false });
    assert(!clear);
}

#[cfg(verus_keep_ghost)]
fn recipe_json_preserves_the_checked_path_bytes_and_first_error() {
    use policy::recipe::read_recipe_json;
    let blocked = read_recipe_json(Err("path".to_string()),
        |_:u8| -> (r:Result<Vec<u8>,String>) requires false { Ok(Vec::new()) },
        |_:Vec<u8>| -> (r:Result<u8,String>) requires false { Ok(0) });
    assert(blocked matches Err(e) && e@ == "path"@);

    let missing = read_recipe_json(Ok(19u8),
        |path:u8| -> (r:Result<Vec<u8>,String>)
            requires path == 19, ensures r matches Err(e) && e@ == "read"@
            { Err("read".to_string()) },
        |_:Vec<u8>| -> (r:Result<u8,String>) requires false { Ok(0) });
    assert(missing matches Err(e) && e@ == "read"@);

    let invalid = read_recipe_json(Ok(19u8),
        |path:u8| -> (r:Result<Vec<u8>,String>)
            requires path == 19, ensures r matches Ok(bytes) && bytes@ == seq![123u8]
            { let mut bytes = Vec::new(); bytes.push(123u8); Ok(bytes) },
        |bytes:Vec<u8>| -> (r:Result<u8,String>)
            requires bytes@ == seq![123u8], ensures r matches Err(e) && e@ == "decode"@
            { Err("decode".to_string()) });
    assert(invalid matches Err(e) && e@ == "decode"@);

    let value = read_recipe_json(Ok(19u8),
        |path:u8| -> (r:Result<Vec<u8>,String>)
            requires path == 19, ensures r matches Ok(bytes) && bytes@ == seq![123u8,125u8]
            {
                let mut bytes = Vec::new();
                bytes.push(123u8);
                bytes.push(125u8);
                assert(bytes@ =~= seq![123u8,125u8]);
                Ok(bytes)
            },
        |bytes:Vec<u8>| -> (r:Result<u8,String>)
            requires bytes@ == seq![123u8,125u8], ensures r == Ok(23u8)
            { Ok(23) });
    assert(value == Ok(23u8));
}

#[cfg(verus_keep_ghost)]
fn recipe_registration_uses_the_runner_for_the_query_and_preserves_its_result() {
    use policy::recipe::registration_query;
    let missing = registration_query(17,
        |name:&str| -> (r:Result<u8,String>)
            requires name@ == "chrono-harness"@, ensures r matches Err(e) && e@ == "runner"@
            { Err("runner".to_string()) },
        |_:&u8,_:u64| -> (r:Result<u8,String>) requires false { Ok(0) });
    assert(missing matches Err(e) && e@ == "runner"@);

    let response = registration_query(17,
        |name:&str| -> (r:Result<u8,String>)
            requires name@ == "chrono-harness"@, ensures r == Ok(11u8)
            { Ok(11) },
        |runner:&u8,seconds:u64| -> (r:Result<u8,String>)
            requires *runner == 11, seconds == 17, ensures r == Ok(29u8)
            { Ok(29) });
    assert(response == Ok(29u8));
}

#[cfg(verus_keep_ghost)]
fn recipe_registration_keeps_the_bound_child_and_observation_first(fault:u8) {
    use policy::recipe::registration_command;
    let reply = registration_command("chrono-judge-registration", 17,
        |name:&str| -> (r:Result<u8,String>)
            requires name@ == "chrono-judge-registration"@,
            ensures if fault == 0 { r matches Err(e) && e@ == "child path"@ }
                else { r == Ok(19u8) }
        { if fault == 0 { Err("child path".to_string()) } else { Ok(19) } },
        |path:&u8| -> (r:Result<String,String>)
            requires fault != 0, *path == 19,
            ensures if fault == 1 { r matches Err(e) && e@ == "digest read"@ }
                else { r matches Ok(digest) && digest@ == "child digest"@ }
        { if fault == 1 { Err("digest read".to_string()) } else { Ok("child digest".to_string()) } },
        |path:u8,digest:String,seconds:u64| -> (r:Result<(Option<String>,(i32,Vec<u8>,Vec<u8>)),String>)
            requires fault > 1, path == 19, digest@ == "child digest"@, seconds == 17,
            ensures if fault == 2 { r matches Err(e) && e@ == "observer transport"@ }
                else { r matches Ok((failure,(code,stdout,stderr))) && code == 7
                    && stdout@ == seq![123u8] && stderr@ == seq![33u8]
                    && if fault == 3 { failure matches Some(e) && e@ == "observation"@ }
                        else { failure is None } }
        {
            if fault == 2 { return Err("observer transport".to_string()); }
            let mut stdout = Vec::new();
            stdout.push(123u8);
            let mut stderr = Vec::new();
            stderr.push(33u8);
            let failure = if fault == 3 { Some("observation".to_string()) } else { None };
            Ok((failure,(7,stdout,stderr)))
        });
    if fault == 0 { assert(reply matches Err(e) && e@ == "child path"@); }
    else if fault == 1 { assert(reply matches Err(e) && e@ == "digest read"@); }
    else if fault == 2 { assert(reply matches Err(e) && e@ == "observer transport"@); }
    else if fault == 3 { assert(reply matches Err(e) && e@ == "observation"@); }
    else {
        assert(reply matches Ok((code,stdout,stderr)) && code == 7
            && stdout@ == seq![123u8] && stderr@ == seq![33u8]);
    }
}

#[cfg(verus_keep_ghost)]
fn recipe_overlap_short_circuits_and_checks_the_reverse_direction() {
    use policy::recipe::component_overlap;
    let forward = component_overlap("bin/tool","bin",
        |path:&str,prefix:&str| -> (hit:bool)
            requires path@ == "bin/tool"@, prefix@ == "bin"@, ensures hit
            { true });
    assert(forward);

    let reverse = component_overlap("bin","bin/tool",
        |path:&str,prefix:&str| -> (hit:bool)
            requires (path@ == "bin"@ && prefix@ == "bin/tool"@)
                || (path@ == "bin/tool"@ && prefix@ == "bin"@),
            ensures hit == (path@ == "bin/tool"@ && prefix@ == "bin"@)
            { str::eq(path,"bin/tool") && str::eq(prefix,"bin") });
    assert(reverse);

    let clear = component_overlap("bin","binary",
        |_:&str,_:&str| -> (hit:bool) ensures !hit { false });
    assert(!clear);
}

#[cfg(verus_keep_ghost)]
fn recipe_row_order_preserves_the_first_error() {
    use policy::recipe::check_rows;
    let rows: &[u8] = &[0u8,2u8,3u8];
    let check = |i:usize,v:&u8| -> (out:Result<(),u8>)
        ensures out == if i == 0 { Ok(()) } else { Err(*v) }
        { if i == 0 { Ok(()) } else { Err(*v) } };
    let failure = check_rows(rows, check);
    assert(failure == Err(2u8)) by {
        if let Err(e) = failure {
            let i = choose|i:usize| i < rows.len()
                && #[trigger] check.ensures((i,&rows[i as int]),Err(e))
                && forall|j:usize| j < i ==> #[trigger] check.ensures((j,&rows[j as int]),Ok(()));
            if i > 1 { assert(check.ensures((1usize,&rows[1]),Ok(()))); }
            assert(i == 1);
        } else {
            assert(check.ensures((1usize,&rows[1]),Ok(())));
        }
    }
    let valid = check_rows(rows, |_:usize,_:&u8| -> (out:Result<(),u8>)
        ensures out == Ok(()) { Ok(()) });
    assert(valid is Ok);
}

#[cfg(verus_keep_ghost)]
fn component_tag_mismatch_stops_before_plan_access() {
    use policy::component_pin::component_name;
    proof {
        reveal_strlit("a"); reveal_strlit("b");
        assert("a"@[0] != "b"@[0]);
    }
    let wrong = component_name("a","b",Some(2u8),9u8,
        |_:&str| -> (r: Result<u8,u8>) requires false { Ok(0) });
    assert(wrong==Err(9u8));
    let explicit = component_name("a","a",Some(2u8),9u8,
        |_:&str| -> (r: Result<u8,u8>) requires false { Ok(0) });
    assert(explicit==Ok(2u8));
    let fixed = component_name("a","a",None,9u8,
        |sha:&str| -> (r: Result<u8,u8>) requires sha@=="a"@, ensures r==Ok(4u8) { Ok(4) });
    assert(fixed==Ok(4u8));
}

#[cfg(verus_keep_ghost)]
fn publication_profiles_select_timeouts_and_reap_only_unconfirmed_children() {
    use policy::publication::{CommandMode, CommandProfile, command_mode, finish_child, read_child, template_profile};
    let no_http = ["api".to_string(), "--include-other".to_string()];
    let included = ["api".to_string(), "--include".to_string()];
    proof {
        reveal_strlit("api"); reveal_strlit("--include"); reveal_strlit("--include-other");
        assert("api"@.len() != "--include"@.len());
        assert("--include-other"@.len() != "--include"@.len());
    }
    expect_recipe(command_mode(template_profile(true),&no_http) matches CommandMode::Direct);
    expect_recipe(command_mode(template_profile(false),&included)
        matches CommandMode::Timed {seconds:45,quiet:false});
    expect_recipe(command_mode(template_profile(true),&included)
        matches CommandMode::Timed {seconds:45,quiet:true});
    expect_recipe(command_mode(CommandProfile::Landing,&no_http)
        matches CommandMode::Timed {seconds:30,quiet:false});
    expect_recipe(command_mode(CommandProfile::Component,&no_http)
        matches CommandMode::Timed {seconds:60,quiet:false});

    let exited = finish_child(Ok(Some(7u8)), || -> (out:Result<(),u8>) requires false { Ok(()) });
    assert(exited == Ok(Some(7u8)));
    let expired = finish_child(Ok(None::<u8>), || -> (out:Result<(),u8>)
        ensures out == Ok(()), { Ok(()) });
    assert(expired == Ok(None));
    let broken_wait = finish_child(Err::<Option<u8>,u8>(13), || -> (out:Result<(),u8>)
        ensures out == Ok(()), { Ok(()) });
    assert(broken_wait == Err(13u8));
    let broken_join = finish_child(Ok(None::<u8>), || -> (out:Result<(),u8>)
        ensures out == Err(19u8), { Err(19) });
    assert(broken_join == Err(19u8));
    let read = read_child(None, || -> (out:Result<u8,u8>) ensures out==Ok(12u8) { Ok(12) });
    assert(read == Ok((-1i32,12u8)));
    let read = read_child(Some(17), || -> (out:Result<u8,u8>) ensures out==Err(23u8) { Err(23) });
    assert(read == Err(23u8));
}

#[cfg(verus_keep_ghost)]
fn publication_ci_preserves_config_failure_and_original_run_attempt() {
    use policy::publication::{config_scope, configured_ci};
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof {
        reveal_strlit("org"); reveal_strlit("repo"); reveal_strlit("other/project");
        reveal_strlit("dev"); reveal_strlit("main");
        assert("dev"@.len() != "main"@.len());
        assert(vstd::string::is_ascii("org") && vstd::string::is_ascii("repo")
            && vstd::string::is_ascii("main") && vstd::string::is_ascii("other/project"));
        assert("org".spec_bytes() =~= seq![111u8,114,103]);
        assert("repo".spec_bytes() =~= seq![114u8,101,112,111]);
        assert("main".spec_bytes() =~= seq![109u8,97,105,110]);
        assert forall|i:int| 0<=i<3 implies policy::delivery::name_byte("org".spec_bytes()[i]) by {}
        assert forall|i:int| 0<=i<4 implies policy::delivery::name_byte("repo".spec_bytes()[i]) by {}
        assert forall|i:int| 0<=i<4 implies policy::delivery::name_byte("main".spec_bytes()[i]) by {}
        assert(!policy::delivery::name_byte("other/project".spec_bytes()[5]));
    }
    expect_recipe(config_scope(Some(("org","repo")),52,true,"dev","main"));
    expect_recipe(!config_scope(Some(("org","other/project")),52,true,"dev","main"));
    expect_recipe(!config_scope(Some(("org","repo")),52,true,"main","main"));
    let rejected = configured_ci(Err::<u8,u8>(4),Some((17,9)),8u8,
        |_:u8,_:u64,_:u64| -> (out:Result<u8,u8>) requires false { Err(0) },
        |_:&u8,_:u64,_:u64| -> (out:Result<(),u8>) requires false { Ok(()) });
    assert(rejected==Err(4u8));
    let absent = configured_ci(Ok(6u8),None,8u8,
        |_:u8,_:u64,_:u64| -> (out:Result<u8,u8>) requires false { Err(0) },
        |_:&u8,_:u64,_:u64| -> (out:Result<(),u8>) requires false { Ok(()) });
    assert(absent==Err(8u8));
    let run = configured_ci(Ok(6u8),Some((17,9)),8u8,
        |session:u8,id:u64,attempt:u64| -> (out:Result<u8,u8>)
            requires session==6,id==17,attempt==9, ensures out==Ok(41u8) { Ok(41) },
        |data:&u8,id:u64,attempt:u64| -> (out:Result<(),u8>)
            requires *data==41,id==17,attempt==9, ensures out==Err(29u8) { Err(29) });
    assert(run==Err(29u8));
}

#[cfg(verus_keep_ghost)]
fn publication_reads_the_owned_inventory_before_the_tag() {
    use policy::publication::{inspect_public, publication_header, transfer_asset};
    proof {
        reveal_strlit("selected"); reveal_strlit("other");
        assert("selected"@.len() != "other"@.len());
    }
    expect_recipe(publication_header("selected",Some("other"),Some(0),None)==Err("different release tag"));
    expect_recipe(publication_header("selected",Some("selected"),Some(0),None)==Err("invalid release ID"));
    expect_recipe(publication_header("selected",Some("selected"),Some(71),None)==Err("invalid release visibility"));
    expect_recipe(publication_header("selected",Some("selected"),Some(71),Some(false))==Ok((71u64,false)));
    let draft = inspect_public(Ok((17u8,31u8,73u64,true)),81u8,
        |_:u8,_:u64| -> (out:Result<(u8,usize),u8>) requires false { Ok((0,0)) },
        |_:u8| -> (out:Result<(),u8>) requires false { Ok(()) });
    assert(draft==Err(81u8));
    let missing = inspect_public(Ok((17u8,31u8,73u64,false)),81u8,
        |c:u8,id:u64| -> (out:Result<(u8,usize),u8>)
            requires c==17,id==73, ensures out==Ok((22u8,1usize)), { Ok((22,1)) },
        |_:u8| -> (out:Result<(),u8>) requires false { Ok(()) });
    assert(missing==Err(81u8));
    let tag_error = inspect_public(Ok((17u8,31u8,73u64,false)),81u8,
        |c:u8,id:u64| -> (out:Result<(u8,usize),u8>)
            requires c==17,id==73, ensures out==Ok((22u8,0usize)), { Ok((22,0)) },
        |c:u8| -> (out:Result<(),u8>) requires c==22, ensures out==Err(37u8) { Err(37) });
    assert(tag_error==Err(37u8));
    let failed = transfer_asset(Err::<u8,u8>(19),
        |_:u8| -> (out:Result<(u8,bool),u8>) requires false { Ok((0,true)) },
        |_:u8| -> (out:u8) requires false { 0 });
    assert(failed==Err(19u8));
    let failed = transfer_asset(Ok(41u8),
        |file:u8| -> (out:Result<(u8,bool),u8>) requires file==41, ensures out==Ok((23u8,false)) { Ok((23,false)) },
        |code:u8| -> (out:u8) requires code==23, ensures out==code { code });
    assert(failed==Err(23u8));
}

#[cfg(verus_keep_ghost)]
fn publication_body_keeps_the_original_value_and_write_error() {
    use policy::publication::prepare_request_body;
    let absent = prepare_request_body(None::<u8>,
        |_:u8| -> (out:Result<u8,u8>) requires false { Err(99) });
    assert(absent == Ok(None));
    let saved = prepare_request_body(Some(17u8),
        |value:u8| -> (out:Result<u8,u8>) requires value == 17
            ensures out == Ok(38u8) { Ok(38) });
    assert(saved == Ok(Some(38u8)));
    let failed = prepare_request_body(Some(17u8),
        |value:u8| -> (out:Result<u8,u8>) requires value == 17
            ensures out == Err(72u8) { Err(72) });
    assert(failed == Err(72u8));
}

#[cfg(verus_keep_ghost)]
fn frontend_metadata_checks_the_named_original_before_inserting_or_copying() {
    use policy::frontend::{frontend_job, record_metadata, required_frontend_text, retain_list};
    proof {
        reveal_strlit("producer");
        reveal_strlit("other");
        reveal_strlit("unknown");
        reveal_strlit("");
        reveal_strlit("CHRONO_RELEASE_RUN");
        assert(""@.len() == 0);
    }
    let rows = [("other", &2u8), ("producer", &7u8), ("producer", &9u8)];
    assert(rows@ =~= seq![("other", &2u8), ("producer", &7u8), ("producer", &9u8)]);
    let chosen = frontend_job(&rows, "producer");
    assert(chosen == Some(&7u8));
    let missing = frontend_job(&rows, "unknown");
    assert(missing == None);
    let empty = required_frontend_text(Some(""), "path", false);
    assert(empty == Ok(""));
    let empty = required_frontend_text(Some(""), "CHRONO_RELEASE_RUN", true);
    assert(empty matches Err(e) && e@ == "E_RELEASE_FRONTEND: missing "@ + "CHRONO_RELEASE_RUN"@);
    let name = |_: &u8| -> (out:Option<String>)
        ensures out matches Some(s) && s@ == "metadata"@
        { Some("metadata".to_string()) };
    let validate = |_: &u8| -> (result: Result<(),String>)
        ensures result matches Err(e) && e@ == "failed original"@
        { Err("failed original".to_string()) };
    let insert = |_: u8, _: String, _: u8| -> (out:(u8,bool))
        ensures out == (42u8,true)
        { (42u8,true) };
    let out = record_metadata(0u8, 7u8, &name, &validate, &insert);
    assert(out matches Err(e) && e@ == "failed original"@);
    let missing_name = |_: &u8| -> (out:Option<String>) ensures out is None { None };
    let no_validate = |_: &u8| -> Result<(),String> requires false { Ok(()) };
    let no_insert = |_: u8, _: String, _: u8| -> (u8,bool) requires false { (0,false) };
    let unnamed = record_metadata(0u8, 7u8, &missing_name, &no_validate, &no_insert);
    assert(unnamed matches Err(e) && e@ == "E_RELEASE_FRONTEND: missing path"@);

    let no_create = || -> Result<(),String> requires false { Ok(()) };
    let no_copy = |_: &u8| -> Result<(),String> requires false { Ok(()) };
    let out = retain_list(Err::<u8,String>("bad listing".to_string()), no_create, no_copy);
    assert(out matches Err(e) && e@ == "bad listing"@);
    let out = retain_list(Ok(7u8),
        || -> (result:Result<(),String>)
            ensures result matches Err(e) && e@ == "occupied destination"@
            { Err("occupied destination".to_string()) },
        no_copy);
    assert(out matches Err(e) && e@ == "occupied destination"@);
}

#[cfg(verus_keep_ghost)]
fn file_publication_and_local_process_keep_the_earlier_failure() {
    use policy::execution::persist_file;
    use policy::local::{HandoffMember, ProcessResult, handoff_member, process_result};
    let out = persist_file(17u8, Some(11u8),
        |parent:u8| -> (out:Result<(),String>)
            requires parent == 11u8
            ensures out == Ok(())
            { Ok(()) },
        |path:u8| -> (out:Result<u16,String>)
            requires path == 17u8
            ensures out matches Err(e) && e@ == "already exists"@
            { Err("already exists".to_string()) },
        |_:u16| -> Result<(),String> requires false { Ok(()) });
    assert(out matches Err(e) && e@ == "already exists"@);
    let child = process_result(37, false, true);
    assert(child is ChildFailure);
    let retention = process_result(0, false, true);
    assert(retention is RetentionFailure);
    let pass = process_result(0, false, false);
    assert(pass is Passed);
    let folder = handoff_member(true, false);
    let file = handoff_member(false, true);
    let link = handoff_member(false, false);
    assert(folder is Directory && file is File && link is Unsupported);
}

#[cfg(verus_keep_ghost)]
fn unit_scope_passes_the_actual_context_or_its_error_to_completion() {
    use policy::execution::{loaded_scope, run_scope};
    let unloaded = loaded_scope(Err::<u8,String>("registry".to_string()),
        |_:u8| -> Result<i32,String> requires false { Ok(99) });
    assert(unloaded matches Err(e) && e@ == "registry"@);
    let occupied = run_scope(Err::<u8,String>("occupied".to_string()),
        |_:u8| -> (u8, Result<u8,String>) requires false { (99,Ok(99)) },
        |_:u8,_:u8| -> (u8,Result<(),String>) requires false { (99,Ok(())) },
        |_:u8,_:Result<(),String>| -> i32 requires false { 99 });
    assert(occupied matches Err(e) && e@ == "occupied"@);
    let bad_context = run_scope(Ok(1u8),
        |s:u8| -> (out:(u8,Result<u8,String>)) requires s == 1 ensures
            out.0 == 2 && (out.1 matches Err(e) && e@ == "context"@)
        { (2,Err("context".to_string())) },
        |_:u8,_:u8| -> (u8,Result<(),String>) requires false { (99,Ok(())) },
        |s:u8,result:Result<(),String>| -> (out:i32)
            requires s == 2, result matches Err(e) && e@ == "context"@
            ensures out == 2
        { 2 });
    assert(bad_context == Ok(2));
    let bad_units = run_scope(Ok(1u8),
        |s:u8| -> (out:(u8,Result<u8,String>)) requires s == 1 ensures out == (2,Ok(7)) { (2,Ok(7)) },
        |s:u8,l:u8| -> (out:(u8,Result<(),String>)) requires s == 2, l == 7
            ensures out.0 == 3 && (out.1 matches Err(e) && e@ == "unit"@)
        { (3,Err("unit".to_string())) },
        |s:u8,result:Result<(),String>| -> (out:i32)
            requires s == 3, result matches Err(e) && e@ == "unit"@
            ensures out == 37
        { 37 });
    assert(bad_units == Ok(37));
}

#[cfg(verus_keep_ghost)]
fn secondary_receipt_is_absent_until_the_first_ordered_failure() {
    use policy::execution::SecondaryFailures;
    let mut failures = SecondaryFailures::new();
    let empty = failures.take();
    assert(empty is None);
    failures.append("verify".to_string(), "capture".to_string(), "first".to_string());
    failures.append("verify".to_string(), "retain".to_string(), "second".to_string());
    let saved = failures.take();
    assert(saved matches Some(rows) && rows.len() == 2
        && rows@[0].phase@ == "verify"@ && rows@[0].component@ == "capture"@
        && rows@[0].message@ == "first"@ && rows@[1].component@ == "retain"@
        && rows@[1].message@ == "second"@);
    let remaining = failures.take();
    assert(remaining is None);
}

#[cfg(verus_keep_ghost)]
fn frontend_sources_stop_before_streams_and_use_the_actual_path_components() {
    use policy::frontend::{metadata_sources, observe_frontend};
    use std::collections::VecDeque;
    let unreadable = metadata_sources(Ok(1u8),
        || -> (out:Result<u8,String>) ensures out == Ok(2) { Ok(2) },
        |row:&u8| -> (out:Result<Vec<u8>,String>) requires *row == 2
            ensures out matches Err(e) && e@ == "bootstrap read"@
        { Err("bootstrap read".to_string()) },
        |_:Vec<u8>| -> Result<VecDeque<u8>,String> requires false { Ok(VecDeque::new()) });
    assert(unreadable matches Err(e) && e@ == "bootstrap read"@);
    let missing_parent = observe_frontend(None::<u8>,
        || -> Option<u8> requires false { None },
        |_:u8,_:u8| -> Result<u8,String> requires false { Ok(0) });
    assert(missing_parent matches Err(e) && e@ == "missing frontend parent"@);
    let observed = observe_frontend(Some(17u8),
        || -> (out:Option<u8>) ensures out == Some(23) { Some(23) },
        |parent:u8,name:u8| -> (out:Result<u8,String>) requires parent == 17, name == 23
            ensures out == Ok(37)
        { Ok(37) });
    assert(observed == Ok(37));
}

#[cfg(verus_keep_ghost)]
fn local_handoff_and_command_keep_ordered_failures_and_exact_budget() {
    use policy::local::{check_handoff, local_budget, local_environment, local_streams};
    let descriptor = local_environment(Some("CHRONO_PROCESS_FDS"), "CHRONO_PROCESS_FDS",
        || -> Option<&str> requires false { None });
    let bad_key = local_environment(None, "CHRONO_PROCESS_FDS",
        || -> Option<&str> requires false { None });
    assert(descriptor == Ok(None));
    assert(bad_key matches Err(e) && e@ == "E_RELEASE_LOCAL: non UTF-8 environment name"@);
    let expected = ("expected".to_string(), 7u64);
    let copy = ("expected".to_string(), 7u64);
    let target_failure = check_handoff(&expected,&copy,2u8,1u8,0o100755,
        |p:u8| -> (out:Result<(String,u64),String>) requires p == 2
            ensures out matches Err(e) && e@ == "target read"@
        { Err("target read".to_string()) },
        |_:u8| -> Result<(String,u64),String> requires false { Err("source read".to_string()) },
        |_:u8| -> Result<u32,String> requires false { Ok(0o100755) });
    assert(target_failure matches Err(e) && e@ == "target read"@);
    let changed_mode = check_handoff(&expected,&copy,2u8,1u8,0o100755,
        |p:u8| -> (out:Result<(String,u64),String>) requires p == 2
            ensures out matches Ok(id) && id.0@ == "expected"@ && id.1 == 7
        { Ok(("expected".to_string(),7)) },
        |p:u8| -> (out:Result<(String,u64),String>) requires p == 1
            ensures out matches Ok(id) && id.0@ == "expected"@ && id.1 == 7
        { Ok(("expected".to_string(),7)) },
        |p:u8| -> (out:Result<u32,String>) requires p == 1 ensures out == Ok(0o100644)
        { Ok(0o100644) });
    assert(changed_mode matches Err(e) && e@ == "E_RELEASE_LOCAL: local release handoff changed during transport"@);
    let edge = local_budget(4,10,10,0);
    let exceeded = local_budget(4,10,10,1);
    let fractional = local_budget(4,10,9,300000000);
    assert(edge matches Err(e) && e@ == "E_RELEASE_LOCAL: registered local release span exhausted"@);
    assert(exceeded matches Err(e) && e@ == "E_RELEASE_LOCAL: registered local release platform span exceeded"@);
    assert(fractional matches Ok(b) && b.seconds == 0 && b.nanos == 700000000 && b.ceiling == 1);

    let out = [1u8];
    let err = [2u8];
    proof {
        reveal_strlit("stdout");
        reveal_strlit("stderr");
        assert(out@ =~= seq![1u8]);
        assert(err@ =~= seq![2u8]);
    }
    let streams = local_streams(&out,&err, |stream:&'static str, bytes:&[u8]| -> (out:Result<(u8,Option<String>),String>)
        requires (stream@ == "stdout"@ && bytes@ == seq![1u8]) || (stream@ == "stderr"@ && bytes@ == seq![2u8])
        ensures if stream@ == "stdout"@ { out matches Ok((1,Some(e))) && e@ == "first write"@ }
            else { out matches Ok((2,Some(e))) && e@ == "second write"@ }
        {
            proof { reveal_strlit("stdout"); reveal_strlit("stderr"); }
            if policy::same_text(stream,"stdout") { Ok((1,Some("first write".to_string()))) }
            else { Ok((2,Some("second write".to_string()))) }
        });
    assert(streams matches Ok(((1,2),failures)) && failures.len() == 2
        && failures@[0]@ == "first write"@ && failures@[1]@ == "second write"@);
}

#[cfg(verus_keep_ghost)]
fn publication_http_keeps_the_first_crlf_and_exact_request_inputs() {
    use policy::template_publish::{http_args, http_separator, request_parts, Request};
    let mixed = [10u8, 10, 65, 13, 10, 13, 10, 13, 10];
    let lf = [65u8, 10, 10, 66, 10, 10];
    let missing = [13u8, 10, 13];
    assert(mixed@ =~= seq![10u8,10,65,13,10,13,10,13,10]);
    assert(lf@ =~= seq![65u8,10,10,66,10,10]);
    assert(missing@ =~= seq![13u8,10,13]);
    let mixed_split = http_separator(&mixed);
    let lf_split = http_separator(&lf);
    let absent = http_separator(&missing);
    assert(seq![10u8,10,65,13,10,13,10,13,10].subrange(3,7) == seq![13u8,10,13,10]) by (compute);
    assert(seq![65u8,10,10,66,10,10].subrange(1,3) == seq![10u8,10]) by (compute);
    assert(mixed@.subrange(3,7) == seq![13u8,10,13,10]);
    assert(lf@.subrange(1,3) == seq![10u8,10]);
    assert(policy::roadmap::marker_at(mixed@, seq![13u8,10,13,10], 3));
    assert(policy::roadmap::marker_at(lf@, seq![10u8,10], 1));
    assert(mixed_split == Some((3usize,4usize)));
    assert(lf_split == Some((1usize,2usize)));
    assert(absent.is_none());
    let get = request_parts(Request::<u8>::Get);
    let optional = request_parts(Request::<u8>::Optional);
    let write = request_parts(Request::Write("PATCH", 9u8));
    assert(get.0@ == "GET"@ && get.1.is_none() && !get.2);
    assert(optional.0@ == "GET"@ && optional.1.is_none() && optional.2);
    assert(write == ("PATCH", Some(9u8), false));
    let argv = http_args(write.0, "org/project", "releases/91", Some("request.json".to_string()));
    assert(argv@[2]@ == "PATCH"@ && argv@[3]@ == "repos/"@ + "org/project"@ + "/"@ + "releases/91"@);
    assert(argv@[5]@ == "--input"@ && argv@[6]@ == "request.json"@);
}

#[cfg(verus_keep_ghost)]
fn component_http_error_keeps_native_and_public_text() {
    use policy::component_cli::diagnostic::Failure;
    proof {
        reveal_strlit("HTTP Error 422: Unprocessable Entity");
        reveal_strlit(" (PATCH git/refs/heads/main): ");
        reveal_strlit("'update was rejected'");
    }
    let failure = Failure::http_error(
        "HTTP Error 422: Unprocessable Entity".to_string(),
        " (PATCH git/refs/heads/main): ",
        "'update was rejected'",
        "HTTP/2 422 original bytes".to_string(),
    );
    assert(failure.class == "urllib.error.HTTPError");
    assert(failure.reason@ == "HTTP Error 422: Unprocessable Entity"@
        + " (PATCH git/refs/heads/main): "@ + "'update was rejected'"@);
    assert(failure.http_reason matches Some(message) && message@ == "HTTP Error 422: Unprocessable Entity"@);
    let original = failure.native();
    assert(original@ == "HTTP/2 422 original bytes"@);
}

#[cfg(verus_keep_ghost)]
fn event_json_stops_at_the_first_unreadable_input(fault:u8) {
    use policy::component_cli::read_json_input;
    let read = if fault == 0 { Err(4u8) } else { Ok(7u8) };
    let result = read_json_input(read,
        |bytes:u8| -> (out:Result<String,u8>)
            requires fault != 0, bytes == 7,
            ensures if fault == 1 { out == Err(5u8) } else { out matches Ok(s) && s@ == "event"@ },
        { if fault == 1 { Err(5) } else { Ok("event".to_string()) } },
        |text:String| -> (out:Result<u8,u8>)
            requires fault > 1, text@ == "event"@,
            ensures out == if fault == 2 { Err(6u8) } else { Ok(8u8) },
        { if fault == 2 { Err(6) } else { Ok(8) } },
    );
    if fault == 0 { assert(result == Err(4u8)); }
    else if fault == 1 { assert(result == Err(5u8)); }
    else if fault == 2 { assert(result == Err(6u8)); }
    else { assert(result == Ok(8u8)); }
}

#[cfg(verus_keep_ghost)]
fn component_contents_keeps_padding_and_rejects_first_invalid_observation() {
    use policy::component_pin::{ContentsError, compact, contents_digits, public_pin, required_response, text_field, TextFieldError};
    let rejected = required_response(Err::<Option<u8>, u8>(17), || -> (error:u8) requires false { 99 });
    assert(rejected == Err(17u8));
    let missing = required_response(Ok(None::<u8>), || -> (error:u8) ensures error==19 { 19 });
    assert(missing == Err(19u8));
    let present = required_response(Ok(Some(31u8)), || -> (error:u8) requires false { 99 });
    assert(present == Ok(31u8));
    let missing_key = text_field::<u8,_>(None, |_:&u8| -> (out:Option<&str>) requires false { None });
    assert(missing_key == Err(TextFieldError::Missing));
    let wrong_type = text_field(Some(&0u8), |_:&u8| -> (out:Option<&str>) ensures out is None { None });
    assert(wrong_type == Err(TextFieldError::WrongType));
    let stable = public_pin(Ok(false), || -> (out:Result<bool,u8>) requires false { Ok(true) }, 22u8);
    assert(stable == Err(22u8));
    let wrong_url = public_pin(Ok(true), || -> (out:Result<bool,u8>) ensures out==Ok(false) { Ok(false) }, 22u8);
    assert(wrong_url == Err(22u8));
    let admitted = public_pin(Ok(true), || -> (out:Result<bool,u8>) ensures out==Ok(true) { Ok(true) }, 22u8);
    assert(admitted == Ok(()));

    let padded = [84u8, 81, 33, 61, 61, 90];
    let missing = [84u8, 81, 61];
    let extra = [84u8];
    proof {
        reveal_with_fuel(compact, 7);
        assert(compact(padded@, 6) == (seq![84u8,81u8], 2nat, true));
        assert(compact(missing@, 3) == (seq![84u8,81u8], 1nat, false));
        assert(compact(extra@, 1) == (seq![84u8], 0nat, false));
        assert forall|i:int| 0<=i<6 implies #[trigger] padded@[i]<128 by {}
        assert forall|i:int| 0<=i<3 implies #[trigger] missing@[i]<128 by {}
        assert(extra@[0]<128);
    }
    let digits = contents_digits(&padded);
    assert(digits matches Ok(bytes) && bytes@ == seq![84u8,81u8]);
    let error = contents_digits(&missing);
    assert(error == Err(ContentsError::Padding));
    let error = contents_digits(&extra);
    assert(error == Err(ContentsError::ExtraDigit(1)));
}

#[cfg(verus_keep_ghost)]
fn component_render_reads_platform_slots_in_order() {
    use policy::component_pin::{all_linux_arm, platform_rows};
    proof {
        reveal_strlit("first"); reveal_strlit("later");
        assert("first"@[0] != "later"@[0]);
    }
    let names = ["first", "later"];
    let present = |name:&str| -> (available:bool)
        ensures available == (name@ == "first"@),
    { policy::same_text(name,"first") };
    let partial = all_linux_arm(&names, present);
    assert(!partial) by {
        if partial {
            assert(present.ensures((names@[1],),true));
            assert(names@[1]@ == "later"@);
        }
    }
    let rows = platform_rows(|index:usize| -> (out:Result<Option<u8>,u8>)
        requires index < 3,
        ensures out == if index==1 { Ok(None) } else if index==0 { Ok(Some(17)) } else { Ok(Some(83)) },
    {
        if index==1 { Ok(None) } else if index==0 { Ok(Some(17)) } else { Ok(Some(83)) }
    });
    assert(rows matches Ok(values) && values[0]==Some(17u8) && values[1].is_none() && values[2]==Some(83u8));
    let bad = platform_rows(|index:usize| -> (out:Result<Option<u8>,u8>)
        requires index < 3,
        ensures out == if index==0 { Ok(Some(17)) } else if index==1 { Err(29) } else { Err(47) },
    {
        if index==0 { Ok(Some(17)) } else if index==1 { Err(29) } else { Err(47) }
    });
    assert(bad == Err(29u8));
}

#[cfg(verus_keep_ghost)]
fn component_cli_keeps_argv_termination_streams_and_boundary_layout() {
    use policy::component_cli::{ChildInput, RunResult, child_streams, json_byte_offset, quote_delimiter, quote_escape, run_command, wrap_prose, wrap_usage};
    use policy::component_pin::workflow_arguments;
    let help = run_command(Ok(None::<u8>), |_:u8| -> (out:Result<u8,u8>) requires false { Ok(0) });
    assert(help.0 is Help && help.1 == 0);
    let rejected = run_command(Ok(Some(57u8)), |req:u8| -> (out:Result<u8,u8>)
        requires req==57,
        ensures out==Err(41u8), { Err(41) });
    assert(rejected.0 matches RunResult::Rejected(e) && e==41u8 && rejected.1==1);
    let (mode, forward) = child_streams(None::<u8>,true);
    assert(mode is Inherit && forward);
    let (mode, forward) = child_streams(None::<u8>,false);
    assert(mode is Null && !forward);
    let (mode, forward) = child_streams(Some(13u8),false);
    assert(mode matches ChildInput::Json(n) && n==13u8 && !forward);
    expect_recipe(!wrap_usage(false, false, 13, 4, 18));
    expect_recipe(wrap_usage(false, false, 13, 5, 18));
    expect_recipe(wrap_usage(true, true, 1, 1, 18));
    expect_recipe(wrap_prose(13, 5, 18));
    expect_recipe(!wrap_prose(13, 19, 18));
    expect_recipe(json_byte_offset(2, 7, 10, false)==8);
    expect_recipe(json_byte_offset(2, 7, 10, true)==10);
    expect_recipe(quote_delimiter(true,false)=='"');
    expect_recipe(quote_delimiter(true,true)=='\'');
    expect_recipe(quote_escape('\n','\'')==Some("\\n"));
    let args = ["--workflow".to_string(), "setup-component.yml".to_string(), "--refresh-on-dispatch".to_string()];
    let projected = workflow_arguments(&args);
    assert(projected matches Some((path, true)) && path@=="setup-component.yml"@);
}

#[cfg(verus_keep_ghost)]
fn retained_component_recipe_does_not_move_the_branch() {
    use policy::component_pin::update_recipe;
    let first = update_recipe(1u8, None, 2u8,
        |_:u8,_:&u8,_:u8| -> (r:Result<(u8,bool,u8),u8>) requires false { Err(0) },
        |s:u8,p:Option<u8>,t:u8| -> (r:Result<u8,u8>) requires s==1,p is None,t==2, ensures r==Ok(7u8) { Ok(7) });
    assert(first==Ok(7u8));
    let keep = update_recipe(1u8, Some(3u8), 2u8,
        |s:u8,p:&u8,t:u8| -> (r:Result<(u8,bool,u8),u8>)
            requires s==1,*p==3,t==2, ensures r==Ok((4u8,true,5u8)) { Ok((4,true,5)) },
        |_:u8,_:Option<u8>,_:u8| -> (r:Result<u8,u8>) requires false { Err(0) });
    assert(keep==Ok(3u8));
    let refresh = update_recipe(1u8, Some(3u8), 2u8,
        |s:u8,p:&u8,t:u8| -> (r:Result<(u8,bool,u8),u8>)
            requires s==1,*p==3,t==2, ensures r==Ok((4u8,false,5u8)) { Ok((4,false,5)) },
        |s:u8,p:Option<u8>,t:u8| -> (r:Result<u8,u8>)
            requires s==4,p==Some(3u8),t==5, ensures r==Ok(7u8) { Ok(7) });
    assert(refresh==Ok(7u8));
}

#[cfg(verus_keep_ghost)]
fn installation_ref_receives_the_new_commit_without_force() {
    use policy::component_pin::install_commit;
    let first = install_commit(Ok((1u8,2u8)),None,
        |c:u8,t:u8,p:Option<u8>| -> (r:Result<(u8,u8),u8>)
            requires c==1,t==2,p is None, ensures r==Ok((4u8,5u8)) { Ok((4,5)) },
        |c:u8,id:&u8,update:bool,force:bool| -> (r:Result<(),u8>)
            requires c==4,*id==5,!update,!force, ensures r==Ok(()) { Ok(()) });
    assert(first==Ok(5u8));
    let conflict = install_commit(Ok((1u8,2u8)),Some(3u8),
        |c:u8,t:u8,p:Option<u8>| -> (r:Result<(u8,u8),u8>)
            requires c==1,t==2,p==Some(3u8), ensures r==Ok((4u8,5u8)) { Ok((4,5)) },
        |c:u8,id:&u8,update:bool,force:bool| -> (r:Result<(),u8>)
            requires c==4,*id==5,update,!force, ensures r==Err(8u8) { Err(8) });
    assert(conflict==Err(8u8));
    let failed = install_commit(Ok((1u8,2u8)),Some(3u8),
        |_:u8,_:u8,_:Option<u8>| -> (r:Result<(u8,u8),u8>) ensures r==Err(9u8) { Err(9) },
        |_:u8,_:&u8,_:bool,_:bool| -> (r:Result<(),u8>) requires false { Ok(()) });
    assert(failed==Err(9u8));
}

#[cfg(verus_keep_ghost)]
fn observed_asset_creation_cannot_transfer_ownership() {
    use policy::publication::asset_creation;
    let created = asset_creation(Ok(Some(7u8)), 10u8,
        || -> (r: Result<Option<u8>, u8>) requires false { Ok(None) });
    assert(created == Ok((7u8, true)));
    let found = asset_creation(Err(23u8), 10u8,
        || -> (r: Result<Option<u8>, u8>) ensures r == Ok(Some(7u8)) { Ok(Some(7)) });
    assert(found == Ok((7u8, false)));
    let missing = asset_creation(Err(23u8), 10u8,
        || -> (r: Result<Option<u8>, u8>) ensures r == Ok(None) { Ok(None) });
    assert(missing == Err(23u8));
    let unreadable = asset_creation(Ok(None), 10u8,
        || -> (r: Result<Option<u8>, u8>) ensures r == Err(24u8) { Err(24) });
    assert(unreadable == Err(24u8));
}

#[cfg(verus_keep_ghost)]
fn lost_patch_allows_reuse_only_for_the_original_public_id() {
    use policy::publication::asset_patch;
    let direct = asset_patch(7, Ok(Some((7, false))), 10u8,
        |_:u64| -> (r: Option<(u64,bool)>) requires false { None });
    assert(direct == Ok(true));
    let recovered = asset_patch(7, Err(23u8), 10u8,
        |id:u64| -> (r: Option<(u64,bool)>) requires id==7, ensures r==Some((7u64,false)) { Some((7,false)) });
    assert(recovered == Ok(false));
    let other = asset_patch(7, Err(23u8), 10u8,
        |id:u64| -> (r: Option<(u64,bool)>) requires id==7, ensures r==Some((8u64,false)) { Some((8,false)) });
    assert(other == Err(23u8));
    let draft = asset_patch(7, Ok(Some((8, false))), 10u8,
        |id:u64| -> (r: Option<(u64,bool)>) requires id==7, ensures r==Some((7u64,true)) { Some((7,true)) });
    assert(draft == Err(10u8));
}

#[cfg(verus_keep_ghost)]
fn public_assets_require_the_same_release_and_inventory() {
    use policy::publication::final_assets;
    let other = final_assets(1u8,7,(8,false),true,9u8,
        |_:u8,_:u64| -> (r:Result<(u8,bool),u8>) requires false { Err(1) },
        |_:u8,_:bool| -> (r:Result<(),u8>) requires false { Ok(()) });
    assert(other==Err(9u8));
    let changed = final_assets(1u8,7,(7,false),true,9u8,
        |c:u8,id:u64| -> (r:Result<(u8,bool),u8>) requires c==1,id==7, ensures r==Ok((2u8,false)) { Ok((2,false)) },
        |_:u8,_:bool| -> (r:Result<(),u8>) requires false { Ok(()) });
    assert(changed==Err(9u8));
    let reused = final_assets(1u8,7,(7,false),false,9u8,
        |c:u8,id:u64| -> (r:Result<(u8,bool),u8>) requires c==1,id==7, ensures r==Ok((2u8,true)) { Ok((2,true)) },
        |_:u8,_:bool| -> (r:Result<(),u8>) requires false { Ok(()) });
    assert(reused==Ok(()));
    let moved = final_assets(1u8,7,(7,false),true,9u8,
        |c:u8,id:u64| -> (r:Result<(u8,bool),u8>) requires c==1,id==7, ensures r==Ok((2u8,true)) { Ok((2,true)) },
        |c:u8,allow:bool| -> (r:Result<(),u8>) requires c==2,!allow, ensures r==Err(5u8) { Err(5) });
    assert(moved==Err(5u8));
}

#[cfg(verus_keep_ghost)]
fn event_sources_preserve_selection_and_attempt(id: u64, attempt: u64) {
    use policy::template_plan::{LandingEvent, landing_event, event_result, landing_receipt};
    proof { reveal_strlit("workflow_run"); reveal_strlit("workflow_dispatch"); reveal_strlit("push"); }
    let pr = landing_event(Some("check.yml"), "workflow_run");
    assert(pr == Ok(LandingEvent::Pull("check.yml")));
    let refused = landing_event(Some("check.yml"), "workflow_dispatch");
    assert(refused == Err("expected a workflow_run for --pr-check WORKFLOW_PATH"));
    let auto = landing_event(None, "workflow_run");
    let manual = landing_event(None, "workflow_dispatch");
    let push = landing_event(None, "push");
    assert(auto == Ok(LandingEvent::Codeql));
    assert(manual == Ok(LandingEvent::Recovery));
    assert(push == Err("unsupported landing event"));
    let skipped = event_result::<u8>(LandingEvent::Pull("check.yml"), None, None, None);
    let absent = event_result::<u8>(LandingEvent::Codeql, None, None, None);
    let missing = event_result::<u8>(LandingEvent::Recovery, None, Some(id), Some(attempt));
    assert(skipped == Ok(None) && absent == Ok(None));
    assert(missing == Err("recovery requires a landed dependency merge by GitHub Actions"));
    let no_id = event_result(LandingEvent::Codeql, Some(4u8), None, None);
    let no_attempt = event_result(LandingEvent::Pull("check.yml"), Some(5u8), Some(id), None);
    assert(no_id == Err("invalid id") && no_attempt == Err("invalid run_attempt"));
    let selected = event_result(LandingEvent::Recovery, Some(6u8), Some(id), Some(attempt));
    let checked = landing_receipt(true, id, attempt);
    let scanned = landing_receipt(false, id, attempt);
    let pulled = event_result(LandingEvent::Pull("check.yml"), Some(7u8), Some(id), Some(attempt));
    assert(selected == Ok(Some((6u8, scanned))));
    assert(pulled == Ok(Some((7u8, checked))));
    assert(checked[0] == ("pr_check_run", id) && checked[1] == ("pr_check_attempt", attempt));
    assert(scanned[0] == ("codeql_run", id) && scanned[1] == ("codeql_attempt", attempt));
}

#[cfg(verus_keep_ghost)]
fn landing_locator_uses_the_matching_source_and_preserves_the_first_failure() {
    use policy::template_plan::landing_locator;
    let disabled = landing_locator(true,false,true,false,
        |_:&'static str| -> (r:Result<(u64,u64),String>) requires false { Ok((0,0)) });
    assert(disabled matches Err(e) && e@ == "PR check landing is not enabled for this workflow"@);
    let pr = landing_locator(true,true,true,false,
        |prefix:&'static str| -> (r:Result<(u64,u64),String>)
           requires prefix=="PR check ", ensures r == Ok((771u64,2u64)) { Ok((771,2)) });
    assert(pr == Ok((771u64,2u64)));
    let code = landing_locator(false,false,false,true,
        |prefix:&'static str| -> (r:Result<(u64,u64),String>)
            requires prefix=="CodeQL ", ensures r == Ok((9u64,1u64)) { Ok((9,1)) });
    assert(code == Ok((9u64,1u64)));
    let unreadable = landing_locator(false,false,false,false,
        |_:&'static str| -> (r:Result<(u64,u64),String>)
            ensures r matches Err(e) && e@=="bad locator"@ { Err("bad locator".to_string()) });
    assert(unreadable matches Err(e) && e@=="bad locator"@);
}

#[cfg(verus_keep_ghost)]
fn wrapper_cannot_merge_and_manual_recovery_requires_a_selection(automatic:bool) {
    use policy::template_plan::landing_origin;
    let selected = landing_origin(1u8,2u8,true,true,
        |c:u8,r:&u8,merge:bool| -> (out:Result<Option<(u8,u8)>,String>)
            requires c==1, *r==2, !merge, ensures out==Ok(Some((3u8,4u8))) { Ok(Some((3,4))) },
        |_:u8,_:&u8| -> (out:Result<Option<u8>,String>) requires false { Ok(None) });
    assert(selected == Ok(Some((3u8,Some((2u8,4u8))))));
    let miss = landing_origin(1u8,2u8,false,automatic,
        |_:u8,_:&u8,_:bool| -> (out:Result<Option<(u8,u8)>,String>) requires false { Ok(None) },
        |_:u8,r:&u8| -> (out:Result<Option<u8>,String>) requires *r==2, ensures out==Ok(None) { Ok(None) });
    if automatic { assert(miss==Ok(None)); }
    else { assert(miss matches Err(e) && e@=="recovery requires an eligible dependency merge"@); }
}

#[cfg(verus_keep_ghost)]
fn wrapper_attempt_and_selected_commit_survive_the_evidence_reads() {
    use policy::template_plan::landing_records;
    let selected = 4u8;
    let pr = landing_records(1u8,(912,3),&selected,Some(7u8),
        |c:u8,id:u64,n:u64| -> (r:Result<(u8,u8),u8>)
            requires c==1, id==912, n==3, ensures r==Ok((2u8,5u8)) { Ok((2,5)) },
        |c:u8,s:&u8| -> (r:Result<u8,u8>)
            requires c==2, *s==4, ensures r==Ok(6u8) { Ok(6) });
    assert(pr==Ok((5u8,Some((7u8,6u8)))));
    let code = landing_records(1u8,(913,4),&selected,None::<u8>,
        |_:u8,id:u64,n:u64| -> (r:Result<(u8,u8),u8>)
            requires id==913, n==4, ensures r==Ok((2u8,8u8)) { Ok((2,8)) },
        |_:u8,_:&u8| -> (r:Result<u8,u8>) requires false { Ok(0) });
    assert(code==Ok((8u8,None)));
    let failed = landing_records(1u8,(912,3),&selected,Some(7u8),
        |_:u8,_:u64,_:u64| -> (r:Result<(u8,u8),u8>) ensures r==Err(9u8) { Err(9) },
        |_:u8,_:&u8| -> (r:Result<u8,u8>) requires false { Ok(0) });
    assert(failed==Err(9u8));
}

#[cfg(verus_keep_ghost)]
fn api_exit_precedes_decode_and_keeps_the_transport_error(code:i32) {
    use policy::template_plan::decode_reply;
    let failed = decode_reply(Err::<(i32,u8),u8>(1),
        |_:i32| -> (e:u8) requires false { 2 },
        |_:u8| -> (r:Result<u8,u8>) requires false { Ok(4) });
    assert(failed == Err(1u8));
    let decoded = decode_reply(Ok((code,7u8)),
        |c:i32| -> (e:u8) requires c==code, c!=0, ensures e==2 { 2 },
        |body:u8| -> (r:Result<u8,u8>) requires code==0, body==7, ensures r==Err(3u8) { Err(3) });
    if code==0 { assert(decoded==Err(3u8)); }
    else { assert(decoded==Err(2u8)); }
    let ok = decode_reply(Ok((0i32,8u8)),
        |_:i32| -> (e:u8) requires false { 2 },
        |body:u8| -> (r:Result<u8,u8>) requires body==8, ensures r==Ok(9u8) { Ok(9) });
    assert(ok==Ok(9u8));
}

#[cfg(verus_keep_ghost)]
fn missing_counts_and_envelopes_do_not_project_rows() {
    use policy::template_plan::{PageSource, workflow_rows};
    let absent = workflow_rows(None, PageSource::Recovery(None),
        |_:u8,_:&'static str| -> (r:Option<Vec<u8>>) requires false { None });
    assert(absent == Err("invalid total_count"));
    let bad = workflow_rows(None, PageSource::LandingJobs,
        |_:u8,_:&'static str| -> (r:Option<Vec<u8>>) requires false { None });
    assert(bad == Err("invalid paginated response"));
}

#[cfg(verus_keep_ghost)]
fn job_decoders_stop_at_the_first_bad_page(build:bool) {
    use policy::template_plan::{PageSource, workflow_rows, readable_pages, projected_pages};
    let pages = vec![1u8,2u8,3u8];
    let read = |i:u8,key:&'static str| -> (r:Option<Vec<u8>>)
        requires key=="jobs", i==1 || i==2,
        ensures (r is Some) == (i==1),
        { if i==1 { Some(vec![9u8]) } else { None } };
    assert forall|prefix:Seq<Vec<u8>>| #[trigger] projected_pages(pages@,"jobs",read,prefix)
        && prefix.len() < pages.len() implies read.requires((pages@[prefix.len() as int],"jobs")) by {
        if prefix.len() > 1 { assert(read.ensures((2u8,"jobs"),Some(prefix[1]))); }
    }
    assert(readable_pages(pages@,"jobs",read));
    let out = workflow_rows(Some(pages),
        if build { PageSource::BuildJobs } else { PageSource::LandingJobs }, read);
    proof {
        assert forall|g:Seq<Vec<u8>>| #[trigger] projected_pages(pages@,"jobs",read,g)
            implies g.len() <= 1 by {
            if g.len() > 1 { assert(read.ensures((2u8,"jobs"),Some(g[1]))); }
        }
        if build { assert(out == Err("missing jobs")); }
        else { assert(out == Err("invalid response page")); }
    }
}

#[cfg(verus_keep_ghost)]
fn workflow_pages_preserve_duplicates_empty_pages_and_recovery_lower_bound() {
    use policy::template_plan::{PageSource, workflow_rows};
    use policy::roadmap::client::page_rows;
    let pages = vec![1u8,0u8,2u8];
    let rows = workflow_rows(Some(pages), PageSource::PreviewRuns,
        |i:u8,key:&'static str| -> (r:Option<Vec<u8>>)
            requires key=="workflow_runs",
            ensures r matches Some(group) && group@ == (if i==0 { seq![] } else { seq![i,i] }),
            { Some(if i==0 { vec![] } else { vec![i,i] }) });
    proof {
        reveal_with_fuel(page_rows, 4);
        assert(rows matches Ok(v) && v@ =~= seq![1u8,1u8,2u8,2u8]);
    }
    let exact = workflow_rows(Some(vec![]), PageSource::Recovery(Some(0)),
        |_:u8,_:&'static str| -> (r:Option<Vec<u8>>) requires false { None });
    assert(exact matches Ok(v) && v.len()==0);
    let short = workflow_rows(Some(vec![]), PageSource::Recovery(Some(1)),
        |_:u8,_:&'static str| -> (r:Option<Vec<u8>>) requires false { None });
    assert(short == Err("GitHub returned an incomplete run list"));
    let malformed = workflow_rows(Some(vec![1u8]), PageSource::Recovery(Some(2)),
        |_:u8,key:&'static str| -> (r:Option<Vec<u8>>) requires key=="workflow_runs",
            ensures r==None { None });
    assert(malformed == Err("invalid response page"));
}

#[cfg(verus_keep_ghost)]
fn fixed_errors_keep_the_first_bad_mapping_and_the_selected_native_reason() {
    use policy::template_plan::{config_message, event_mappings};
    let top = event_mappings(Some("list"),
        || -> (r: Option<&'static str>) requires false { None });
    assert(top == Err(("list", "route.repository_get")));
    let run = event_mappings(None,
        || -> (r: Option<&'static str>) ensures r == Some("NoneType") { Some("NoneType") });
    assert(run == Err(("NoneType", "route.branch_get")));
    let absent = event_mappings(None,
        || -> (r: Option<&'static str>) ensures r is None { None });
    assert(absent == Ok(()));

    let publish = config_message(Some("cannot read release config at fixed source"),
        || -> (s: String) requires false { String::new() });
    assert(publish@ == "cannot read release config at fixed source"@);
    let plan = config_message(None,
        || -> (s: String) ensures s@ == "gh api path exited 13"@ { "gh api path exited 13".to_string() });
    assert(plan@ == "gh api path exited 13"@);
}

#[cfg(verus_keep_ghost)]
fn child_errors_bind_status_argv_native_and_outer_to_inner_frames() {
    use policy::component_cli::diagnostic::Failure;
    let args = vec!["api".to_string(), "path".to_string()];
    let error = Failure::child(args, 13, Some("native".to_string()), "description".to_string())
        .at("api.check_output").at("config.api").at("main.config").at("publish.call");
    let frames = error.outer_first();
    assert(frames@ == seq!["publish.call", "main.config", "config.api", "api.check_output"]);
    assert(error.class == "subprocess.CalledProcessError" && error.reason@ == "description"@);
    assert(error.json_source is None && error.undecodable is None && error.http_reason is None);
    assert(error.child matches Some((code, argv)) && code == 13 && argv.len() == 3
        && argv@[0]@ == "gh"@ && argv@[1]@ == "api"@ && argv@[2]@ == "path"@);
    let message = error.native();
    assert(message@ == "native"@);
}

#[cfg(verus_keep_ghost)]
fn event_input_uses_the_original_source_and_never_turns_bytes_into_text() {
    use policy::component_cli::{diagnostic::Failure, utf8_error};
    let key = Failure::key("MODE");
    assert(key.class == "KeyError" && key.reason@ == "'"@ + "MODE"@ + "'"@);
    let missing = key.native();
    assert(missing@ == "missing "@ + "MODE"@);
    let mut bytes = Failure::plain("UnicodeDecodeError", "truncated".to_string());
    bytes.undecodable = Some(vec![0xe2u8, 0x98u8]);
    let read = bytes.event_input();
    assert(read.frames@ == seq!["plan.read_event"] && read.json_source is None
        && read.child is None && (read.undecodable matches Some(v) && v@ == seq![0xe2u8, 0x98u8]));
    let native = read.native();
    assert(native@ == "truncated"@);
    let mut text = Failure::plain("json.decoder.JSONDecodeError", "malformed".to_string());
    text.json_source = Some("[".to_string());
    let decoded = text.event_input();
    assert(decoded.frames@ == seq!["plan.decode_event"] && decoded.undecodable is None
        && decoded.child is None && (decoded.json_source matches Some(s) && s@ == "["@));
    let end = utf8_error(0xe2, None, 2);
    let continuation = utf8_error(0xc2, Some(1), 2);
    let high = utf8_error(0xf4, Some(2), 4);
    let lead = utf8_error(0xf5, Some(1), 4);
    assert(end == (2usize, "unexpected end of data"));
    assert(continuation == (1usize, "invalid continuation byte"));
    assert(high == (2usize, "invalid continuation byte"));
    assert(lead == (1usize, "invalid start byte"));
}

#[cfg(verus_keep_ghost)]
fn build_config_preserves_the_read_error_before_decoding() {
    use policy::template_build::read_config;
    let failed = read_config(Err("read".to_string()),
        |_:Vec<u8>| -> (v:Result<u8,String>) requires false { Ok(0) });
    assert(failed matches Err((code,e)) && code == 2 && e@ == "read"@);
    let mut bad = Vec::new();
    bad.push(123u8);
    assert(bad@ =~= seq![123u8]);
    let invalid = read_config(Ok(bad),
        |bytes:Vec<u8>| -> (v:Result<u8,String>)
            requires bytes@ == seq![123u8],
            ensures v matches Err(e) && e@ == "decode"@
            { Err("decode".to_string()) });
    assert(invalid matches Err((code,e)) && code == 5 && e@ == "decode"@);
    let mut good = Vec::new();
    good.push(123u8);
    good.push(125u8);
    assert(good@ =~= seq![123u8,125u8]);
    let valid = read_config(Ok(good),
        |bytes:Vec<u8>| -> (v:Result<u8,String>)
            requires bytes@ == seq![123u8,125u8], ensures v == Ok(7u8)
            { Ok(7) });
    assert(valid == Ok(7u8));
}

#[cfg(verus_keep_ghost)]
fn build_config_distinguishes_absent_json_and_literal_text() {
    use policy::template_build::{ConfigField,field};
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof {
        reveal_strlit("a\n \r\n\n");
        reveal_strlit("\n\n");
        assert(vstd::string::is_ascii("a\n \r\n\n") && vstd::string::is_ascii("\n\n"));
        assert("a\n \r\n\n".spec_bytes() =~= seq![97u8,10,32,13,10,10]);
        assert("\n\n".spec_bytes() =~= seq![10u8,10]);
    }
    let missing = field(ConfigField::Null);
    assert(missing matches Err((code,e)) && code == 1 && e@.len() == 0);
    let disabled = field(ConfigField::Bool(false));
    assert(disabled matches Err((code,e)) && code == 1 && e@.len() == 0);
    let enabled = field(ConfigField::Bool(true));
    assert(enabled == Ok(None));
    let rendered = field(ConfigField::Other);
    assert(rendered == Ok(None));
    let literal = field(ConfigField::Text("a\n \r\n\n"));
    assert(literal == Ok(Some(("a\n \r\n\n",4usize))));
    let only_lf = field(ConfigField::Text("\n\n"));
    assert(only_lf == Ok(Some(("\n\n",0usize))));
}

#[cfg(verus_keep_ghost)]
fn config_reads_only_the_selected_commit_and_decodes_only_success(revision:&str, fault:u8)
    requires revision.spec_bytes().len() == 40, delivery::lower_hex(revision.spec_bytes()),
{
    use policy::template_plan::read_fixed_config;
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof { reveal_strlit("x"); assert(vstd::string::is_ascii("x")); }
    let bad = read_fixed_config("x",
        |reason:&str| -> (e:u8) requires reason=="release config requires a commit SHA", ensures e==1 { 1 },
        |_:&str| -> (r:Result<(i32,u8),u8>) requires false { Err(2) },
        |_:i32,_:u8| -> (e:u8) requires false { 3 },
        |_:u8| -> (r:Result<u8,u8>) requires false { Ok(4) });
    assert(bad==Err(1u8));
    let actual = read_fixed_config(revision,
        |_:&str| -> (e:u8) requires false { 1 },
        |sha:&str| -> (r:Result<(i32,u8),u8>) requires sha==revision,
            ensures if fault==0 { r==Err(2u8) } else if fault==1 { r==Ok((17i32,8u8)) }
                else { r==Ok((0i32,9u8)) }
            { if fault==0 { Err(2) } else if fault==1 { Ok((17,8)) } else { Ok((0,9)) } },
        |code:i32,body:u8| -> (e:u8)
            requires fault==1, code==17, body==8, ensures e==3 { 3 },
        |body:u8| -> (r:Result<u8,u8>) requires fault>=2, body==9,
            ensures if fault==2 { r==Err(4u8) } else { r==Ok(5u8) }
            { if fault==2 { Err(4) } else { Ok(5) } });
    match fault {
        0 => assert(actual==Err(2u8)),
        1 => assert(actual==Err(3u8)),
        2 => assert(actual==Err(4u8)),
        _ => assert(actual==Ok(5u8)),
    }
}

#[cfg(verus_keep_ghost)]
fn declared_files_validate_source_then_kind_then_binary_then_list(revision:&str, rows:&[u8])
    requires revision.spec_bytes().len()==40, delivery::lower_hex(revision.spec_bytes()),
{
    use policy::template_plan::release_entries;
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof { reveal_strlit("x"); assert(vstd::string::is_ascii("x")); }
    proof { reveal_strlit("binary"); reveal_strlit("other"); }
    let absent = release_entries::<u8>("x",None,None,None);
    let source = release_entries::<u8>("x",None,None,Some(None));
    let product = release_entries::<u8>(revision,Some("other"),None,Some(None));
    let binary = release_entries::<u8>(revision,Some("binary"),None,Some(None));
    let list = release_entries::<u8>(revision,Some("binary"),Some("app"),Some(None));
    let valid = release_entries(revision,Some("binary"),Some("app"),Some(Some(rows)));
    assert(absent == Ok(None));
    assert(source == Err("release files require a commit SHA"));
    assert(product == Err("release_files requires a binary plan"));
    assert(binary == Err("missing binary"));
    assert(list == Err("release_files must be a list of repository paths"));
    assert(valid == Ok(Some(("app",rows))));
}

#[cfg(verus_keep_ghost)]
fn file_reads_keep_the_full_path_return_the_basename_and_stop_on_error(revision:&str, fault:u8) {
    use policy::template_plan::{read_release_file,release_byte};
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof {
        reveal_strlit("d/Z"); reveal_strlit("Z"); reveal_strlit("mac");
        reveal_strlit("linux"); reveal_strlit("SHA256SUMS");
        assert(vstd::string::is_ascii("d/Z") && vstd::string::is_ascii("Z"));
    }
    let path = "d/Z";
    assert forall|i:int| 0 <= i < path.spec_bytes().len() implies release_byte(path.spec_bytes(),i) by {
        assert(i==0 || i==1 || i==2);
    }
    let result = read_release_file(revision,path,"Z",["mac","linux"],fault==0,
        |p:&str,sha:&str| -> (r:Result<(i32,u8),String>)
            requires fault>0, p=="d/Z", sha==revision,
            ensures if fault==1 { r matches Err(e) && e@=="io"@ }
                else if fault==2 { r==Ok((1i32,5u8)) } else { r==Ok((0i32,7u8)) }
            { if fault==1 { Err("io".to_string()) } else if fault==2 { Ok((1,5)) } else { Ok((0,7)) } },
        |p:&str,sha:&str| -> (e:String)
            requires fault==2, p=="d/Z", sha==revision, ensures e@=="exit"@
            { "exit".to_string() });
    match fault {
        0 => assert(result matches Err(e) && e@=="invalid or duplicate release asset name"@),
        1 => assert(result matches Err(e) && e@=="io"@),
        2 => assert(result matches Err(e) && e@=="exit"@),
        _ => assert(result==Ok(("Z",7u8))),
    }
    let invalid = read_release_file(revision,"d//Z","Z",["Z","linux"],true,
        |_:&str,_:&str| -> (r:Result<(i32,u8),String>) requires false { Err(String::new()) },
        |_:&str,_:&str| -> (e:String) requires false { String::new() });
    proof { reveal_strlit("d//Z"); assert(vstd::string::is_ascii("d//Z")); }
    assert(!release_byte("d//Z".spec_bytes(),2));
    assert(invalid matches Err(e) && e@=="invalid release file path"@);
}

#[cfg(verus_keep_ghost)]
fn main_never_reads_preview_and_landing_owns_the_revision() {
    use policy::template_plan::{Trigger, PlanStart, start_plan, fixed_source};
    let ignored = start_plan(&Trigger::Main,
        || -> (out:Result<u8,u8>) requires false { Err(1) });
    assert(ignored == Ok(PlanStart::Ignore));
    let invalid = start_plan(&Trigger::Dispatch,
        || -> (out:Result<u8,u8>) ensures out == Err(2) { Err(2) });
    assert(invalid == Err(2));
    let dev = start_plan(&Trigger::Dev,
        || -> (out:Result<u8,u8>) requires false { Err(3) });
    assert(dev == Ok(PlanStart::Continue(None)));
    let selected = fixed_source(Some("landed"),&Trigger::Dev,"wrapper",
        || -> (out:Result<&'static str,u8>) requires false { Err(4) });
    assert(selected == Ok("landed"));
    let manual = fixed_source(None,&Trigger::Dispatch,"workflow",
        || -> (out:Result<&'static str,u8>) requires false { Err(5) });
    assert(manual == Ok("workflow"));
}

#[cfg(verus_keep_ghost)]
fn dev_verifies_the_run_before_returning_a_covered_landing() {
    use policy::template_plan::dev_replay;
    let unsupported = dev_replay(1u8,true,false,true,
        |_:u8| -> (r:Result<u8,String>) requires false { Ok(1) },
        |_:u8| -> (r:Result<Option<u8>,String>) requires false { Ok(None) });
    assert(unsupported matches Err(e) && e@ == "unconfigured landing release"@);
    let failed = dev_replay(1u8,true,true,false,
        |_:u8| -> (r:Result<u8,String>)
            ensures r matches Err(e) && e@ == "run"@,
        { Err("run".to_string()) },
        |_:u8| -> (r:Result<Option<u8>,String>) requires false { Ok(None) });
    assert(failed matches Err(e) && e@ == "run"@);
    let done = dev_replay(1u8,true,true,false,
        |c:u8| -> (r:Result<u8,String>) requires c==1, ensures r==Ok(2u8) { Ok(2) },
        |c:u8| -> (r:Result<Option<u8>,String>) requires c==2, ensures r==Ok(Some(9u8)) { Ok(Some(9)) });
    assert(done == Ok(Some(9u8)));
    let blocked = dev_replay(1u8,true,true,false,
        |_:u8| -> (r:Result<u8,String>) ensures r==Ok(2u8) { Ok(2) },
        |c:u8| -> (r:Result<Option<u8>,String>) requires c==2, ensures r==Ok(None) { Ok(None) });
    assert(blocked matches Err(e) && e@ == "source did not configure landing releases"@);
    let direct = dev_replay(1u8,false,false,false,
        |_:u8| -> (r:Result<u8,String>) ensures r==Ok(2u8) { Ok(2) },
        |c:u8| -> (r:Result<Option<u8>,String>) requires c==2, ensures r==Ok(None) { Ok(None) });
    assert(direct == Ok(None));
}

#[cfg(verus_keep_ghost)]
fn replay_uses_the_original_series_and_requires_ancestry() {
    use policy::template_plan::validate_promotion;
    let replay = validate_promotion(Some(7u8),"preview","0.1.0","0.1.2",
        |base:&str, head:&str| -> (r:Result<u8,u8>)
            requires base == "preview", head == "main", ensures r == Ok(1u8) { Ok(1) },
        |main:u8, version:&str| -> (r:Result<(),u8>)
            requires main == 1, version == "0.1.0", ensures r == Ok(()) { Ok(()) });
    assert(replay == Ok(Some(7u8)));
    let fresh = validate_promotion(None::<u8>,"preview","0.1.0","0.1.2",
        |base:&str, head:&str| -> (r:Result<u8,u8>)
            requires base == "main", head == "preview", ensures r == Ok(2u8) { Ok(2) },
        |main:u8, version:&str| -> (r:Result<(),u8>)
            requires main == 2, version == "0.1.2", ensures r == Err(3u8) { Err(3) });
    assert(fresh == Err(3u8));
    let unknown = validate_promotion(Some(8u8),"preview","0.1.0","0.1.2",
        |_:&str,_:&str| -> (r:Result<u8,u8>) ensures r == Err(4u8) { Err(4) },
        |_:u8,_:&str| -> (r:Result<(),u8>) requires false { Ok(()) });
    assert(unknown == Err(4u8));
}

#[cfg(verus_keep_ghost)]
fn missing_uploads_preserve_order_and_fail_closed() {
    use policy::template_publish::{update_notes, upload_files};
    let skipped = update_notes(false,
        |_:bool| -> (out:Result<bool,u8>) requires false { Ok(true) },
        || -> (out:Result<(),u8>) requires false { Ok(()) });
    assert(skipped == Ok(()));
    let failed = update_notes(true,
        |check:bool| -> (out:Result<bool,u8>) requires !check, ensures out == Ok(true) { Ok(true) },
        || -> (out:Result<(),u8>) ensures out == Err(7) { Err(7) });
    assert(failed == Err(7));
    let none = upload_files("v1",0,
        |_:usize| -> (out:Result<String,u8>) requires false { Err(1) },
        |_:Vec<String>| -> (out:Result<(),u8>) requires false { Err(2) });
    assert(none == Ok(()));
    let broken = |i:usize| -> (out:Result<String,u8>)
        ensures if i == 0 { out is Ok } else { out == Err(3) },
    { if i == 0 { Ok("A".to_string()) } else { Err(3) } };
    assert forall|args:Vec<String>| !policy::template_publish::upload_prefix("v1",broken,#[trigger] args@,2) by {
        if policy::template_publish::upload_prefix("v1",broken,args@,2) {
            assert(args@.len()==4);
            let ghost last = args@[3];
            assert(broken.ensures((1usize,),Ok(last)));
        }
    }
    let bad = upload_files("v1",2,broken,
        |_:Vec<String>| -> (out:Result<(),u8>) requires false { Err(4) });
    assert(bad == Err(3));
    let complete = upload_files("v1",2,
        |i:usize| -> (out:Result<String,u8>)
            ensures out is Ok && out->Ok_0@ == (if i == 0 { "B"@ } else { "A"@ }),
        { if i == 0 { Ok("B".to_string()) } else { Ok("A".to_string()) } },
        |args:Vec<String>| -> (out:Result<(),u8>)
            requires args.len()==4, args[0]@=="upload"@, args[1]@=="v1"@,
                args[2]@=="B"@, args[3]@=="A"@,
            ensures out == Ok(()),
        { Ok(()) });
    assert(complete == Ok(()));
}

#[cfg(verus_keep_ghost)]
fn main_update_uses_the_nonforced_reply(advance: bool) {
    use policy::template_publish::confirm_main;
    let preview = confirm_main(1u8,false,
        |_:u8| -> (out:Result<(u8,u8,bool),u8>) requires false { Err(3) },
        |_:u8,_:bool| -> (out:Result<(u8,u8),u8>) requires false { Err(4) },
        |_:u8,_:u8| -> (out:Result<u8,u8>) requires false { Err(5) });
    assert(preview == Ok(1u8));
    let stable = confirm_main(1u8,true,
        |_:u8| -> (out:Result<(u8,u8,bool),u8>) ensures out == Ok((2u8,8u8,advance)) { Ok((2,8,advance)) },
        |_:u8, force:bool| -> (out:Result<(u8,u8),u8>) requires !force, ensures out == Ok((3u8,9u8)) { Ok((3,9)) },
        |c:u8, row:u8| -> (out:Result<u8,u8>) ensures out == Ok(row) { Ok(row) });
    assert(stable == Ok::<u8,u8>(if advance { 9 } else { 8 }));
}

#[cfg(verus_keep_ghost)]
fn reject_drift_before_writes_and_bad_reply_after_patch(drift: bool, public: bool) {
    let result = policy::template_publish::finish_draft(1u8,true,true,
        |_:u8| -> (out:Result<(u8,bool),u8>) ensures out == Ok((2u8,drift)) { Ok((2,drift)) },
        |c:u8, changed:bool, preview:bool, draft:bool, notes:bool| -> (out:Result<u8,u8>)
            requires !preview, draft == notes,
            ensures out == (if draft {
                if c==2 && !changed { Ok(3u8) } else { Err(11u8) }
            } else if c==5 && !changed { Ok(6u8) } else { Err(12u8) }),
        {
            if draft { if c==2 && !changed { Ok(3) } else { Err(11) } }
            else if c==5 && !changed { Ok(6) } else { Err(12) }
        },
        |c:u8, stable:bool| -> (out:Result<u8,u8>) requires stable,
            ensures out == (if c==3 { Ok(4u8) } else { Err(13u8) }),
        { if c==3 { Ok(4) } else { Err(13) } },
        |c:u8, draft:bool| -> (out:Result<(u8,bool),u8>) requires !draft,
            ensures out == (if c==4 { Ok((5u8,!public)) } else { Err(14u8) }),
        { if c==4 { Ok((5,!public)) } else { Err(14) } });
    if drift { assert(result == Err(11u8)); }
    else if !public { assert(result == Err(12u8)); }
    else { assert(result is Ok); }
}

#[cfg(verus_keep_ghost)]
fn publication_request_respects_channel_and_last_pin(good: &str)
    requires good.spec_bytes().len() == 64, delivery::lower_hex(good.spec_bytes()),
{
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof {
        reveal_strlit("0"); reveal_strlit("1"); reveal_strlit("");
        assert(vstd::string::is_ascii("1") && vstd::string::is_ascii("0") && vstd::string::is_ascii(""));
        assert(delivery::decimal("1".spec_bytes(),false));
        assert(delivery::decimal("0".spec_bytes(),true));
    }
    let parts = ["1","0","0"];
    let pins = [good,good];
    let bad = [good,""];
    let stable = delivery::publication_request(false,"1.0.0",&parts,None,&pins);
    let preview = delivery::publication_request(true,"1.0.0",&parts,Some("1"),&pins);
    let mixed = delivery::publication_request(false,"1.0.0",&parts,Some("1"),&bad);
    let invalid = delivery::publication_request(true,"1.0.0",&parts,Some("1"),&bad);
    assert(stable is Ok && preview is Ok);
    assert(mixed == Err::<(),&str>("tag does not identify the selected publication channel"));
    assert(invalid == Err::<(),&str>("invalid expected publication digest"));
}

#[cfg(verus_keep_ghost)]
fn public_replay_checks_the_unconsumed_names<A: delivery::PublicationInventory>(
    pins: &mut A, name: &str, other: &str, digest: &str, draft: bool,
)
    requires
        old(pins).pins().contains_key(name@),
        old(pins).pins()[name@] == digest@,
        old(pins).pins().contains_key(other@),
        name@ != other@,
        digest.spec_bytes().len() == 64,
        delivery::lower_hex(digest.spec_bytes()),
{
    let rows = [(Some(name),Some("uploaded"),Some(digest))];
    let current = delivery::ExistingRelease {
        id: Some(7), tag: Some("v1.0.0"), preview: Some(false), draft: Some(draft),
        target: None, assets: Some(&rows),
    };
    let result = delivery::decide_publication(pins,"v1.0.0",false,"sha",1,Some(current));
    proof {
        reveal_with_fuel(delivery::remaining_after,3);
        assert(pins.pins().contains_key(other@));
        assert(!pins.pins().contains_key(name@));
        assert(pins.pins() != Map::empty());
        if draft { assert(result == Ok(("resume",false))); }
        else { assert(result == Err(delivery::PublicationFailure::Conflict)); }
    }
}

#[cfg(verus_keep_ghost)]
fn replay_needs_the_matching_tag<A: delivery::PublicationInventory>(
    pins: &mut A, reference: u8,
)
    requires old(pins).pins() == Map::empty(),
{
    let rows: [delivery::ObservedAsset;0] = [];
    let current = delivery::ExistingRelease {
        id: Some(1), tag: Some("v2.0.0"), preview: Some(false), draft: Some(false),
        target: Some("sha"), assets: Some(&rows),
    };
    let result = delivery::decide_publication(pins,"v2.0.0",false,"sha",reference,Some(current));
    proof {
        reveal_with_fuel(delivery::remaining_after,2);
        if reference == 1 { assert(result == Ok(("replay",false))); }
        else { assert(result == Err(delivery::PublicationFailure::Conflict)); }
    }
}

#[cfg(verus_keep_ghost)]
fn recursive_evidence_keeps_older_siblings() {
    use policy::evidence::{schedule_children,primary_files};
    let mut stack = Vec::new();
    stack.push(9u8);
    let mut children = Vec::new();
    children.push(2u8);
    children.push(3u8);
    assert(children@[0] == 2 && children@[1] == 3);
    schedule_children(&mut stack,children);
    let next = stack.pop();
    assert(next == Some(2u8));
    let mut deeper = Vec::new();
    deeper.push(4u8);
    assert(deeper@[0] == 4);
    schedule_children(&mut stack,deeper);
    let deep = stack.pop();
    let adjacent = stack.pop();
    let older = stack.pop();
    assert(deep == Some(4u8) && adjacent == Some(3u8) && older == Some(9u8) && stack.len() == 0);
    proof {
        reveal_strlit("stdout"); reveal_strlit("stderr"); reveal_strlit("process.json");
        assert("stdout"@ != "stderr"@);
    }
    let (end, records) = primary_files(0u8,
        |state:u8, label:&'static str| -> (out:(u8,u8))
            ensures out == (if state == 0 && label@ == "stdout"@ { (1u8,8u8) }
                else if state == 1 && label@ == "stderr"@ { (2u8,0u8) }
                else if state == 2 && label@ == "process.json"@ { (3u8,9u8) } else { (0u8,0u8) }),
        {
            if state == 0 && label == "stdout" { (1u8,8u8) }
            else if state == 1 && label == "stderr" { (2u8,0u8) }
            else if state == 2 && label == "process.json" { (3u8,9u8) }
            else { (0u8,0u8) }
        });
    assert(end == 3 && records@ == seq![8u8,0u8,9u8]);
}

#[cfg(verus_keep_ghost)]
fn evidence_status_covers_later_source_and_file() {
    use policy::evidence::{report_status,reported,incomplete,checked_reports};
    proof {
        reveal_strlit("observed"); reveal_strlit("absent"); reveal_strlit("retained");
        reveal_strlit("unavailable"); reveal_strlit("partial");
    }
    let read = |s:&&'static str| -> (r:&str) ensures r@ == (*s)@ { *s };
    let sources = ["absent","observed"];
    let files = ["retained","retained"];
    let bad = ["observed","unavailable"];
    let partial = ["retained","unavailable"];
    let all = report_status(&sources,&files,read);
    let source_failure = report_status(&bad,&files,read);
    let file_failure = report_status(&sources,&partial,read);
    assert(!incomplete(&sources,read,true)) by {
        assert forall|i:int| 0 <= i < 2 implies !reported(&sources[i],read,true,false) by {
            assert(i == 0 || i == 1);
        }
    }
    assert(!incomplete(&files,read,false));
    assert(all@ == "retained"@);
    assert(!checked_reports(&bad,read,true,2)) by {
        assert(!reported(&bad[1],read,true,true));
    }
    assert(!checked_reports(&partial,read,false,2)) by {
        assert(!reported(&partial[1],read,false,true));
    }
    assert(source_failure@ == "partial"@ && file_failure@ == "partial"@);
}

#[cfg(verus_keep_ghost)]
fn compatible_update_needs_both_files() {
    use policy::compatible_update::{Change, Commit, Update, eligible, matches_update,
        observed_file, accepted_prefix, version};
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof {
        reveal_strlit("1"); reveal_strlit("0"); reveal_strlit("/api"); reveal_strlit("p");
        reveal_strlit("dev"); reveal_strlit(""); reveal_strlit("api"); reveal_strlit("other");
        assert(vstd::string::is_ascii("1") && vstd::string::is_ascii("0"));
        assert(vstd::string::is_ascii("/api"));
        assert(delivery::decimal("1".spec_bytes(),false));
        assert(delivery::decimal("0".spec_bytes(),true));
        assert(policy::version_order::earlier("0".spec_bytes(),"1".spec_bytes()));
    }
    let old = ["1","0","1"];
    let new = ["1","1","0"];
    let u = Update { eco:"cargo", group:"", unchanged:true, kind:"direct:production",
        old:"1.0.1", new:"1.1.0", previous:&old, next:&new, level:"version-update:semver-minor",
        dependency:"p", path:"/api", target:"dev" };
    let c = Commit { single:true, head:"a", observed:"a", branch:true, login:"dependabot[bot]",
        signed:true, bumps:1, name:"p", from:"1.0.1", to:"1.1.0", entries:1, grouped:false,
        base:"dev", actual:"/api", qualified:"/api/dev", matching_ref:true, parent:"api", expected:Some(2) };
    assert(matches_update(&u,&c,2));
    let decode = |id:&u8| -> (r:Change<'_>)
        ensures r.status@ == "modified"@, r.parent@ == (if *id == 2 { "other"@ } else { "api"@ }),
            r.name@ == (if *id == 0 { "Cargo.lock"@ } else { "Cargo.toml"@ }),
        {
            if *id == 0 { Change { path:"api/Cargo.lock",parent:"api",name:"Cargo.lock",status:"modified" } }
            else if *id == 2 { Change { path:"other/Cargo.toml",parent:"other",name:"Cargo.toml",status:"modified" } }
            else { Change { path:"api/Cargo.toml",parent:"api",name:"Cargo.toml",status:"modified" } }
        };
    let good = [0u8,1u8];
    assert forall|i:int| 0 <= i < 2 implies !(#[trigger] observed_file(u.eco,c.parent,&good[i],decode,false)) by {
        assert(i == 0 || i == 1);
    }
    let ok = eligible(&u,&c,&good,decode);
    assert(ok);
    let bad = [0u8,2u8];
    assert(!observed_file(u.eco,c.parent,&bad[1],decode,true));
    let mixed = eligible(&u,&c,&bad,decode);
    if mixed { assert(accepted_prefix(u.eco,c.parent,&bad,decode,2)); }
    assert(!mixed);
    let short = eligible(&u,&c,&[0u8],decode);
    assert(!short);
    let zero = version(&["0","0","1"],&["0","1","0"],"version-update:semver-minor");
    assert(!zero);
    let missing = Commit { expected:None, ..c };
    let unknown = eligible(&u,&missing,&good,decode);
    assert(!unknown);
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn method_cardinality() {
    use policy::recipe::{unique_methods, recipe_header, Header};
    let zero = [1usize,0];
    let duplicate = [2usize,1];
    proof {
        reveal_strlit("");
        assert(zero@[1] == 0);
        assert(duplicate@[0] == 2);
    }
    expect_recipe(!unique_methods(&zero));
    expect_recipe(!unique_methods(&duplicate));
    expect_recipe(matches!(recipe_header("chrono-release-build/v5",true,true,true,"",true), Header::Inputs));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recipe_unit_admission() {
    use policy::recipe::{admit_unit, Admission};
    expect_recipe(matches!(admit_unit(true,false,false,true,0,true,true,false), Admission::InvalidId));
    expect_recipe(matches!(admit_unit(true,false,true,true,1,true,true,false), Admission::InvalidBuild));
    expect_recipe(matches!(admit_unit(true,false,true,true,0,true,true,false), Admission::Build));
    expect_recipe(matches!(admit_unit(true,false,true,false,1,false,false,false), Admission::InvalidOperation));
    expect_recipe(matches!(admit_unit(true,false,true,false,1,false,false,true), Admission::Verify));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn staged_owners_and_consumption() {
    use policy::recipe::{covers, consumption, Consumption};
    let dir = [97u8,47];
    let child = [97u8,47,98];
    let sibling = [97u8,98,47];
    proof {
        assert forall|i:int| 0 <= i < dir.len() implies dir@[i] == child@[i] by {
            assert(i == 0 || i == 1);
        }
        assert(dir@[1] != sibling@[1]);
    }
    expect_recipe(covers(&dir, &child, true));
    expect_recipe(!covers(&dir, &sibling, true));
    expect_recipe(!covers(&child, &child, true));
    expect_recipe(covers(&child, &child, false));
    let path: &[u8] = &dir;
    let file: &[u8] = &child;
    let unique = [(None, None), (Some(path), Some(false))];
    let ambiguous = [(Some(path), Some(false)), (Some(file), Some(false))];
    let tracked_rows = [(Some(path), Some(true))];
    let exact = [(Some(file), Some(false))];
    let accepted = policy::recipe::write_owner(&unique, file, false, false);
    proof { assert(policy::recipe::sole_owner(&unique, file, false, 1)); }
    assert(accepted == Some(1usize));
    let denied = policy::recipe::write_owner(&ambiguous, file, false, false);
    let guarded = policy::recipe::write_owner(&tracked_rows, file, false, false);
    let directory_only = policy::recipe::write_owner(&exact, file, true, false);
    assert(denied.is_none() && guarded.is_none() && directory_only.is_none());
    expect_recipe(matches!(consumption(false, 1, false, false, false), Consumption::Missing));
    expect_recipe(matches!(consumption(false, 0, false, false, false), Consumption::Unused));
    expect_recipe(matches!(consumption(true, 1, true, true, false), Consumption::Reject));
    expect_recipe(matches!(consumption(true, 1, true, true, true), Consumption::Declared));
}

#[cfg(verus_keep_ghost)]
fn consumption_requires_exact_metadata_and_three_observations() {
    use policy::receipt::{staged_identity, consumption_trace, StagedFile};
    let planned = StagedFile { path: "bin/a", digest: Some("abc"), size: Some(4), mode: Some(493), clear: true };
    let observed = StagedFile { path: "bin/a", digest: Some("abc"), size: Some(4), mode: Some(493), clear: true };
    let mode = StagedFile { path: "bin/a", digest: Some("abc"), size: Some(4), mode: Some(420), clear: true };
    let missing = StagedFile { path: "bin/a", digest: Some("abc"), size: Some(4), mode: Some(493), clear: false };
    let ok = staged_identity(&observed, &planned);
    let altered = staged_identity(&mode, &planned);
    let failed = staged_identity(&missing, &planned);
    assert(ok && !altered && !failed);
    let empty = consumption_trace(&[], "verify", &[planned]);
    assert(!empty);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn workflow_identity_reuse() {
    use policy::workflow_identity::{same_workflow, selected_channel, Channel};
    expect_recipe(matches!(same_workflow("a", "a", "id", || Err(1u8)), Ok(true)));
    expect_recipe(matches!(selected_channel(2), Some(Channel::Stable)));
    expect_recipe(selected_channel(3).is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_resume_can_continue_after_draft_readback() {
    use policy::template_publish::resume_draft;
    proof {
        reveal_strlit("create"); reveal_strlit("resume");
        reveal_strlit("replay"); reveal_strlit("unknown");
        assert("create"@[0] != "resume"@[0]);
        assert("replay"@[2] != "resume"@[2]);
        assert("unknown"@[0] != "resume"@[0]);
    }
    expect_recipe(matches!(resume_draft("create", 5u8, || Ok(true)), Err(5)));
    expect_recipe(matches!(resume_draft("replay", 5u8, || Ok(true)), Err(5)));
    expect_recipe(matches!(resume_draft("unknown", 5u8, || Ok(true)), Err(5)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn ordered_members_preserve_multiplicity() {
    use policy::recipe::ordered_members;
    proof {
        reveal_strlit("a"); reveal_strlit("b");
        assert("a"@[0] != "b"@[0]);
    }
    expect_recipe(!ordered_members(&["a"], &["a","b"]));
    let repeated = ["a","a"];
    let expected = ["a","b"];
    proof { assert(repeated@[1]@ != expected@[1]@); }
    expect_recipe(!ordered_members(&repeated, &expected));
    expect_recipe(ordered_members(&expected, &expected));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn public_releases_cannot_be_repaired_in_place() {
    use policy::publication::{publish_validated, update_draft};
    let rejected = update_draft(Some(false), 1, 2u8, 3u8, || Ok(4u8));
    expect_recipe(matches!(rejected, Err(3)));
    let reused = update_draft(Some(false), 0, 2u8, 3u8, || Ok(4u8));
    expect_recipe(matches!(reused, Ok(2)));
    let failed = publish_validated(true, true, false, true, 5u8, || Ok(true));
    expect_recipe(matches!(failed, Err(5)));
    let changed = publish_validated(true, true, true, false, 6u8, || Ok(true));
    expect_recipe(matches!(changed, Err(6)));
    let public = publish_validated(false, true, true, true, 7u8, || Ok(true));
    expect_recipe(matches!(public, Ok(false)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn manifest_binds_the_installation() {
    use policy::native_delivery::manifest_matches;
    expect_recipe(manifest_matches(true,true,true,true,true,true));
    expect_recipe(!manifest_matches(true,false,true,true,true,true));
    expect_recipe(!manifest_matches(true,true,false,true,true,true));
    expect_recipe(!manifest_matches(true,true,true,false,true,true));
    expect_recipe(!manifest_matches(true,true,true,true,false,true));
    expect_recipe(!manifest_matches(true,true,true,true,true,false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn readback_is_mandatory() {
    expect_recipe(!policy::publication::release_confirmed(false, true));
    expect_recipe(!policy::publication::release_confirmed(true, false));
    expect_recipe(policy::publication::release_confirmed(true, true));
    expect_recipe(!policy::execution::consistent_compiler(true, true));
    expect_recipe(!policy::execution::import_asset(true, false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn ownership_must_follow_request_and_match_draft() {
    use policy::publication::{ownership_step, OwnershipStep};
    expect_recipe(matches!(ownership_step("draft-created", false, None, false,
        Some(1), false, false), OwnershipStep::Refuse));
    expect_recipe(matches!(ownership_step("draft-created", true, None, false,
        Some(1), false, false), OwnershipStep::Draft));
    expect_recipe(matches!(ownership_step("tag-created", true, Some(1), false,
        Some(2), true, true), OwnershipStep::Refuse));
    expect_recipe(matches!(ownership_step("tag-created", true, Some(1), false,
        Some(1), true, true), OwnershipStep::Tag));
    expect_recipe(!policy::native_delivery::publication_receipt(true, true, true, false, true, Some(true), true));
    expect_recipe(!policy::local::worker_slot(0, 2, 2, 2));
    expect_recipe(policy::source_history::deeper_history(u64::MAX, true).is_err());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_paths_and_originals() {
    use policy::files::safe_relative;
    let parent = [46u8,46];
    let embedded = [97u8,47,46,46,47,98];
    let slash = [97u8,92,98];
    proof {
        assert(!policy::files::acceptable_at(parent@, 0));
        assert(!policy::files::acceptable_at(embedded@, 2));
        assert(!policy::files::acceptable_at(slash@, 1));
    }
    expect_recipe(!safe_relative(&parent));
    expect_recipe(!safe_relative(&embedded));
    expect_recipe(!safe_relative(&slash));
    expect_recipe(!policy::staging::selected_source(None, "out", true));
    expect_recipe(!policy::receipt::original_metadata(true, true, 7, 8));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recipe_ownership_and_reuse() {
    use policy::recipe::{owner_allows_write, collector_binding, preview::requires_build};
    expect_recipe(owner_allows_write(1, Some(false), false));
    expect_recipe(!owner_allows_write(1, None, false));
    expect_recipe(!owner_allows_write(2, Some(false), false));
    expect_recipe(!owner_allows_write(1, Some(false), true));
    expect_recipe(!collector_binding(true, false, false, false, true));
    expect_recipe(!requires_build(true, false, false, true));
    expect_recipe(requires_build(false, false, false, true));
    expect_recipe(requires_build(true, true, false, true));
    expect_recipe(requires_build(true, false, true, true));
    expect_recipe(requires_build(true, false, false, false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn delivery_needs_the_original_and_unchanged_source() {
    use policy::native_delivery::{route, Route, distribution_mode, release_matches};
    use policy::workflow_identity::Channel;
    use policy::receipt::{passed_unit, retained_producer};
    expect_recipe(matches!(route(&Channel::Build, true), Route::AssembleOnly));
    expect_recipe(matches!(route(&Channel::Stable, false), Route::Reject));
    expect_recipe(matches!(route(&Channel::Preview, true), Route::PublishPreview));
    expect_recipe(matches!(route(&Channel::Stable, true), Route::PromotePreview));
    proof {
        assert(493u64 & 73u64 == 73u64) by (bit_vector);
        assert(420u64 & 73u64 == 0u64) by (bit_vector);
    }
    expect_recipe(!distribution_mode(0o644));
    expect_recipe(distribution_mode(0o755));
    expect_recipe(!distribution_mode(0o10755));
    expect_recipe(!release_matches(true, true, true, false));
    expect_recipe(passed_unit(Some("chrono-release-unit/v1"), Some("passed"), true, true, true));
    expect_recipe(!passed_unit(Some("chrono-release-unit/v1"), Some("passed"), false, true, true));
    expect_recipe(!passed_unit(Some("chrono-release-unit/v1"), None, true, true, true));
    expect_recipe(!retained_producer(true, true, true, true, true, &[49], &[50], &[51]));
    expect_recipe(!retained_producer(true, true, true, true, false, &[49], &[48], &[51]));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn component_segments_are_nonempty() {
    let valid = [99u8,104,114,111,110,111,45,97];
    let empty = [99u8,104,114,111,110,111,45];
    let doubled = [99u8,104,114,111,110,111,45,45,97];
    proof {
        assert(valid@.take(7) =~= seq![99u8,104,114,111,110,111,45]);
        assert forall|i:int| 7 <= i < valid.len() implies policy::component_pin::part_byte(valid@, i) by {
            assert(i == 7 && valid@[7] == 97);
        }
        assert(doubled@[7] == 45);
        assert(!policy::component_pin::part_byte(doubled@, 7));
    }
    expect_recipe(policy::component_pin::component(&valid));
    expect_recipe(!policy::component_pin::component(&empty));
    expect_recipe(!policy::component_pin::component(&doubled));
    expect_recipe(!policy::graphic_token(&[65,32,66]));
    expect_recipe(policy::graphic_token(&[33,126]));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_gates_reject_incomplete_inputs() {
    use policy::template_publish::{publication, Publication};
    proof {
        reveal_strlit("upload"); reveal_strlit("create"); reveal_strlit("resume"); reveal_strlit("replay");
        assert("upload"@[0] == 'u' && "replay"@[0] == 'r'
            && "resume"@[0] == 'r' && "create"@[0] == 'c');
    }
    expect_recipe(matches!(publication("upload"), Publication::Invalid));
    expect_recipe(matches!(publication("replay"), Publication::Replay));
    expect_recipe(policy::execution::package_matches(true, true, true, true, 1, true));
    expect_recipe(!policy::execution::package_matches(true, true, false, true, 1, true));
    expect_recipe(!policy::execution::package_matches(true, true, true, true, 2, true));
    expect_recipe(!policy::execution::package_matches(true, true, true, true, 1, false));
    expect_recipe(!policy::recipe::preview::unaffected(1, true));
    expect_recipe(!policy::recipe::preview::public_preview(None, Some(true), true, true));
    expect_recipe(policy::recipe::build_binding(0, true, true));
    expect_recipe(!policy::recipe::build_binding(1, true, true));
    expect_recipe(policy::recipe::capacity(true, true, 4, 4, 60, 240));
    expect_recipe(!policy::recipe::capacity(true, true, 4, 5, 60, 240));
    expect_recipe(!policy::recipe::capacity(true, true, 1, 1, 0, 240));
    expect_recipe(!policy::template_plan::recognized_workflow(false, false, true));
    expect_recipe(policy::template_plan::recognized_workflow(false, true, true));
    expect_recipe(policy::release_document::retry_delay(Some(2), Some(31), 0) == 31);
    expect_recipe(policy::release_document::retry_delay(Some(-3), None, 2) == 1);
    expect_recipe(policy::release_document::retry_delay(None, None, 6) == 480);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_retries_preserve_limits_and_leave_time_for_the_next_attempt() {
    use policy::release_document::{RetryAfter, retry_bounds, retry_fits, seconds_field};
    expect_recipe(seconds_field(&[48, 57]));
    expect_recipe(!seconds_field(&[47]));
    expect_recipe(!seconds_field(&[58]));
    expect_recipe(!seconds_field(&[]));
    expect_recipe(seconds_field(&[48; 18]));
    expect_recipe(!seconds_field(&[48; 19]));
    let both = retry_bounds(RetryAfter::Date(107), true, Some(Some(113)), 100);
    expect_recipe(matches!(both, Ok((Some(7), Some(14)))));
    let remaining = retry_bounds(RetryAfter::Seconds(4), false, Some(None), 100);
    expect_recipe(matches!(remaining, Ok((Some(4), None))));
    let reset = retry_bounds(RetryAfter::Absent, true, Some(None), 100);
    expect_recipe(reset.is_err());
    let invalid = retry_bounds(RetryAfter::Invalid, true, Some(None), 100);
    expect_recipe(invalid.is_err());
    let limits = retry_bounds(RetryAfter::Seconds(1), true, Some(Some(130)), 100);
    expect_recipe(matches!(limits, Ok((Some(1), Some(31)))));
    expect_recipe(policy::release_document::retry_delay(Some(1), Some(31), 0) == 31);
    expect_recipe(!retry_fits(31, 31, 0));
    expect_recipe(retry_fits(31, 31, 1));
    expect_recipe(!retry_fits(9, 9, 0));
    expect_recipe(retry_fits(9, 9, 1));
    expect_recipe(!retry_fits(9, 8, 999_999_999));
}

#[cfg(verus_keep_ghost)]
struct RetryFields {
    after: &'static str,
    remaining: &'static str,
    reset: &'static str,
}

#[cfg(verus_keep_ghost)]
impl policy::release_document::RetryHeaders for RetryFields {
    closed spec fn value(&self, key: Seq<char>) -> Option<&str> {
        if key == "date"@ { Some("start") }
        else if key == "retry-after"@ { Some(self.after) }
        else if key == "x-ratelimit-remaining"@ { Some(self.remaining) }
        else if key == "x-ratelimit-reset"@ { Some(self.reset) }
        else { None }
    }
    closed spec fn decimal(&self, raw: Seq<char>) -> Option<u64> {
        if raw == "0007"@ { Some(7) } else { Some(130) }
    }
    closed spec fn date(&self, raw: Seq<char>) -> Option<i128> {
        if raw == "start"@ { Some(100) } else if raw == "later"@ { Some(142) } else { None }
    }
    closed spec fn clock(&self) -> i128 { 50 }

    fn field(&self, key: &str) -> Option<&str> {
        if str::eq(key,"date") { Some("start") }
        else if str::eq(key,"retry-after") { Some(self.after) }
        else if str::eq(key,"x-ratelimit-remaining") { Some(self.remaining) }
        else if str::eq(key,"x-ratelimit-reset") { Some(self.reset) }
        else { None }
    }
    fn number(&self, raw: &str) -> Option<u64> {
        if str::eq(raw,"0007") { Some(7) } else { Some(130) }
    }
    fn timestamp(&self, raw: &str) -> Option<i128> {
        if str::eq(raw,"start") { Some(100) }
        else if str::eq(raw,"later") { Some(142) } else { None }
    }
    fn now(&self) -> i128 { 50 }
}

#[cfg(verus_keep_ghost)]
fn retries_observe_the_selected_headers() {
    use policy::release_document::header_delay;
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof {
        reveal_strlit(""); reveal_strlit("0"); reveal_strlit("00"); reveal_strlit("0007");
        reveal_strlit("130"); reveal_strlit("later"); reveal_strlit("0000000000000000007");
        reveal_strlit("start"); reveal_strlit("bad"); reveal_strlit("date");
        reveal_strlit("retry-after"); reveal_strlit("x-ratelimit-remaining");
        reveal_strlit("x-ratelimit-reset");
        assert(vstd::string::is_ascii("130") && vstd::string::is_ascii("0007"));
        assert(vstd::string::is_ascii("later") && vstd::string::is_ascii("bad"));
        assert(vstd::string::is_ascii("") && vstd::string::is_ascii("0000000000000000007"));
        let b = "130".spec_bytes();
        assert forall|i:int| 0 <= i < b.len() implies 48 <= #[trigger] b[i] <= 57 by {
            assert(i == 0 || i == 1 || i == 2);
        }
        let a = "0007".spec_bytes();
        assert forall|i:int| 0 <= i < a.len() implies 48 <= #[trigger] a[i] <= 57 by {
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        }
        assert("later".spec_bytes()[0] > 57);
        assert("bad".spec_bytes()[0] > 57);
    }
    let both = header_delay(&RetryFields { after:"0007", remaining:"0", reset:"130" }, 2);
    assert(both == Ok(31));
    let not_depleted = header_delay(&RetryFields { after:"0007", remaining:"00", reset:"130" }, 2);
    assert(not_depleted == Ok(7));
    let empty = header_delay(&RetryFields { after:"", remaining:"0", reset:"" }, 1);
    assert(empty == Ok(120));
    let date = header_delay(&RetryFields { after:"later", remaining:"0", reset:"130" }, 0);
    assert(date == Ok(42));
    let bad = header_delay(&RetryFields { after:"0000000000000000007", remaining:"0", reset:"bad" }, 0);
    assert(bad == Err("invalid GitHub Retry-After header"));
    let reset = header_delay(&RetryFields { after:"", remaining:"0", reset:"bad" }, 0);
    assert(reset == Err("invalid GitHub X-RateLimit-Reset header"));
}

#[cfg(verus_keep_ghost)]
fn component_publication_requires_the_exact_environment_prefix(names: &[String], fault: u8) {
    use policy::template_build::publish_from_environment;
    let result = publish_from_environment(names,
        |key: &'static str| -> (r: Result<String, String>)
            requires key == "GITHUB_REPOSITORY"
                || (fault > 0 && key == "GITHUB_REF_NAME")
                || (fault > 1 && key == "PRERELEASE"),
            ensures
                if key == "GITHUB_REPOSITORY" {
                    if fault == 0 { r matches Err(e) && e@ == "repository error"@ }
                    else { r matches Ok(s) && s@ == "org/project"@ }
                } else if key == "GITHUB_REF_NAME" {
                    if fault == 1 { r matches Err(e) && e@ == "ref error"@ }
                    else { r matches Ok(s) && s@ == "v2"@ }
                } else {
                    if fault == 2 { r matches Err(e) && e@ == "mode error"@ }
                    else { r matches Ok(s) && s@ == "true"@ }
                },
        {
            if key == "GITHUB_REPOSITORY" {
                if fault == 0 { Err("repository error".to_string()) } else { Ok("org/project".to_string()) }
            } else if key == "GITHUB_REF_NAME" {
                if fault == 1 { Err("ref error".to_string()) } else { Ok("v2".to_string()) }
            } else if fault == 2 { Err("mode error".to_string()) } else { Ok("true".to_string()) }
        },
        |repo: String, tag: String, preview: String, assets: &[String]| -> (r: Result<i32, String>)
            requires fault > 2, repo@ == "org/project"@, tag@ == "v2"@, preview@ == "true"@,
                assets == names,
            ensures if fault == 3 { r matches Err(e) && e@ == "dispatch error"@ } else { r == Ok(19i32) }
        { if fault == 3 { Err("dispatch error".to_string()) } else { Ok(19) } });
    match fault {
        0 => assert(result matches Err(e) && e@ == "repository error"@),
        1 => assert(result matches Err(e) && e@ == "ref error"@),
        2 => assert(result matches Err(e) && e@ == "mode error"@),
        3 => assert(result matches Err(e) && e@ == "dispatch error"@),
        _ => assert(result == Ok(19i32)),
    }
}

#[cfg(verus_keep_ghost)]
fn self_release_reads_only_the_selected_environment_and_dispatches(publishing: bool, fault: u8) {
    use policy::template_build::self_release_from_environment;
    let (operation, first, second, third) = if publishing {
        ("publish-self-release", "GITHUB_REPOSITORY", "GITHUB_REF_NAME", "PRERELEASE")
    } else {
        ("stage-self-release", "PLATFORM", "CARGO_TARGET_DIR", "RUNNER_TEMP")
    };
    proof {
        reveal_strlit("publish-self-release");
        reveal_strlit("stage-self-release");
        assert("publish-self-release"@.len() == 20);
        assert("stage-self-release"@.len() == 18);
    }
    let result = self_release_from_environment(
        operation,
        |key: &'static str| -> (r: Result<String, String>)
            requires key == first || (fault > 0 && key == second) || (fault > 1 && key == third),
            ensures
                if key == first {
                    if fault == 0 { r matches Err(e) && e@ == "first read"@ }
                    else { r matches Ok(s) && s@ == "first value"@ }
                } else if key == second {
                    if fault == 1 { r matches Err(e) && e@ == "second read"@ }
                    else { r matches Ok(s) && s@ == "second value"@ }
                } else {
                    if fault == 2 { r matches Err(e) && e@ == "third read"@ }
                    else { r matches Ok(s) && s@ == "third value"@ }
                },
        {
            if key == first {
                if fault == 0 { Err("first read".to_string()) } else { Ok("first value".to_string()) }
            } else if key == second {
                if fault == 1 { Err("second read".to_string()) } else { Ok("second value".to_string()) }
            } else if fault == 2 { Err("third read".to_string()) }
            else { Ok("third value".to_string()) }
        },
        |platform: String, target: String, temp: String| -> (r: Result<i32, String>)
            requires !publishing, fault > 2,
                platform@ == "first value"@, target@ == "second value"@, temp@ == "third value"@,
            ensures if fault == 3 { r matches Err(e) && e@ == "stage error"@ } else { r == Ok(17i32) }
        { if fault == 3 { Err("stage error".to_string()) } else { Ok(17) } },
        |repo: String, tag: String, preview: String| -> (r: Result<i32, String>)
            requires publishing, fault > 2,
                repo@ == "first value"@, tag@ == "second value"@, preview@ == "third value"@,
            ensures if fault == 3 { r matches Err(e) && e@ == "publish error"@ } else { r == Ok(19i32) }
        { if fault == 3 { Err("publish error".to_string()) } else { Ok(19) } },
    );
    match fault {
        0 => assert(result matches Err(e) && e@ == "first read"@),
        1 => assert(result matches Err(e) && e@ == "second read"@),
        2 => assert(result matches Err(e) && e@ == "third read"@),
        3 => if publishing {
            assert(result matches Err(e) && e@ == "publish error"@);
        } else {
            assert(result matches Err(e) && e@ == "stage error"@);
        },
        _ => assert(result == Ok(if publishing { 19i32 } else { 17i32 })),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn component_manifest_rejects_before_open() {
    use policy::template_build::publish_components;
    let invalid = publish_components("org/repo", "v1", "true", &[],
        |_: &[&str]| -> (out: Result<i32, String>) requires false { Ok(0) },
        |_: Vec<&str>| -> (s: i32) requires false { 0 });
    expect_recipe(invalid.is_err());
    let flag = publish_components("org/repo", "v1", "TRUE", &[],
        |_: &[&str]| -> (out: Result<i32, String>) requires false { Ok(0) },
        |_: Vec<&str>| -> (s: i32) requires false { 0 });
    expect_recipe(policy::same_text(flag.unwrap_err().as_str(), "invalid source job prerelease output"));
}

#[cfg(verus_keep_ghost)]
fn dispatch_requires_a_whole_separator(cmd: String, file: String, sep: String)
    requires cmd@ == "publish-assets"@, file@ != "--"@, sep@ == "--"@,
{
    let args = [cmd, file, sep];
    assert(args@.skip(1)[1]@ == "--"@);
    assert(command::has_separator(args@.skip(1)));
    let full = command::dispatch_assets(&args,
        |_: &[String]| -> (s: i32) requires false { 0 },
        |tail: &[String]| -> (s: i32)
            requires tail.len() == 2, tail@[0]@ != "--"@, tail@[1]@ == "--"@,
            ensures s == 2,
        { 2 });
    expect_recipe(matches!(full, Some(2)));
    let component = command::dispatch_assets(&args[..2],
        |tail: &[String]| -> (s: i32)
            requires tail.len() == 1, tail@[0]@ != "--"@,
            ensures s == 19,
        { 19 },
        |_: &[String]| -> (s: i32) requires false { 0 });
    expect_recipe(matches!(component, Some(19)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn component_manifest_precedes_publication() {
    use policy::template_build::{launch_error_status, publication_args, publish_checked};
    expect_recipe(launch_error_status(true) == 127);
    expect_recipe(launch_error_status(false) == 126);
    let names = ["first", "second"];
    let failure = publication_args("org/repo", "v1", false, &names, 73);
    expect_recipe(matches!(failure, Err(73)));
    let args = publication_args("org/repo", "v1", true, &names, 0).unwrap();
    expect_recipe(args.len() == 13);
    expect_recipe(policy::same_text(args[9], "--prerelease=true"));
    expect_recipe(policy::same_text(args[10], "first"));
    expect_recipe(policy::same_text(args[11], "second"));
    expect_recipe(policy::same_text(args[12], "SHA256SUMS"));
    let failed = publish_checked("org/repo", "v1", false, &names,
        |input: &[&str]| -> (code: i32)
            requires input@ == names@,
            ensures code == 73,
        { 73 },
        |_: Vec<&str>| -> (code: i32) requires false { 0 },
    );
    expect_recipe(failed == 73);
    let published = publish_checked("org/repo", "v1", true, &names,
        |_: &[&str]| -> (code: i32) ensures code == 0 { 0 },
        |args: Vec<&str>| -> (code: i32)
            requires args.len() == 13, args@[10] == "first", args@[11] == "second",
            ensures code == 19,
        { 19 },
    );
    expect_recipe(published == 19);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn copier_publisher_argument_boundaries() {
    expect_recipe(policy::component_cli::public_result(true) == 0);
    expect_recipe(policy::component_cli::public_result(false) == 1);
    use policy::component_cli::{api_outcome, option_value, ApiOutcome, OptionValue};
    expect_recipe(matches!(api_outcome(true,false,false,false),ApiOutcome::Json));
    expect_recipe(matches!(api_outcome(true,true,false,false),ApiOutcome::Patched));
    expect_recipe(matches!(api_outcome(false,false,true,true),ApiOutcome::Absent));
    expect_recipe(matches!(api_outcome(false,true,true,true),ApiOutcome::Rejected));
    expect_recipe(matches!(api_outcome(false,false,true,false),ApiOutcome::Rejected));
    expect_recipe(matches!(option_value(true,true,false), OptionValue::TakeInline));
    expect_recipe(matches!(option_value(true,false,true), OptionValue::TakeNext));
    expect_recipe(matches!(option_value(true,false,false), OptionValue::Missing));
    expect_recipe(matches!(option_value(false,false,true), OptionValue::Flag));
    expect_recipe(matches!(option_value(false,true,false), OptionValue::Unexpected));
}

#[cfg(verus_keep_ghost)]
fn copier_values_keep_the_first_delimiter() {
    use policy::component_cli::{token, first, position, abbreviations, Token};
    let tag: &[u8] = &[45,45,116];
    let other: &[u8] = &[45,45,120];
    let flags = [other,other,tag,other,other,other,other];
    let inline = [45u8,45,116,61,97,61,98];
    let word = token(&inline, &flags);
    proof {
        let i = position(inline@,61);
        assert(first(inline@,61,i)) by {
            assert(first(inline@,61,3)) by {
                assert forall|j:int| 0 <= j < 3 implies #[trigger] inline@[j] != 61 by {
                    assert(j == 0 || j == 1 || j == 2);
                }
            }
        }
        if i < 3 { assert(i == 0 || i == 1 || i == 2); }
        if 3 < i { assert(inline@[3] != 61); }
        assert(i == 3);
        assert(inline@.take(i) =~= tag@);
        assert(policy::component_cli::flag_prefix(tag@,tag@));
        assert(!policy::component_cli::flag_prefix(other@,tag@)) by { assert(other@[2] != tag@[2]); }
        reveal_with_fuel(abbreviations,8);
        assert(abbreviations(flags@,tag@,7) =~= seq![2usize]);
    }
    assert(word matches Token::Option(2,Some(4)));
    let end = token(&[45,45],&flags);
    assert(end is End);
    let repeated = [45u8,104,104,45,120];
    let help = token(&repeated,&flags);
    proof {
        let tail = repeated@.skip(2);
        assert(tail[1] == 45);
        assert forall|j:int| 0 <= j < 1 implies #[trigger] tail[j] == 104 by {}
    }
    assert(help matches Token::Option(6,Some(3)));
    let empty = token(&[45,104,61],&flags);
    assert(empty matches Token::Option(6,Some(3)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cargo_build_stops_on_the_first_failed_command() {
    use policy::template_build::self_asset;
    proof {
        reveal_strlit("macos-aarch64");
        reveal_strlit("linux-x86_64");
        reveal_strlit("linux-aarch64");
        reveal_strlit("../linux-x86_64");
        assert("linux-x86_64"@[0] != "macos-aarch64"@[0]);
        assert("linux-aarch64"@[0] != "macos-aarch64"@[0]);
        assert("linux-aarch64"@[6] != "linux-x86_64"@[6]);
        assert("../linux-x86_64"@[0] != "macos-aarch64"@[0]);
        assert("../linux-x86_64"@[0] != "linux-x86_64"@[0]);
        assert("../linux-x86_64"@[0] != "linux-aarch64"@[0]);
    }
    expect_recipe(policy::same_text(self_asset("macos-aarch64").unwrap(), "chrono-host-release-macos-aarch64"));
    expect_recipe(policy::same_text(self_asset("linux-x86_64").unwrap(), "chrono-host-release-linux-x86_64"));
    expect_recipe(policy::same_text(self_asset("linux-aarch64").unwrap(), "chrono-host-release-linux-aarch64"));
    expect_recipe(self_asset("../linux-x86_64").is_none());
    use policy::template_build::CargoStep::{Compile, Exercise, Copy, Finished};
    use policy::template_build::{after_cargo_step, script_path_status, script_spawn_error};
    expect_recipe(script_path_status(true, false, 127) == 1);
    expect_recipe(script_path_status(true, false, 126) == 1);
    expect_recipe(script_path_status(false, false, 127) == 127);
    expect_recipe(script_path_status(false, false, 126) == 126);
    expect_recipe(script_path_status(true, true, 1) == 126);
    expect_recipe(script_spawn_error(Compile, true) == (5, true, 127));
    expect_recipe(script_spawn_error(Exercise, true) == (6, false, 127));
    expect_recipe(script_spawn_error(Copy, false) == (7, false, 126));
    expect_recipe(matches!(after_cargo_step(Compile, 0), Exercise));
    expect_recipe(matches!(after_cargo_step(Exercise, 0), Copy));
    expect_recipe(matches!(after_cargo_step(Copy, 0), Finished(0)));
    expect_recipe(matches!(after_cargo_step(Compile, 101), Finished(101)));
    expect_recipe(matches!(after_cargo_step(Exercise, 17), Finished(17)));
    expect_recipe(matches!(after_cargo_step(Copy, 1), Finished(1)));
    expect_recipe(matches!(after_cargo_step(Finished(17), 0), Finished(17)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn binary_template_source_and_receipt() {
    use policy::template_build::{workflow_oid, bound_status, receipt_fields};
    let short = [65u8, 66u8, 67u8, 68u8];
    expect_recipe(!workflow_oid(&short));
    expect_recipe(bound_status(true) == 0);
    expect_recipe(bound_status(false) == 1);
    let row = receipt_fields("1", "archive", "file", "2", "3");
    expect_recipe(policy::same_text(row.id,"1") && policy::same_text(row.archive,"archive")
        && policy::same_text(row.file,"file") && policy::same_text(row.run,"2") && policy::same_text(row.attempt,"3"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn landing_readbacks_use_the_selected_revision_and_comparison_status() {
    use policy::template_plan::{LandingStep::*, landing_exit};
    let head = [97u8, 98];
    let base = [97u8, 97];
    let extra = [97u8, 98, 32];
    proof { assert(extra@.len() != head@.len()); }
    expect_recipe(landing_exit(Head, 41, &head, &head, &base) == 0);
    expect_recipe(landing_exit(Head, 0, &base, &head, &base) == 1);
    expect_recipe(landing_exit(Head, 0, &extra, &head, &base) == 1);
    expect_recipe(landing_exit(Parent, 36, &base, &head, &base) == 0);
    expect_recipe(landing_exit(Parent, 0, &head, &head, &base) == 1);
    expect_recipe(landing_exit(FirstParent, 40, &base, &head, &base) == 0);
    expect_recipe(landing_exit(FirstParent, 40, &head, &head, &base) == 1);
    expect_recipe(landing_exit(Ancestor, 37, &base, &head, &base) == 37);
    expect_recipe(landing_exit(New, 43, &head, &head, &base) == 43);
}

#[cfg(verus_keep_ghost)]
fn recovery_checks_the_original_merge_before_reading_history(sha: &[u8])
    requires sha.len() == 40, delivery::lower_hex(sha@),
{
    use policy::template_plan::{recovery_merge, recovery_row, recovery_target, run_locator};
    let ready = recovery_merge(Some(true), sha);
    let open = recovery_merge(Some(false), sha);
    let absent = recovery_merge(None, sha);
    let short = recovery_merge(Some(true), &[]);
    assert(ready && !open && !absent && !short);
    let path = Some("dynamic/github-code-scanning/codeql");
    let valid = recovery_row(path, Some("merge"), Some("success"), "merge");
    let foreign = recovery_row(None, Some("merge"), Some("success"), "merge");
    let stale = recovery_row(path, Some("other"), Some("success"), "merge");
    let failed = recovery_row(path, Some("merge"), Some("failure"), "merge");
    assert(valid && !foreign && !stale && !failed);
    let missing = run_locator(None, None);
    let partial = run_locator(Some(9), None);
    let pair = run_locator(Some(9), Some(2));
    assert(missing == Err("invalid id") && partial == Err("invalid run_attempt") && pair == Ok((9,2)));
    let same = recovery_target(Some(7), Some("merge"), 7, "merge");
    let other_pr = recovery_target(Some(8), Some("merge"), 7, "merge");
    let other_sha = recovery_target(Some(7), Some("other"), 7, "merge");
    let no_sha = recovery_target(Some(7), None, 7, "merge");
    assert(same == Ok(()) && other_pr == Err("selected landing differs from the requested PR"));
    assert(other_sha == other_pr && no_sha == other_pr);
}

#[cfg(verus_keep_ghost)]
fn recovery_keeps_exact_events_in_page_order_including_repeats() {
    use policy::template_plan::{history_prefix, recovery_history};
    let title = "CodeQL 4/2";
    let rows = [
        (Some(title), Some("workflow_run")),
        (Some("CodeQL 4/20"), Some("workflow_dispatch")),
        (Some(title), Some("push")),
        (Some(title), Some("workflow_dispatch")),
        (Some(title), Some("workflow_run")),
    ];
    let read = |i:usize| -> (row:(Option<&str>, Option<&str>))
        requires i < 5, ensures row == rows@[i as int],
    { rows[i] };
    let selected = recovery_history(5, title, read);
    proof {
        let seen = choose|seen:Seq<(Option<&str>, Option<&str>)>| seen.len() == 5
            && selected@ == #[trigger] history_prefix(seen, title)
            && forall|i:usize| i < 5 ==> read.ensures((i,), #[trigger] seen[i as int]);
        assert(seen =~= rows@) by {
            assert forall|j:int| 0 <= j < 5 implies seen[j] == rows@[j] by {
                assert(read.ensures((j as usize,), seen[j]));
            }
        }
        reveal_strlit("CodeQL 4/2"); reveal_strlit("CodeQL 4/20");
        reveal_strlit("push"); reveal_strlit("workflow_dispatch"); reveal_strlit("workflow_run");
        reveal_with_fuel(history_prefix, 6);
        assert(selected@ =~= seq![0usize,3usize,4usize]);
    }
}

#[cfg(verus_keep_ghost)]
fn recovery_query_encodes_spaces_plus_and_utf8_bytes_in_order() {
    use policy::template_plan::{query_text,query_value};
    let empty = query_value(&[]);
    let bytes = [32u8,43,195,169];
    let encoded = query_value(&bytes);
    proof {
        reveal_strlit("");
        reveal_strlit("+%2B%C3%A9");
        assert(bytes@ =~= seq![32u8,43,195,169]);
        reveal_with_fuel(query_text, 5);
        assert("+%2B%C3%A9"@ =~= seq!['+','%','2','B','%','C','3','%','A','9']);
    }
    assert(empty@ == ""@);
    assert(encoded@ == "+%2B%C3%A9"@);
}

#[cfg(verus_keep_ghost)]
fn recovery_stops_at_write_flush_or_send_and_propagates_the_receipt() {
    use policy::template_plan::dispatch_recovery;
    let write = |v:u8| -> (r:Result<u8,u8>) requires v==1, ensures r==Ok(2u8) { Ok(2) };
    let flush = |v:u8| -> (r:Result<(),u8>) requires v==2, ensures r==Ok(()) { Ok(()) };
    let failed_write = dispatch_recovery(1u8,
        |_:u8| -> (r:Result<u8,u8>) ensures r==Err(3u8) { Err(3) },
        |_:u8| -> (r:Result<(),u8>) requires false { Ok(()) },
        || -> (r:Result<u8,u8>) requires false { Ok(0) });
    let failed_flush = dispatch_recovery(1u8, write,
        |v:u8| -> (r:Result<(),u8>) requires v==2, ensures r==Err(4u8) { Err(4) },
        || -> (r:Result<u8,u8>) requires false { Ok(0) });
    let failed_send = dispatch_recovery(1u8, write, flush,
        || -> (r:Result<u8,u8>) ensures r==Err(5u8) { Err(5) });
    let receipt = dispatch_recovery(1u8, write, flush,
        || -> (r:Result<u8,u8>) ensures r==Ok(6u8) { Ok(6) });
    assert(failed_write == Err(3u8) && failed_flush == Err(4u8));
    assert(failed_send == Err(5u8) && receipt == Ok(6u8));
}

#[cfg(verus_keep_ghost)]
fn recovery_counts_every_match_and_returns_only_the_unique_index() {
    use policy::template_plan::{unique_recovery, recovery_count};
    let empty = unique_recovery(0, |_:usize| -> (ok:bool) ensures !ok { false });
    assert(empty == Err(0usize));
    let last = |i:usize| -> (ok:bool) ensures ok == (i == 2) { i == 2 };
    let only = unique_recovery(3, last);
    if let Err(n) = only {
        proof {
            let flags = choose|flags:Seq<bool>| flags.len() == 3 && #[trigger] recovery_count(flags) == n
                && forall|j:usize| j < 3 ==> last.ensures((j,), #[trigger] flags[j as int]);
            assert(flags[0] == false && flags[1] == false && flags[2] == true);
            reveal_with_fuel(recovery_count, 4);
            assert(recovery_count(flags) == 1);
        }
    }
    if let Ok(i) = only { assert(last.ensures((i,), true)); }
    assert(only == Ok(2usize));
    let all = |_:usize| -> (ok:bool) ensures ok { true };
    let many = unique_recovery(3, all);
    assert(!all.ensures((0usize,), false) && !all.ensures((1usize,), false));
    if let Err(n) = many {
        proof {
            let flags = choose|flags:Seq<bool>| flags.len() == 3 && #[trigger] recovery_count(flags) == n
                && forall|j:usize| j < 3 ==> all.ensures((j,), #[trigger] flags[j as int]);
            assert(flags[0] && flags[1] && flags[2]);
            reveal_with_fuel(recovery_count, 4);
            assert(recovery_count(flags) == 3);
        }
    }
    assert(many == Err(3usize));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn verified_recovery_selects_one_action_and_requires_protected_parent() {
    use policy::template_plan::{checkout_allowed, recovery_mode, Recovery, recovery_run, recovery_complete, recovery_source};
    expect_recipe(matches!(recovery_mode(false, 0), Recovery::Identify));
    expect_recipe(matches!(recovery_mode(true, 0), Recovery::Dispatch));
    expect_recipe(matches!(recovery_mode(true, 1), Recovery::Existing));
    expect_recipe(recovery_run(true, true, false) && recovery_run(true, false, true));
    expect_recipe(!recovery_run(true, false, false) && recovery_run(true, true, true));
    expect_recipe(!recovery_run(false, true, true));
    expect_recipe(!recovery_complete(1, 2) && recovery_complete(2, 2));
    expect_recipe(!recovery_source(true, false, true));
    expect_recipe(!checkout_allowed(true, true, false) && !checkout_allowed(true, false, true));
    expect_recipe(checkout_allowed(true, true, true));
}

#[cfg_attr(not(verus_keep_ghost), test)]

fn dependency_landing_command_preserves_the_two_workflow_entrypoints() {
    use policy::template_plan::landing_rejection;
    expect_recipe(landing_rejection("expected a CodeQL run ID and attempt") == 176);
    expect_recipe(landing_rejection("unexpected CodeQL run or attempt") == 29);
    expect_recipe(landing_rejection("pull request does not identify this merge") == 84);
    expect_recipe(landing_rejection("expected a workflow_run for --pr-check WORKFLOW_PATH") == 0);
    use policy::template_plan::{LandingInvocation, landing_invocation, empty_landing_message};
    expect_recipe(matches!(landing_invocation(0, "", "workflow_dispatch"), LandingInvocation::Codeql));
    expect_recipe(matches!(landing_invocation(2, "--pr-check", "workflow_run"), LandingInvocation::PullCheck));
    expect_recipe(matches!(landing_invocation(2, "--pr-check", "workflow_dispatch"), LandingInvocation::Invalid));
    expect_recipe(matches!(landing_invocation(1, "--codeql-only", "workflow_run"), LandingInvocation::Invalid));
    expect_recipe(policy::same_text(empty_landing_message(true),
        "No Actions-merged dependency pull request at this CodeQL commit"));
    expect_recipe(policy::same_text(empty_landing_message(false),
        "No Actions-merged dependency pull request for this event"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_plan_requires_an_eligible_landing_and_two_fixed_merge_parents() {
    use policy::template_plan::{actions_merged, competing_merge, landing_workflow, merge_allowed, merge_parent_matches};
    expect_recipe(merge_allowed(true, false, false, true, true));
    expect_recipe(!merge_allowed(true, true, false, true, true));
    expect_recipe(!merge_allowed(true, false, true, true, true));
    expect_recipe(!merge_allowed(true, false, false, false, true));
    expect_recipe(!merge_allowed(true, false, false, true, false));
    expect_recipe(!merge_allowed(false, false, false, true, true));
    expect_recipe(competing_merge(405) && competing_merge(409) && !competing_merge(403));
    expect_recipe(landing_workflow(true,true,true,true,true,true));
    expect_recipe(!landing_workflow(true,true,false,true,true,true));
    expect_recipe(!landing_workflow(true,true,true,true,true,false));
    expect_recipe(actions_merged(true,true));
    expect_recipe(!actions_merged(false,true));
    expect_recipe(!actions_merged(true,false));
    expect_recipe(!actions_merged(false,false));
    expect_recipe(merge_parent_matches(true,true,true,true,true));
    expect_recipe(!merge_parent_matches(true,true,true,true,false));
    expect_recipe(!merge_parent_matches(true,false,true,true,true));
    expect_recipe(!merge_parent_matches(false,true,true,true,true));
    expect_recipe(!merge_parent_matches(true,true,false,true,true));
    expect_recipe(!merge_parent_matches(true,true,true,false,true));
}

#[cfg(verus_keep_ghost)]
fn checked_pr_binds_the_workflow_branch_and_head(sha: &[u8], branch: &[u8])
    requires sha.len() == 40, delivery::lower_hex(sha@),
        policy::workflow_identity::segment(branch@, 0, "dependabot/".spec_bytes()),
{
    use policy::template_plan::{checked_pr_source, checked_pr_identity, checked_pr_number};
    let run = [Some("pull_request"), Some("check"), Some("completed"), Some("success"), Some("dependabot[bot]")];
    let valid = checked_pr_source(true, &run, "check", branch, sha);
    let other = checked_pr_source(true, &run, "other", branch, sha);
    let fork = checked_pr_source(false, &run, "check", branch, sha);
    assert(valid && !other && !fork);
    let row = [Some("dependabot[bot]"), Some("dev"), Some("owner/repo"), Some("owner/repo"),
        Some("dependabot/tool"), Some("head")];
    let matched = checked_pr_identity(&row, "owner/repo", "dependabot/tool", "head");
    let stale = checked_pr_identity(&row, "owner/repo", "dependabot/tool", "new");
    assert(matched && !stale);
    let none = checked_pr_number(&[]);
    let one = checked_pr_number(&[7]);
    let two = checked_pr_number(&[7,7]);
    assert(none.is_err() && one == Ok(7) && two.is_err());
}

#[cfg(verus_keep_ghost)]
fn a_missing_merge_grant_rejects_without_a_commit() {
    use policy::template_plan::merge_permission;
    let denied = merge_permission::<Option<String>>(None);
    let granted = merge_permission(Some(7u64));
    assert(denied == Err("the checked PR has not merged"));
    assert(granted == Ok(7u64));
}

#[cfg(verus_keep_ghost)]
fn checked_pr_respects_read_only_and_closed_before_write() {
    use policy::template_plan::{checked_pr_action, CheckedPr};
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof {
        reveal_strlit("MeRgE");
        assert(vstd::string::is_ascii("MeRgE"));
        assert(policy::template_plan::merge_word("MeRgE".spec_bytes()));
    }
    let who = Some("github-actions[bot]");
    let open = Some("open");
    let method = Some("MeRgE");
    let closed = checked_pr_action(Some(1), 1, true, Some(false), Some("closed"), false, None, None, None, None);
    let landed = checked_pr_action(Some(1), 1, true, Some(true), Some("closed"), false, None, None, None, None);
    let changed = checked_pr_action(Some(1), 1, false, Some(true), Some("closed"), false, None, None, None, None);
    assert(closed == Ok(CheckedPr::Ignore) && landed == Ok(CheckedPr::Read) && changed.is_err());
    let read = checked_pr_action(Some(1), 1, true, Some(false), open, false, None, None, who, method);
    let draft = checked_pr_action(Some(1), 1, true, Some(false), open, true, Some(true), None, who, method);
    let fork = checked_pr_action(Some(1), 1, true, Some(false), open, true, None, Some(true), who, method);
    let write = checked_pr_action(Some(1), 1, true, Some(false), open, true, None, None, who, method);
    assert(read == Err("the checked PR has not merged") && draft.is_err() && fork.is_err());
    assert(write == Ok(CheckedPr::Merge));
}

#[cfg(verus_keep_ghost)]
fn checked_pr_rechecks_after_a_single_write() {
    use policy::template_plan::checked_pr_readback;
    let raced = checked_pr_readback(Some(7),7,Some(true),true,None,Some("actual"));
    let confirmed = checked_pr_readback(Some(7),7,Some(true),true,Some("actual"),Some("actual"));
    let mismatch = checked_pr_readback(Some(7),7,Some(true),true,Some("other"),Some("actual"));
    let wrong_head = checked_pr_readback(Some(7),7,Some(true),false,Some("other"),Some("actual"));
    assert(raced.is_ok() && confirmed.is_ok());
    assert(mismatch == Err("protected merge and PR record disagree"));
    assert(wrong_head == Err("protected merge did not land the checked head; inspect and rerun this check"));
}

#[cfg(verus_keep_ghost)]
fn codeql_association_is_unique_even_for_a_late_match() {
    use policy::template_plan::unique_landing;
    let none = unique_landing(100, |_:usize| -> (ok:bool) ensures !ok { false });
    assert(none == Ok(None));
    let at_end = |i:usize| -> (ok:bool) ensures ok == (i == 100) { i == 100 };
    let last = unique_landing(101, at_end);
    assert(!at_end.ensures((100usize,), false));
    if let Ok(Some(k)) = last {
        assert(at_end.ensures((k,), true));
    }
    assert(last == Ok(Some(100usize)));
    let tail = |i:usize| -> (ok:bool) ensures ok == (i >= 99) { i >= 99 };
    let two = unique_landing(101, tail);
    assert(!tail.ensures((99usize,), false));
    assert(!tail.ensures((100usize,), false));
    assert(two matches Err(e) && e@ == "ambiguous landed dependency pull request"@);
}

#[cfg(verus_keep_ghost)]
fn attempt_read_preserves_the_first_error_and_the_original_value() {
    use policy::template_plan::read_checked_attempt;
    let failed = read_checked_attempt("repo", 771, 2, "different run or attempt",
        |repo: &str, run: u64, attempt: u64| -> (r: Result<(u8, Option<u64>, Option<u64>), String>)
            requires repo == "repo", run == 771, attempt == 2,
            ensures r matches Err(e) && e@ == "read failed"@
        { Err("read failed".to_string()) });
    assert(failed matches Err(e) && e@ == "read failed"@);
    let exact = read_checked_attempt("repo", 912, 3, "different run or attempt",
        |repo: &str, run: u64, attempt: u64| -> (r: Result<(u8, Option<u64>, Option<u64>), String>)
            requires repo == "repo", run == 912, attempt == 3,
            ensures r == Ok((7u8, Some(912u64), Some(3u64)))
        { Ok((7u8, Some(912), Some(3))) });
    assert(exact == Ok(7u8));
    let missing = read_checked_attempt("repo", 771, 2, "different run or attempt",
        |repo: &str, run: u64, attempt: u64| -> (r: Result<(u8, Option<u64>, Option<u64>), String>)
            requires repo == "repo", run == 771, attempt == 2,
            ensures r == Ok((7u8, None, Some(2u64)))
        { Ok((7u8, None, Some(2))) });
    assert(missing matches Err(e) && e@ == "different run or attempt"@);
    let changed = read_checked_attempt("repo", 2, 1, "unexpected CodeQL run or attempt",
        |repo: &str, run: u64, attempt: u64| -> (r: Result<(u8, Option<u64>, Option<u64>), String>)
            requires repo == "repo", run == 2, attempt == 1,
            ensures r == Ok((7u8, Some(2u64), Some(3u64)))
        { Ok((7u8, Some(2), Some(3))) });
    assert(changed matches Err(e) && e@ == "unexpected CodeQL run or attempt"@);
}

#[cfg(verus_keep_ghost)]
fn codeql_run_and_pr_detail_keep_the_same_landing(sha: &[u8])
    requires sha.len() == 40 && delivery::lower_hex(sha@),
{
    use policy::template_plan::{codeql_source, dependency_landing, merge_detail, requested_attempt};
    let run = [Some("dynamic/github-code-scanning/codeql"),Some("dynamic"),Some("dev"),
        Some("completed"),Some("success")];
    let same = requested_attempt(Some(2),Some(1),2,1,"wrong");
    let changed = requested_attempt(Some(3),Some(1),2,1,"wrong");
    let absent = requested_attempt(Some(2),None,2,1,"wrong");
    assert(same == Ok(()) && changed == Err("wrong") && absent == Err("wrong"));
    let accepted = codeql_source(true,&run,sha);
    let foreign = codeql_source(false,&run,sha);
    assert(accepted && !foreign);
    let fields = [Some("commit"),Some("repo"),Some("dev"),Some("dependabot[bot]"),Some("time")];
    let landed = dependency_landing(&fields,"repo","commit");
    assert(landed);
    let actor = Some("github-actions[bot]");
    let both = merge_detail(Some(7),7,Some(true),landed,actor,actor);
    let manual = merge_detail(Some(7),7,Some(true),landed,actor,None);
    let stale = merge_detail(Some(8),7,Some(true),landed,None,None);
    let missing = merge_detail(Some(7),7,None,landed,actor,actor);
    assert(both == Ok(true) && manual == Ok(false) && stale.is_err() && missing.is_err());
}

#[cfg(verus_keep_ghost)]
fn codeql_result_keeps_git_parent_order(base: &str, head: &str)
    requires base@ != head@, base.spec_bytes().len() == 40, head.spec_bytes().len() == 40,
        delivery::lower_hex(base.spec_bytes()), delivery::lower_hex(head.spec_bytes()),
{
    use policy::template_plan::bound_parents;
    let valid = bound_parents(&[base,head],Some("merge"),"merge",Some("repo"),"repo",Some(head));
    assert(valid == Ok((base,head)));
    let reversed = bound_parents(&[head,base],Some("merge"),"merge",Some("repo"),"repo",Some(head));
    assert(reversed.is_err());
}



#[cfg_attr(not(verus_keep_ghost), test)]
fn only_a_public_sibling_preview_for_the_same_source_recovers_a_landing() {
    use policy::template_publish::{Existing, landing_preview, next_page};
    expect_recipe(landing_preview(true, true, true, true, true) matches Existing::Verify);
    expect_recipe(landing_preview(true, true, true, true, false) matches Existing::Unfinished);
    expect_recipe(landing_preview(false, true, true, true, false) matches Existing::Unrelated);
    expect_recipe(landing_preview(true, false, true, true, true) matches Existing::Unrelated);
    expect_recipe(landing_preview(true, true, false, true, true) matches Existing::Unrelated);
    expect_recipe(landing_preview(true, true, true, false, true) matches Existing::Unrelated);
    use policy::template_publish::{response_action, HttpReply};
    expect_recipe(response_action(201, true, true) matches HttpReply::Read);
    expect_recipe(response_action(404, false, true) matches HttpReply::Missing);
    expect_recipe(response_action(404, false, false) matches HttpReply::Error);
    expect_recipe(response_action(403, false, true) matches HttpReply::Error);
    expect_recipe(response_action(200, false, false) matches HttpReply::Error);
    expect_recipe(!next_page(99));
    expect_recipe(next_page(100));
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn component_refresh_requires_the_existing_component_set_and_digests() {
    use policy::component_pin::workflow_source;
    expect_recipe(workflow_source(false,false));
    expect_recipe(workflow_source(true,true));
    expect_recipe(!workflow_source(true,false));

    use policy::component_pin::{select_update, platform_status, Update, PlatformStatus};
    expect_recipe(select_update(false, false, false, false) matches Update::Publish);
    expect_recipe(select_update(true, false, false, false) matches Update::Retain);
    expect_recipe(select_update(true, true, false, true) matches Update::ChangedComponentSet);
    expect_recipe(select_update(true, true, true, true) matches Update::CompareAction);
    expect_recipe(select_update(true, true, true, false) matches Update::Publish);
    expect_recipe(platform_status(false, false, true) matches PlatformStatus::Missing);
    expect_recipe(platform_status(true, true, false) matches PlatformStatus::Changed);
    expect_recipe(platform_status(true, false, false) matches PlatformStatus::Accept);
    expect_recipe(platform_status(true, true, true) matches PlatformStatus::Accept);
}

#[cfg(verus_keep_ghost)]
fn history_final_source_never_reads<H: policy::source_history::History>(stream: &mut H)
    requires old(stream).pending() == set!["tip"@],
{
    use policy::source_history::{continued, remaining, scan, Event};
    let rows = ["tip"];
    let ghost pending = stream.pending();
    let ghost before = stream.trace();
    let result = scan(stream, &rows);
    assert(pending.contains("tip"@));
    assert(remaining(pending, rows@, 0) == pending);
    assert(continued(pending, rows@, before, 0) == before);
    assert(set!["tip"@].remove("tip"@) =~= Set::<Seq<char>>::empty());
    match result {
        Ok(done) => {
            assert(!done);
            assert(stream.trace() =~= before.push(Event::Line("tip"@, Ok(()))));
        }
        Err(e) => assert(stream.trace() == before.push(Event::Line("tip"@, Err(e)))),
    }
}

#[cfg(verus_keep_ghost)]
fn history_boundary_choices() {
    use policy::source_history::next_page;
    let chain = ["tip", "first"];
    let related = ["side", "first"];
    let side = ["side", "tip"];
    let missing = next_page(128, &chain, Ok(None));
    let done = next_page(128, &chain, Ok(Some(&side)));
    let deeper = next_page(128, &chain, Ok(Some(&related)));
    let empty = next_page(128, &[], Ok(Some(&side)));
    let failure = next_page(128, &chain, Err("unreadable".to_string()));
    let overflow = next_page(u64::MAX, &chain, Ok(Some(&related)));
    assert(missing == Ok(None) && done == Ok(None) && deeper == Ok(Some(256)));
    assert(empty is Err && empty->Err_0@ == "empty first-parent history"@);
    assert(failure is Err && failure->Err_0@ == "unreadable"@);
    assert(overflow is Err && overflow->Err_0@ == "git history depth overflow"@);
}

#[cfg(verus_keep_ghost)]
fn history_only_unmatched_sources<H: policy::source_history::History>(stream: &mut H)
    requires !old(stream).pending().contains("tip"@), old(stream).pending().contains("other"@),
{
    let ghost before = stream.trace();
    let scan = policy::source_history::scan(stream, &["tip"]);
    reveal_with_fuel(policy::source_history::continued, 2);
    reveal_with_fuel(policy::source_history::remaining, 2);
    assert(scan == Ok(true));
    assert(stream.trace() == before);
    assert(stream.pending().contains("other"@));
}

#[test]
fn exact_tag_claims_require_the_advertised_object() {
    use policy::source_history::{source_tag, SourceTag};
    let oid = "0123456789abcdef0123456789abcdef01234567";
    expect_recipe(source_tag(oid, oid, false) matches SourceTag::Match);
    expect_recipe(source_tag(oid, oid, true) matches SourceTag::Mismatch);
    expect_recipe(source_tag(oid, "different", false) matches SourceTag::Mismatch);
    expect_recipe(source_tag("unrelated", oid, false) matches SourceTag::Other);
}

#[cfg(verus_keep_ghost)]
fn local_parent_failure_precedes_the_final_directory() {
    let result = policy::local::claim_output(
        Err::<(),u8>(9),
        || -> (s: Result<(), u8>) requires false { Ok(()) },
    );
    assert(result == Err::<(), u8>(9));
}

#[cfg(verus_keep_ghost)]
fn local_output_keeps_the_exclusive_directory_result<E>(leaf: Result<(), E>) {
    let result = policy::local::claim_output(
        Ok::<(),E>(()),
        || -> (s: Result<(), E>) ensures s == leaf { leaf },
    );
    assert(result == leaf);
}

#[cfg(verus_keep_ghost)]
fn frames_interleave_without_replaying_a_prefix() {
    use policy::observed::{Event, forwarded, original};
    let ghost rows = seq![(true, seq![91u8,49]), (false, seq![97u8]),
        (true, seq![50u8,93]), (false, seq![98u8]), (true, Seq::<u8>::empty())];
    reveal_with_fuel(original, 6);
    assert(original(rows, true) =~= seq![91u8,49,50,93]);
    assert(original(rows, false) =~= seq![97u8,98]);
    reveal_with_fuel(forwarded, 6);
    let ghost log = forwarded::<u8>(Seq::empty(), rows);
    assert(log.len() == 15);
    assert(log[2] == Event::Forward(true, seq![91u8,49], None));
    assert(log[5] == Event::Forward(false, seq![97u8], None));
    assert(log[8] == Event::Forward(true, seq![50u8,93], None));
    assert(log[11] == Event::Forward(false, seq![98u8], None));
    assert(log[14] == Event::Forward(true, Seq::empty(), None));
}

#[cfg(verus_keep_ghost)]
fn frames_release_only_a_matching_terminal<W: policy::observed::Wire<u8>>(wire: &mut W, limit: usize) {
    use policy::observed::{Event, receive_frames};
    let result = receive_frames::<u8,W>(wire, limit);
    if let Ok((id, out, err)) = result {
        assert(out.len() <= limit && err.len() <= limit);
        assert(W::matches_record(id, out@, err@));
        assert(wire.trace().len() > 0);
        assert(wire.trace().last() matches Event::End(n, reply)
            && n <= 2097152 && reply == Ok((id, out.len(), err.len(), 0usize)));
    }
}

#[cfg(verus_keep_ghost)]
fn output_evidence_requires_both_streams() {
    use policy::observed::{terminal, Terminal};
    let trailing = terminal(1, 2, 3, 2, 3, || -> (x: bool) requires false { true });
    let size = terminal(0, 2, 3, 2, 0, || -> (x: bool) requires false { true });
    let bad = terminal(0, 2, 3, 2, 3, || -> (x: bool) ensures !x { false });
    let ok = terminal(0, 2, 3, 2, 3, || -> (x: bool) ensures x { true });
    assert(trailing is Trailing && size is Mismatch && bad is Mismatch && ok is Complete);
    let mut file = Some(1u8);
    let mut sink = Some(2u8);
    let failure = policy::process::write_streams(&mut file, &mut sink,
        |f: u8| -> (r: Result<u8, u8>) ensures r == Err(7u8) { Err(7u8) },
        |s: u8| -> (r: Result<u8, u8>) ensures r == Ok(s) { Ok(s) });
    assert(file.is_none() && sink == Some(2u8) && failure == (Some(7u8), None));
    let second = policy::process::write_streams(&mut file, &mut sink,
        |f: u8| -> (r: Result<u8, u8>) requires false { Ok(f) },
        |s: u8| -> (r: Result<u8, u8>) ensures r == Err(9u8) { Err(9u8) });
    assert(file.is_none() && sink.is_none() && second == (None, Some(9u8)));
}

#[cfg(verus_keep_ghost)]
fn only_git_regular_files_are_admitted(line: &[u8]) {
    let expected = [97u8,98];
    let actual = policy::committed::tree_line(&expected, &[97u8,98,10]);
    let wrong = policy::committed::tree_line(&expected, &[97u8,99,10]);
    let extra = policy::committed::tree_line(&expected, &[97u8,98,10,10]);
    assert(actual && !wrong && !extra);
    let absent = policy::files::check_component::<u8>(Ok(None));
    let link = policy::files::check_component::<u8>(Ok(Some(true)));
    let io = policy::files::check_component::<u8>(Err(5));
    assert(absent.is_ok() && link == Err(policy::files::PathIssue::Symlink)
        && io == Err(policy::files::PathIssue::Metadata(5u8)));
    let accepted = policy::committed::regular_blob_mode(line);
    let plain = [49u8, 48u8, 48u8, 54u8, 52u8, 52u8, 10u8];
    let executable = [49u8, 48u8, 48u8, 55u8, 53u8, 53u8, 10u8];
    assert(plain@ =~= seq![49u8, 48, 48, 54, 52, 52, 10]);
    assert(executable@ =~= seq![49u8, 48, 48, 55, 53, 53, 10]);
    assert(accepted == (line@ == plain@ || line@ == executable@));
}

#[cfg(verus_keep_ghost)]
fn publication_stops_at_the_first_error_and_uses_the_second_walk(fault:u8, existing:bool)
    requires fault <= 6,
{
    use policy::files::prepare_target;
    let result = prepare_target(1u8,"bin/tool",
        |root:u8, name:&str| -> (r:Result<u8,String>)
            requires root == 1, name == "bin/tool",
            ensures if fault == 0 { r matches Err(e) && e@ == "link"@ } else { r == Ok(2u8) }
        { if fault == 0 { Err("link".to_string()) } else { Ok(2u8) } },
        |p:&u8| -> (r:Result<Option<bool>,String>)
            requires fault > 0, *p == 2,
            ensures if fault == 1 { r matches Err(e) && e@ == "stat"@ }
                else if fault == 2 { r == Ok(Some(false)) }
                else if existing { r == Ok(Some(true)) } else { r == Ok(None) }
        {
            if fault == 1 { Err("stat".to_string()) }
            else if fault == 2 { Ok(Some(false)) }
            else if existing { Ok(Some(true)) } else { Ok(None) }
        },
        |p:u8| -> (e:String) requires fault == 2, p == 2, ensures e@ == "directory"@
            { "directory".to_string() },
        |p:u8| -> (r:Option<u8>) requires fault > 2, p == 2,
            ensures r == (if fault == 3 { None } else { Some(3u8) })
            { if fault == 3 { None } else { Some(3u8) } },
        |dir:u8| -> (r:Result<(),String>) requires fault > 3, dir == 3,
            ensures if fault == 4 { r matches Err(e) && e@ == "mkdir"@ } else { r == Ok(()) }
            { if fault == 4 { Err("mkdir".to_string()) } else { Ok(()) } },
        |root:u8, name:&str| -> (r:Result<u8,String>)
            requires fault > 4, root == 1, name == "bin/tool",
            ensures if fault == 5 { r matches Err(e) && e@ == "changed"@ } else { r == Ok(4u8) }
            { if fault == 5 { Err("changed".to_string()) } else { Ok(4u8) } });
    match fault {
        0 => assert(result matches Err(e) && e@ == "link"@),
        1 => assert(result matches Err(e) && e@ == "stat"@),
        2 => assert(result matches Err(e) && e@ == "directory"@),
        3 => assert(result matches Err(e) && e@ == "missing publication parent"@),
        4 => assert(result matches Err(e) && e@ == "mkdir"@),
        5 => assert(result matches Err(e) && e@ == "changed"@),
        _ => assert(result == Ok(4u8)),
    }
}

#[cfg(verus_keep_ghost)]
fn capture_errors_preserve_the_reader_count_and_only_report_complete_paths(
    path: String, first: String, second: String, len: usize,
) {
    use policy::process::{retained_path, record_writes};
    let mut failures = Vec::new();
    let count = record_writes(&mut failures, len, Some(first), Some(second));
    let empty = record_writes(&mut failures, 0, None, None);
    assert(count == len && empty == 0 && failures@ =~= seq![first, second]);
    let incomplete = retained_path("partial".to_string(), true, false);
    let no_file = retained_path("lost".to_string(), false, true);
    let complete = retained_path(path, true, true);
    assert(incomplete.is_none() && no_file.is_none() && complete == Some(path));
}

#[cfg(verus_keep_ghost)]
fn unknown_asset_stops_before_decoding_its_staging_rows(rows: &[u8]) {
    let bindings = policy::staging::select_bindings(false, rows,
        |_:&u8| -> (r:Result<Option<u8>,String>) requires false { Ok(None) });
    assert(bindings matches Err(e) && e@ == "E_RELEASE_STAGING: unknown selected release asset"@);
}

#[cfg(verus_keep_ghost)]
fn packing_observation_stops_before_reopen() {
    use policy::transport::{reopen_source,ExecutableIdentity};
    let result = reopen_source(7u8,"tool",
        |p:u8, name:&str| -> (r:Result<ExecutableIdentity,String>)
            requires p == 7, name@ == "tool"@,
            ensures r matches Err(e) && e@ == "observe"@
            { Err("observe".to_string()) },
        |_:u8,_:&str| -> (r:Result<(u8,bool,u64,u32),String>)
            requires false
            { Err(String::new()) });
    assert(result matches Err(e) && e@ == "observe"@);
}

#[cfg(verus_keep_ghost)]
fn reopened_metadata_precedes_any_archive_collision(fault:u8)
    requires fault <= 4,
{
    use policy::transport::{reopen_source,write_archive,ExecutableIdentity};
    let raw = if fault == 3 { 0o100644u32 } else { 0o100755u32 };
    assert(0o100644u32 & 4095u32 != 493u32) by(bit_vector);
    assert(0o100755u32 & 4095u32 == 493u32) by(bit_vector);
    let checked = reopen_source(8u8,"tool",
        |p:u8, name:&str| -> (r:Result<ExecutableIdentity,String>)
            requires p == 8, name@ == "tool"@,
            ensures r matches Ok(id) && id.sha256@ == "source"@ && id.size == 9 && id.mode == 493
            { Ok(ExecutableIdentity {sha256:"source".to_string(),size:9,mode:493}) },
        |p:u8, name:&str| -> (r:Result<(u8,bool,u64,u32),String>)
            requires p == 8, name@ == "tool"@,
            ensures if fault == 0 { r matches Err(e) && e@ == "open"@ }
                else { r == Ok((4,fault != 1,if fault == 2 { 8 } else { 9 },raw)) }
            { if fault == 0 { Err("open".to_string()) }
                else { Ok((4,fault != 1,if fault == 2 { 8 } else { 9 },raw)) } });
    if fault == 4 {
        assert(checked matches Ok((f,id)) && f == 4 && id.size == 9 && id.mode == 493 && id.sha256@ == "source"@);
    }
    let result = write_archive(3u8, checked,
        |p:u8,exclusive:bool| -> (r:Result<u8,String>)
            requires fault == 4, p == 3, exclusive,
            ensures r matches Err(e) && e@ == "occupied"@
            { Err("occupied".to_string()) },
        |_:&u8,_:&u8,_:&str,_:u64,_:u32| -> (r:Result<(),String>) requires false { Ok(()) },
        |_:u8| -> (r:Result<(),String>) requires false { Ok(()) },
        |_:u8| -> (r:Result<(String,u64),String>) requires false { Err(String::new()) });
    if fault == 0 {
        assert(result matches Err(e) && e@ == "open"@);
    } else if fault == 4 {
        assert(result matches Err(e) && e@ == "occupied"@);
    } else {
        assert(result matches Err(e) && e@ == "E_RELEASE_TRANSPORT: source metadata changed before archiving"@);
    }
}

#[cfg(verus_keep_ghost)]
fn archive_receipt_requires_the_finished_output(fault:u8) {
    use policy::transport::{write_archive,ExecutableIdentity};
    let id = ExecutableIdentity {sha256:"source".to_string(),size:7,mode:489};
    let result = write_archive(6u8,Ok((9u8,id)),
        |p:u8,exclusive:bool| -> (r:Result<u8,String>)
            requires p == 6, exclusive,
            ensures r == Ok(3)
            { Ok(3) },
        |file:&u8,input:&u8,name:&str,size:u64,mode:u32| -> (r:Result<(),String>)
            requires *file == 3, *input == 9, name@ == "executable"@, size == 7, mode == 489,
            ensures if fault == 0 { r matches Err(e) && e@ == "archive"@ } else { r == Ok(()) }
            { if fault == 0 { Err("archive".to_string()) } else { Ok(()) } },
        |file:u8| -> (r:Result<(),String>)
            requires fault != 0, file == 3,
            ensures if fault == 1 { r matches Err(e) && e@ == "flush"@ } else { r == Ok(()) }
            { if fault == 1 { Err("flush".to_string()) } else { Ok(()) } },
        |path:u8| -> (r:Result<(String,u64),String>)
            requires fault > 1, path == 6,
            ensures if fault == 2 { r matches Err(e) && e@ == "digest"@ }
                else { r matches Ok(a) && a.0@ == "tar"@ && a.1 == 2048 }
            { if fault == 2 { Err("digest".to_string()) } else { Ok(("tar".to_string(),2048)) } });
    match fault {
        0 => assert(result matches Err(e) && e@ == "archive"@),
        1 => assert(result matches Err(e) && e@ == "flush"@),
        2 => assert(result matches Err(e) && e@ == "digest"@),
        _ => assert(result matches Ok(p) && p.executable == id
            && p.archive.sha256@ == "tar"@ && p.archive.size == 2048),
    }
}

#[cfg(verus_keep_ghost)]
fn archive_gates_stop_before_the_first_forbidden_read(id:&policy::transport::ExecutableIdentity,
    link:bool, corrupt:bool)
{
    use policy::transport::{check_archive,ArchiveIdentity,ExecutableIdentity};
    proof { reveal_strlit("original"); reveal_strlit("changed"); }
    let declared = ArchiveIdentity { sha256:"original".to_string(),size:2048 };
    let result = check_archive(7u8,Ok(!link),&declared,id,
        |p:u8| -> (r:Result<(String,u64),String>)
            requires !link, p == 7,
            ensures r matches Ok(a) && if corrupt { a.0@ == "changed"@ && a.1 == 2048 }
                    else { a.0@ == "original"@ && a.1 == 2047 }
            { if corrupt { Ok(("changed".to_string(),2048)) } else { Ok(("original".to_string(),2047)) } },
        |_:u8,_:&ExecutableIdentity| -> (r:Result<(String,u64,u32),String>) requires false
            { Err(String::new()) });
    if link {
        assert(result matches Err(e) && e@ == "E_RELEASE_TRANSPORT: archive is not a regular file"@);
    } else {
        assert(result matches Err(e) && e@ == "E_RELEASE_TRANSPORT: selected executable archive mismatch"@);
    }
}

#[cfg(verus_keep_ghost)]
fn accepted_archive_binds_the_reader_and_its_result(id:&policy::transport::ExecutableIdentity,
    unreadable:bool, bad_member:bool)
{
    use policy::transport::{check_archive,ArchiveIdentity,ExecutableIdentity};
    let declared = ArchiveIdentity { sha256:"tar".to_string(),size:2048 };
    let result = check_archive(7u8,Ok(true),&declared,id,
        |p:u8| -> (r:Result<(String,u64),String>)
            requires p == 7,
            ensures if unreadable { r matches Err(e) && e@ == "read"@ }
                else { r matches Ok(a) && a.0@ == "tar"@ && a.1 == 2048 }
            { if unreadable { Err("read".to_string()) } else { Ok(("tar".to_string(),2048)) } },
        |p:u8,expected:&ExecutableIdentity| -> (r:Result<(String,u64,u32),String>)
            requires !unreadable, p == 7, expected == id,
            ensures if bad_member { r matches Err(e) && e@ == "member"@ }
                else { r matches Ok(b) && b.0@ == "bytes"@ && b.1 == 7 && b.2 == 489 }
            { if bad_member { Err("member".to_string()) } else { Ok(("bytes".to_string(),7,489)) } });
    if unreadable {
        assert(result matches Err(e) && e@ == "read"@);
    } else if bad_member {
        assert(result matches Err(e) && e@ == "member"@);
    } else {
        assert(result matches Ok(b) && b.sha256@ == "bytes"@ && b.size == 7 && b.mode == 489);
    }
}

#[cfg(verus_keep_ghost)]
fn member_copy_keeps_the_header_mode_and_stream_failure(invalid:bool, failed:bool, mode:u32) {
    use policy::transport::copy_admitted;
    let result = copy_admitted(5u8,if invalid { Err("header".to_string()) } else { Ok(()) },mode,
        |entry:u8| -> (r:Result<(String,u64),String>)
            requires !invalid, entry == 5,
            ensures if failed { r matches Err(e) && e@ == "stream"@ }
                else { r matches Ok(b) && b.0@ == "sha"@ && b.1 == 9 }
            { if failed { Err("stream".to_string()) } else { Ok(("sha".to_string(),9)) } });
    if invalid {
        assert(result matches Err(e) && e@ == "header"@);
    } else if failed {
        assert(result matches Err(e) && e@ == "stream"@);
    } else {
        assert(result matches Ok(b) && b.0@ == "sha"@ && b.1 == 9 && b.2 == mode);
    }
}

#[cfg(verus_keep_ghost)]
fn temporary_failures_do_not_reach_the_target(fault:u8)
    requires fault <= 4,
{
    use policy::transport::{finish_import,ExecutableIdentity};
    assert(493u32 & 4095u32 != 489u32) by(bit_vector);
    let id = ExecutableIdentity {sha256:"file".to_string(),size:7,mode:489};
    let expected = ExecutableIdentity {sha256:"file".to_string(),size:7,mode:489};
    let result = finish_import(if fault == 0 { Err("tar".to_string()) } else { Ok(id) },
        &expected,3u8,4u8,"out/tool",
        |t:&u8| -> (r:Result<(),String>) requires fault > 0, *t == 3,
            ensures if fault == 1 { r matches Err(e) && e@ == "flush"@ } else { r == Ok(()) }
            { if fault == 1 { Err("flush".to_string()) } else { Ok(()) } },
        |t:&u8,m:u32| -> (r:Result<(),String>) requires fault > 1, *t == 3, m == 489,
            ensures if fault == 2 { r matches Err(e) && e@ == "set"@ } else { r == Ok(()) }
            { if fault == 2 { Err("set".to_string()) } else { Ok(()) } },
        |t:&u8| -> (r:Result<u32,String>) requires fault > 2, *t == 3,
            ensures if fault == 3 { r matches Err(e) && e@ == "stat"@ } else { r == Ok(493u32) }
            { if fault == 3 { Err("stat".to_string()) } else { Ok(493u32) } },
        |_:&str| -> (r:Result<(),String>) requires false { Ok(()) },
        |_:u8,_:u8| -> (r:Result<(),String>) requires false { Ok(()) });
    match fault {
        0 => assert(result matches Err(e) && e@ == "tar"@),
        1 => assert(result matches Err(e) && e@ == "flush"@),
        2 => assert(result matches Err(e) && e@ == "set"@),
        3 => assert(result matches Err(e) && e@ == "stat"@),
        _ => assert(result matches Err(e) && e@ == "E_RELEASE_TRANSPORT: transported executable identity mismatch"@),
    }
}

#[cfg(verus_keep_ghost)]
fn install_requires_readback_then_the_registered_path(changed:bool, persist_error:bool) {
    use policy::transport::{finish_import,ExecutableIdentity};
    assert(0o100751u32 & 4095u32 == 489u32) by(bit_vector);
    let id = ExecutableIdentity {sha256:"file".to_string(),size:7,mode:489};
    let expected = ExecutableIdentity {sha256:"file".to_string(),size:7,mode:489};
    let result = finish_import(Ok(id),&expected,3u8,4u8,"out/tool",
        |t:&u8| -> (r:Result<(),String>) requires *t == 3, ensures r == Ok(()) { Ok(()) },
        |t:&u8,m:u32| -> (r:Result<(),String>) requires *t == 3, m == 489, ensures r == Ok(()) { Ok(()) },
        |t:&u8| -> (r:Result<u32,String>) requires *t == 3, ensures r == Ok(0o100751u32) { Ok(0o100751u32) },
        |p:&str| -> (r:Result<(),String>) requires p == "out/tool",
            ensures if changed { r matches Err(e) && e@ == "path"@ } else { r == Ok(()) }
            { if changed { Err("path".to_string()) } else { Ok(()) } },
        |file:u8,dest:u8| -> (r:Result<(),String>) requires !changed, file == 3, dest == 4,
            ensures if persist_error { r matches Err(e) && e@ == "persist"@ } else { r == Ok(()) }
            { if persist_error { Err("persist".to_string()) } else { Ok(()) } });
    if changed {
        assert(result matches Err(e) && e@ == "path"@);
    } else if persist_error {
        assert(result matches Err(e) && e@ == "persist"@);
    } else {
        assert(result == Ok(id));
    }
}

#[cfg(verus_keep_ghost)]
fn failed_member_preserves_the_first_error() {
    use policy::transport::single_member;
    let absent = single_member(None,
        |_:u8| -> (r:Result<(String,u64,u32),String>) requires false { Err(String::new()) },
        || -> (r:Result<bool,String>) requires false { Ok(true) },
        "a", 1, 73);
    assert(absent matches Err(e) && e@ == "E_RELEASE_TRANSPORT: missing executable entry"@);
    let failed = single_member(Some(Ok(2u8)),
        |entry:u8| -> (r:Result<(String,u64,u32),String>)
            requires entry==2, ensures r matches Err(e) && e@ == "copy"@ { Err("copy".to_string()) },
        || -> (r:Result<bool,String>) requires false { Ok(true) },
        "a", 1, 73);
    assert(failed matches Err(e) && e@ == "copy"@);
    let trailing = single_member(Some(Ok(1u8)),
        |_:u8| -> (r:Result<(String,u64,u32),String>) ensures r.is_ok()
            { Ok(("b".to_string(),2,73)) },
        || -> (r:Result<bool,String>) ensures r matches Err(e) && e@ == "tail"@ { Err("tail".to_string()) },
        "a", 1, 73);
    assert(trailing matches Err(e) && e@ == "tail"@);
}

#[cfg(verus_keep_ghost)]
fn archive_end_preserves_the_error_or_reports_the_member<T, E>(member: T, failure: E) {
    let complete = policy::transport::archive_finished::<T, E>(None);
    let extra = policy::transport::archive_finished::<T, E>(Some(Ok(member)));
    let broken = policy::transport::archive_finished::<T, E>(Some(Err(failure)));
    assert(complete == Result::<bool, E>::Ok(true));
    assert(extra == Result::<bool, E>::Ok(false));
    assert(broken == Result::<bool, E>::Err(failure));
}


#[cfg(verus_keep_ghost)]
fn bootstrap_replies_keep_original_errors_and_only_decode_complete_output() {
    use policy::bootstrap::{report_reply, ReportReply};
    let success = report_reply(None, 0, vec![91u8, 93u8], vec![10u8], true, true);
    assert(match success { ReportReply::Decode(bytes) => bytes@ == seq![91u8, 93u8], _ => false });
    let stdout_missing = report_reply(None, 0, vec![91u8, 93u8], vec![], false, true);
    assert(stdout_missing is Incomplete);
    let stderr_missing = report_reply(None, 0, vec![91u8, 93u8], vec![], true, false);
    assert(stderr_missing is Incomplete);
    let child_error = report_reply(None, 17, vec![], vec![9u8], false, false);
    assert(match child_error { ReportReply::Unsuccessful(n, bytes) => n == 17 && bytes@ == seq![9u8], _ => false });
    let observer_error = report_reply(Some(String::new()), 17, vec![], vec![], false, false);
    assert(match observer_error { ReportReply::ObservationFailure(msg) => msg@.len() == 0, _ => false });
}

#[cfg(verus_keep_ghost)]
fn stream_boundaries_select_the_captured_stream(limit: usize, out: &str, err: &str)
    requires out@ != err@,
{
    use policy::observed::stream_digests;
    expect_recipe(stream_digests(out, err, out, err));
    expect_recipe(!stream_digests(out, err, err, out));
    expect_recipe(!stream_digests(out, err, out, out));
    use policy::observed::{frame, Frame};
    let stdout = frame(79, limit, 0, limit, limit);
    let stderr = frame(69, limit, limit, 0, limit);
    let stdout_over = frame(79, 1, limit, 0, limit);
    let stderr_over = frame(69, 1, 0, limit, limit);
    let empty = frame(79, 0, limit, limit, limit);
    let terminal = frame(84, 2097152, limit, limit, limit);
    let too_large = frame(84, 2097153, 0, 0, limit);
    let unknown = frame(1, 0, 0, 0, limit);
    assert(stdout is Stdout && stderr is Stderr && empty is Stdout);
    assert(stdout_over is OutputLimit && stderr_over is OutputLimit);
    assert(terminal is Terminal && too_large is TerminalLimit && unknown is Unknown);
}

#[cfg(verus_keep_ghost)]
fn receipt_clock_rejects_overflow_and_preserves_the_original_error() {
    use policy::execution::receipt_timestamp;
    let zero = receipt_timestamp(Ok(0));
    let last = receipt_timestamp(Ok(18446744073709551615u128));
    let overflow = receipt_timestamp(Ok(18446744073709551616u128));
    let clock = receipt_timestamp(Err("before epoch".to_string()));
    assert(zero == Ok(0) && last == Ok(u64::MAX));
    assert(overflow matches Err(e)
        && e@ == "E_RELEASE_EXECUTION: out of range integral type conversion attempted"@);
    assert(clock matches Err(e) && e@ == "before epoch"@);
}

#[cfg(verus_keep_ghost)]
fn receipt_stream_status_distinguishes_retention_from_incomplete_capture() {
    use policy::process::stream_status;
    let saved = stream_status(true, true);
    let lost = stream_status(true, false);
    let short = stream_status(false, false);
    let short_with_path = stream_status(false, true);
    assert(saved == None && lost == Some("unavailable"));
    assert(short == Some("incomplete") && short_with_path == Some("incomplete"));
}

#[cfg(verus_keep_ghost)]
fn stream_receipt_keeps_the_original_payload_and_failure_order(
    path:String, first:String, second:String, bytes:Vec<u8>,
) {
    use policy::process::{CapturedStream,StreamPayload};
    let ghost original = bytes@;
    let ghost expected_path = path@;
    let ghost ordered = seq![first,second];
    let failures = vec![first,second];
    assert(failures@ =~= ordered);
    let mut stream = CapturedStream { bytes, path:None, failures, complete:true };
    let (data,status,payload) = stream.receipt_parts();
    assert(data@ == original && status == Some("unavailable"));
    assert(payload matches StreamPayload::Inline(errors) && errors@ == ordered);
    stream.complete = false;
    let (data,status,payload) = stream.receipt_parts();
    assert(data@ == original && status == Some("incomplete"));
    assert(payload matches StreamPayload::Inline(errors) && errors@ == ordered);
    // Public values can carry a path even when capture is incomplete.
    stream.path = Some(path);
    let (data,status,payload) = stream.receipt_parts();
    assert(data@ == original && status == Some("incomplete"));
    assert(payload matches StreamPayload::Path(name) && name@ == expected_path);
    stream.complete = true;
    let (data,status,payload) = stream.receipt_parts();
    assert(data@ == original && status == None);
    assert(payload matches StreamPayload::Path(name) && name@ == expected_path);
}

#[cfg(verus_keep_ghost)]
fn build_command_preserves_the_selected_observation(capture: bool, failed: bool, signal: i32, code: i32)
    requires 1 <= signal <= 127, 0 <= code <= 255,
{
    use policy::template_build::{build_status, invoke_command};
    let exited = build_status(Some(code), None);
    let signalled = build_status(None, Some(signal));
    let unknown = build_status(None, None);
    assert(exited == code);
    assert(signalled == 128 + signal);
    assert(unknown == 128);
    let reply = invoke_command(7u8, capture,
        |command: u8| -> (r: Result<(Option<i32>, Option<i32>, Vec<u8>), u8>)
            requires capture, command == 7,
            ensures if failed { r == Err(11u8) } else {
                r matches Ok((exit, sig, bytes)) && exit == None && sig == Some(signal)
                    && bytes@ == seq![65u8]
            }
        {
            if failed { return Err(11); }
            let mut bytes = Vec::new();
            bytes.push(65u8);
            assert(bytes@ =~= seq![65u8]);
            Ok((None, Some(signal), bytes))
        },
        |command: u8| -> (r: Result<(Option<i32>, Option<i32>), u8>)
            requires !capture, command == 7,
            ensures r == if failed { Err(12u8) } else { Ok((Some(code), None)) }
        { if failed { Err(12) } else { Ok((Some(code), None)) } });
    if failed {
        assert(reply == Err(if capture { 11u8 } else { 12u8 }));
    } else if capture {
        assert(reply matches Ok((status, bytes)) && status == 128 + signal && bytes@ == seq![65u8]);
    } else {
        assert(reply matches Ok((status, bytes)) && status == code && bytes@.len() == 0);
    }
}

#[cfg(verus_keep_ghost)]
fn self_probe_opens_stdout_then_stderr_before_starting(fault: u8) {
    use policy::template_build::probe_with_files;
    let observed = probe_with_files(
        7u8, 3u8, 4u8,
        |path: u8| -> (r: Result<u8, u8>)
            requires path == 3,
            ensures r == if fault == 0 { Err(11u8) } else { Ok(21u8) }
        { if fault == 0 { Err(11) } else { Ok(21) } },
        |path: u8| -> (r: Result<u8, u8>)
            requires fault > 0, path == 4,
            ensures r == if fault == 1 { Err(12u8) } else { Ok(22u8) }
        { if fault == 1 { Err(12) } else { Ok(22) } },
        |cmd: u8, stdout: u8, stderr: u8| -> (r: Result<(Option<i32>, Option<i32>), u8>)
            requires fault > 1, cmd == 7, stdout == 21, stderr == 22,
            ensures r == if fault == 2 { Err(13u8) }
                else if fault == 3 { Ok((Some(2i32), None)) }
                else { Ok((None, Some(6i32))) }
        {
            if fault == 2 { Err(13) }
            else if fault == 3 { Ok((Some(2), None)) }
            else { Ok((None, Some(6))) }
        },
    );
    match fault {
        0 => assert(observed == Err(11u8)),
        1 => assert(observed == Err(12u8)),
        2 => assert(observed == Err(13u8)),
        3 => assert(observed == Ok(2i32)),
        _ => assert(observed == Ok(134i32)),
    }
}

#[cfg(verus_keep_ghost)]
fn release_unit_keeps_real_exit_and_requires_complete_streams(signal: i32, code: i32)
    requires 1 <= signal <= 127, 0 <= code <= 255,
{
    use policy::process::{child_status, stream_failed};
    let stopped = child_status(Some(signal), code);
    let exited = child_status(None, code);
    assert(stopped == Some((-signal) as i32) && exited == Some(code));
    let no_signal = child_status(Some(0), 0);
    let large_signal = child_status(Some(128), 0);
    let no_exit = child_status(None, -1);
    let large_exit = child_status(None, 256);
    assert(no_signal.is_none() && large_signal.is_none() && no_exit.is_none() && large_exit.is_none());
    expect_recipe(stream_failed(false, 0));
    expect_recipe(stream_failed(true, 1));
    expect_recipe(!stream_failed(true, 0));
}



#[cfg(verus_keep_ghost)]
fn landing_requires_both_real_attempts_and_the_development_branch(run: u64, a: u64, upstream: u64, b: u64)
    requires run > 0, a > 0, upstream > 0, b > 0,
{
    use policy::template_run::landing_event;
    proof { reveal_strlit("dev"); reveal_strlit("main"); reveal_strlit("workflow_run");
        reveal_strlit("workflow_dispatch"); reveal_strlit("pull_request");
        assert("dev"@.len() != "main"@.len());
        assert("workflow_run"@[0] != "pull_request"@[0]);
        assert("workflow_dispatch"@.len() != "pull_request"@.len());
    }
    expect_recipe(landing_event("dev", "workflow_run", run, a, upstream, b));
    expect_recipe(landing_event("dev", "workflow_dispatch", run, a, upstream, b));
    expect_recipe(!landing_event("main", "workflow_run", run, a, upstream, b));
    expect_recipe(!landing_event("dev", "pull_request", run, a, upstream, b));
    expect_recipe(!landing_event("dev", "workflow_run", run, 0, upstream, b));
    expect_recipe(!landing_event("dev", "workflow_run", run, a, upstream, 0));
}

#[cfg(verus_keep_ghost)]
fn pr_check_names_the_second_parent(head: &str, first: &str)
    requires head@ != first@,
{
    use policy::template_run::merged_pr_head;
    expect_recipe(merged_pr_head(head, head, first, head));
    expect_recipe(!merged_pr_head(head, first, first, head));
    expect_recipe(!merged_pr_head(head, head, head, first));
    expect_recipe(!merged_pr_head(head, head, head, head));
}

#[cfg(verus_keep_ghost)]
fn registration_keeps_only_the_applicable_stream(stdout: Vec<u8>, diagnostic: Vec<u8>, code: i32)
    requires code != 0, diagnostic.len() > 0,
{
    use policy::registrations::{Reply, registration_reply};
    let ok = registration_reply(0, stdout, diagnostic);
    assert(ok matches Reply::Decode(bytes) && bytes == stdout);
    let empty = registration_reply(code, Vec::new(), Vec::new());
    assert(empty matches Reply::Exit(status) && status == code);
}

#[cfg(verus_keep_ghost)]
fn registration_keeps_the_entire_diagnostic_through_utf8_decoding(stdout: Vec<u8>, stderr: Vec<u8>, code: i32)
    requires code != 0, stderr.len() > 0,
{
    let reply = policy::registrations::registration_reply(code, stdout, stderr);
    assert(reply matches policy::registrations::Reply::Diagnostic(bytes) && bytes == stderr);
}

#[cfg(verus_keep_ghost)]
fn diagnostic_removes_only_one_final_lf(bytes: &[u8])
{
    let n = policy::registrations::diagnostic_length(bytes);
    if bytes.len() > 0 && bytes[bytes.len() - 1] == 10 {
        assert(n + 1 == bytes.len());
        assert(bytes@.take(n as int) + seq![10u8] == bytes@);
    } else {
        assert(n == bytes.len());
    }
}


#[cfg(verus_keep_ghost)]
fn retained_identity_and_write_budget(
    before: policy::evidence::FileIdentity,
    after: policy::evidence::FileIdentity,
    bytes: &[u8],
    previous: u64,
    write_error: Option<u8>,
)
    requires previous as int + before.len as int <= u64::MAX,
{
    let mut used = previous;
    let total = previous + before.len;
    let result = policy::evidence::publish_observed(before, after, bytes, &mut used, total,
        |actual: &[u8]| -> (r: Result<(), u8>)
            requires before == after, actual@ == bytes@, actual.len() == before.len,
            ensures r == match write_error { None => Ok::<(),u8>(()), Some(error) => Err(error) },
        {
            match write_error { Some(error) => Err(error), None => Ok(()) }
        });
    let changed = before.dev != after.dev || before.ino != after.ino || before.len != after.len
        || before.mtime != after.mtime || before.mtime_nsec != after.mtime_nsec
        || bytes.len() as u64 != before.len;
    if changed {
        assert(result == Ok::<bool,u8>(false));
        assert(used == previous);
    } else if let Some(error) = write_error {
        assert(result == Err::<bool,u8>(error));
        assert(used == previous);
    } else {
        assert(result == Ok::<bool,u8>(true));
        assert(used as int == previous as int + bytes.len() as int);
    }
}

#[cfg(verus_keep_ghost)]
fn retained_bytes_and_directory_boundaries(size: u64) {
    use policy::evidence::{bytes_after_copy, group_status, nested_eligible};
    let exact = bytes_after_copy(size, 0, size);
    let full_empty = bytes_after_copy(size, size, 0);
    let full_one = bytes_after_copy(size, size, 1);
    assert(exact == Some(size) && full_empty == Some(size) && full_one.is_none());
    let regular = nested_eligible(true, true, true, true);
    let relative = nested_eligible(false, true, true, true);
    let file = nested_eligible(true, false, true, true);
    let child = nested_eligible(true, true, false, true);
    let other_name = nested_eligible(true, true, true, false);
    assert(regular && !relative && !file && !child && !other_name);
    let complete = group_status(true, true);
    let file_missing = group_status(true, false);
    let source_unavailable = group_status(false, true);
    assert(complete@ == "retained"@ && file_missing@ == "partial"@ && source_unavailable@ == "partial"@);
}

#[cfg(verus_keep_ghost)]
fn fixed_series_requires_preview_and_rolling_accepts_stable(core: &str, parts: &[&str], serial: &str)
    requires parts.len() == 3,
        forall|i: int| 0 <= i < parts.len() ==> delivery::decimal(parts@[i].spec_bytes(), true),
        delivery::decimal(serial.spec_bytes(), false),
{
    expect_recipe(delivery::consumer_series(false, core, parts, core, Some(serial)));
    expect_recipe(!delivery::consumer_series(false, core, parts, core, None));
    expect_recipe(delivery::consumer_series(true, core, parts, core, None));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn stable_and_adopted_preview_use_the_actual_release_relations() {
    proof {
        reveal_strlit("ahead"); reveal_strlit("behind"); reveal_strlit("identical"); reveal_strlit("diverged");
        reveal_strlit("date"); reveal_strlit(""); reveal_strlit("other"); reveal_strlit("sha");
        assert("date"@.len() != ""@.len()); assert("other"@.len() != "sha"@.len());
        assert("ahead"@.len() != "behind"@.len()); assert("ahead"@.len() != "identical"@.len());
        assert("diverged"@ != "identical"@) by { assert("diverged"@[0] != "identical"@[0]); }
    }
    expect_recipe(delivery::includes_base(Some("ahead")));
    expect_recipe(!delivery::includes_base(Some("behind")));
    expect_recipe(delivery::covered_candidate(Some("behind")) == Some(true));
    expect_recipe(delivery::covered_candidate(Some("ahead")) == Some(false));
    expect_recipe(delivery::covered_candidate(Some("diverged")).is_none());
    expect_recipe(delivery::explicit_stable(Some("tag"),"tag",Some(false),Some(false),Some("date")) == Some(true));
    expect_recipe(delivery::explicit_stable(Some("tag"),"tag",Some(true),Some(false),None) == Some(false));
    expect_recipe(delivery::explicit_stable(Some("tag"),"tag",Some(false),Some(false),None).is_none());
    proof { reveal_with_fuel(delivery::serial_digits, 3); }
    expect_recipe(delivery::adopted_preview(Some("sha"),"sha","0","0",&[49],Some(1)));
    expect_recipe(!delivery::adopted_preview(Some("other"),"sha","0","0",&[49],Some(1)));
    expect_recipe(!delivery::adopted_preview(None,"sha","0","0",&[49],Some(2)));
    expect_recipe(!delivery::adopted_preview(None,"sha","0","0",&[48,49],Some(1)));
}

#[cfg(verus_keep_ghost)]
fn matching_upload_needs_its_exact_byte_length(name: &str, digest: &str, size: u64, seen: Option<u64>)
    requires digest.spec_bytes().len() == 64, delivery::lower_hex(digest.spec_bytes()),
{
    let row = (Some(name), Some("uploaded"), Some(digest));
    let confirmed = delivery::confirmed_asset_id(name, digest, size, row, seen, Some(7));
    assert((confirmed == Some(7u64)) == (seen == Some(size)));
    let missing = delivery::confirmed_asset_id(name, digest, size, row, Some(size), None);
    let zero = delivery::confirmed_asset_id(name, digest, size, row, Some(size), Some(0));
    assert(missing is None && zero is None);

    let readback = delivery::matches_asset_readback(name, digest, digest, size, row, seen);
    assert(readback == (seen == Some(size)));
    let pending = (Some(name), None, Some(digest));
    let partial = delivery::matches_asset_readback(name, digest, digest, size, pending, Some(size));
    assert(!partial);
    let selected = delivery::sized_uploaded_asset(name, digest, size, row, seen);
    assert(selected == (seen == Some(size)));
    let interrupted = (Some(name), None, Some(digest));
    let selected = delivery::sized_uploaded_asset(name, digest, size, interrupted, Some(size));
    assert(!selected);
}

#[cfg(verus_keep_ghost)]
fn a_correct_upload_consumes_only_its_name<A: delivery::PendingAssets>(
    pending: &mut A, name: &str, digest: &str,
)
    requires
        old(pending).pins().contains_key(name@),
        old(pending).pins()[name@] == digest@,
        digest.spec_bytes().len() == 64,
        delivery::lower_hex(digest.spec_bytes()),
{
    let ghost original = pending.pins();
    let rows = [(Some(name), Some("uploaded"), Some(digest))];
    let result = delivery::consume_assets(pending, &rows);
    proof {
        reveal_with_fuel(delivery::remaining_after, 3);
        assert(result is Ok);
        assert(pending.pins() == original.remove(name@));
    }
}

#[cfg(verus_keep_ghost)]
fn a_duplicate_precedes_a_later_missing_name<A: delivery::PendingAssets>(
    pending: &mut A, name: &str, digest: &str,
)
    requires
        old(pending).pins().contains_key(name@),
        old(pending).pins()[name@] == digest@,
        digest.spec_bytes().len() == 64,
        delivery::lower_hex(digest.spec_bytes()),
{
    let row = (Some(name), Some("uploaded"), Some(digest));
    let rows = [row, row, (None, None, None)];
    let result = delivery::consume_assets(pending, &rows);
    proof {
        reveal_with_fuel(delivery::remaining_after, 4);
        assert(result matches Err((1, delivery::PublicationAssetError::UnexpectedName)));
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn publication_replay_requires_an_existing_ref_and_all_assets() {
    expect_recipe(delivery::publication_state(false, 0, None, None, "sha", 1) == 0);
    expect_recipe(delivery::publication_state(true, 1, Some(true), None, "sha", 1) == 1);
    expect_recipe(delivery::publication_state(true, 0, Some(true), Some("sha"), "sha", 1) == 1);
    expect_recipe(delivery::publication_state(true, 0, Some(true), None, "sha", 1) == 3);
    expect_recipe(delivery::publication_state(true, 1, Some(false), None, "sha", 0) == 2);
    expect_recipe(delivery::publication_state(true, 1, Some(false), None, "sha", 1) == 3);
    expect_recipe(delivery::publication_state(true, 0, Some(false), None, "sha", 0) == 3);
    expect_recipe(delivery::publication_state(false, 2, None, None, "sha", 0) == 3);
    expect_recipe(delivery::checksum_lines(&["one","two"], &["one","two"]));
    expect_recipe(!delivery::checksum_lines(&["one","two"], &["one"]));
    expect_recipe(delivery::checksum_lines(&["binary-a","binary-b","license"], &["binary-a","binary-b","license"]));
    let expected = ["binary-a","binary-b","license"];
    let changed = ["binary-a","binary-b","different"];
    proof {
        reveal_strlit("license"); reveal_strlit("different");
        assert(expected@[2]@ != changed@[2]@);
    }
    expect_recipe(!delivery::checksum_lines(&expected, &changed));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn preview_prioritizes_publication_and_stable_prioritizes_semver() {
    use std::cmp::Ordering::*;
    use policy::version_order::install_precedence;
    expect_recipe(matches!(install_precedence(true, Greater, Less, Less), Greater));
    expect_recipe(matches!(install_precedence(true, Less, Greater, Greater), Less));
    expect_recipe(matches!(install_precedence(false, Greater, Less, Greater), Less));
    expect_recipe(matches!(install_precedence(false, Less, Greater, Less), Greater));
    expect_recipe(matches!(install_precedence(true, Equal, Less, Greater), Less));
    expect_recipe(matches!(install_precedence(false, Less, Equal, Greater), Less));
}

fn both_install_channels_break_joint_ties_by_original_tag(preview: bool, tag: std::cmp::Ordering) {
    use std::cmp::Ordering::*;
    let result = policy::version_order::install_precedence(preview, Equal, Equal, tag);
    assert(result == tag);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn pagination_continues_only_for_the_next_relation() {
    use policy::version_order::next_release_page;
    proof {
        reveal_strlit("next"); reveal_strlit("last"); reveal_strlit("previous");
        assert("last"@[0] != "next"@[0]);
        assert("previous"@.len() != "next"@.len());
    }
    expect_recipe(!next_release_page(&[]));
    expect_recipe(!next_release_page(&["previous", "last"]));
    expect_recipe(next_release_page(&["last", "next"]));
    expect_recipe(next_release_page(&["next", "previous"]));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn exact_install_selects_the_first_published_requested_tag() {
    use policy::version_order::exact_install;
    let rows = [
        (Some(true), Some("date"), Some("v1.0.0")),
        (None, Some("date"), Some("v1.0.0")),
        (Some(false), None, Some("v1.0.0")),
        (Some(false), Some(""), Some("v1.0.0")),
        (Some(false), Some("date"), Some("v1.0.0-alpha.1")),
        (Some(false), Some("date"), None),
        (Some(false), Some("date"), Some("v1.0.0")),
        (Some(false), Some("date"), Some("v1.0.0")),
    ];
    proof {
        reveal_strlit("date");
        reveal_strlit("");
        reveal_strlit("v1.0.0");
        reveal_strlit("v1.0.0-alpha.1");
        reveal_strlit("v1.0.1");
        assert("date"@.len() > 0);
        assert(""@.len() == 0);
        assert("v1.0.0"@.len() != "v1.0.0-alpha.1"@.len());
        assert("v1.0.0"@ != "v1.0.1"@) by { assert("v1.0.0"@[5] != "v1.0.1"@[5]); }
        assert("v1.0.0-alpha.1"@.len() != "v1.0.1"@.len());
        assert forall|i:int| 0 <= i < rows.len() implies
            (policy::version_order::public_exact(#[trigger] rows@[i], "v1.0.0") == (i == 6 || i == 7))
            && (policy::version_order::public_exact(rows@[i], "v1.0.0-alpha.1") == (i == 4))
            && !policy::version_order::public_exact(rows@[i], "v1.0.1") by {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7);
            assert("v1.0.0"@[5] != "v1.0.1"@[5]);
        }
    }
    expect_recipe(exact_install(&rows, "v1.0.0") == Some(6));
    expect_recipe(exact_install(&rows, "v1.0.0-alpha.1") == Some(4));
    expect_recipe(exact_install(&rows, "v1.0.1").is_none());
    expect_recipe(exact_install(&[], "v1.0.0").is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn install_channels_match_the_public_release_and_version_together() {
    use policy::version_order::install_channel;
    expect_recipe(install_channel(false, false, false));
    expect_recipe(install_channel(true, true, true));
    expect_recipe(!install_channel(false, true, true));
    expect_recipe(!install_channel(true, false, true));
    expect_recipe(!install_channel(true, true, false));
    expect_recipe(!install_channel(false, false, true));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn consumer_pins_reject_bad_series_and_missing_downloads() {
    let empty: [&str; 0] = [];
    expect_recipe(!delivery::consumer_series(true, "", &empty, "", None));
    expect_recipe(!delivery::installed_download(None, "url", None));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn template_release_preserves_cardinality_and_the_consumer_pin() {
    let empty_expected: [delivery::ExpectedAsset; 0] = [];
    let empty_actual: [delivery::ObservedAsset; 0] = [];
    expect_recipe(delivery::release_assets(&empty_expected, &empty_actual));
    let expected = [("tool", None)];
    let missing = [(Some("tool"), Some("uploaded"), None)];
    expect_recipe(!delivery::release_assets(&expected, &empty_actual));
    expect_recipe(!delivery::release_assets(&empty_expected, &missing));
    expect_recipe(!delivery::release_assets(&expected, &missing));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn patch_successor_accepts_carry_and_numerical_order() {
    let nine = [57u8];
    let increased = policy::version_order::increment(&nine);
    expect_recipe(increased.len()==2 && increased[0]==49 && increased[1]==48);
    let ninety_nine = [57u8, 57u8];
    let hundred = policy::version_order::increment(&ninety_nine);
    expect_recipe(hundred.len()==3 && hundred[0]==49 && hundred[1]==48 && hundred[2]==48);
    let two = [50u8];
    let ten = [49u8, 48u8];
    let zero = [48u8];
    expect_recipe(policy::version_order::above([&two,&ten,&zero],[&two,&nine,&nine]));
    expect_recipe(!policy::version_order::above([&two,&nine,&nine],[&two,&ten,&zero]));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn select_the_last_exact_job_in_provider_order() {
    proof {
        reveal_strlit("Build"); reveal_strlit("Build again");
        assert("Build"@.len() != "Build again"@.len());
    }
    let rows = [Some("Build"), None, Some("Build again"), Some("Build"), None];
    expect_recipe(delivery::last_job_named(&rows, "Build") == Some(3));
    expect_recipe(delivery::last_job_named(&rows, "Build again") == Some(2));
    expect_recipe(delivery::last_job_named(&[], "Build").is_none());
    expect_recipe(delivery::last_job_named(&[None, Some("Build again")], "Build").is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn consumer_obligations_stop_at_the_first_unsatisfied_declaration() {
    use delivery::{ConsumerAcceptance, JobEvidence, consumer_acceptance};
    proof {
        reveal_strlit("a"); reveal_strlit("bb"); reveal_strlit("zzz");
        reveal_strlit("exercise"); reveal_strlit("");
        assert("a"@.len() == 1 && "bb"@.len() == 2 && "zzz"@.len() == 3);
        assert("exercise"@.len() != 0 && ""@.len() == 0);
        reveal_strlit("sha"); reveal_strlit("different");
        assert("sha"@.len() != "different"@.len());
    }
    let names = [Some("a"), Some("bb"), Some("a")];
    let evidence = |i:usize| -> (r: JobEvidence<'static>)
        ensures r.name == (if i == 1 { Some("bb") } else { Some("a") }),
            r.head == Some("sha"), r.conclusion == (if i == 0 { None } else { Some("success") }),
            r.steps.len() == 1, r.steps@[0] == (Some("exercise"),Some("success")),
    {
        let mut steps = Vec::new();
        steps.push((Some("exercise"),Some("success")));
        JobEvidence { name: if i == 1 { Some("bb") } else { Some("a") },
            head: Some("sha"), conclusion: if i == 0 { None } else { Some("success") },
            steps }
    };
    proof {
        assert forall|j:usize, row:JobEvidence<'static>| j < 3 && #[trigger] evidence.ensures((j,), row) implies
            row.passes("a", "sha", "exercise") == (j == 2)
            && row.passes("bb", "sha", "exercise") == (j == 1)
            && !row.passes("a", "different", "exercise") by {
            assert(row.steps@[0].0 == Some("exercise") && row.steps@[0].1 == Some("success"));
            assert(delivery::exercised_step(row.steps@, "exercise"));
        }
        assert forall|name:&str,sha:&str,passed:bool|
            delivery::selected_outcome(names@, name, sha, "exercise", evidence, passed) implies
            (name@ == "a"@ && (if sha@ == "sha"@ { passed } else { !passed }))
            || (name@ == "bb"@ && (if sha@ == "sha"@ { passed } else { !passed })) by {
            let (j,row) = choose|j:usize, row:JobEvidence<'static>| j < names.len()
                && delivery::text_pair((names@[j as int],name))
                && (forall|k:int| j < k < names.len() ==> !delivery::text_pair((#[trigger] names@[k],name)))
                && #[trigger] evidence.ensures((j,),row) && row.passes(name,sha,"exercise")==passed;
            assert(j == 0 || j == 1 || j == 2);
            assert(names@[2] == Some("a"));
            assert(row.steps@[0].0 == Some("exercise") && row.steps@[0].1 == Some("success"));
            assert(delivery::exercised_step(row.steps@, "exercise"));
        }
    }
    expect_recipe(matches!(consumer_acceptance(&["a","bb","a"], &names, "sha", "exercise", evidence),
        ConsumerAcceptance::Accepted));
    expect_recipe(matches!(consumer_acceptance(&["a","zzz","bb"], &names, "sha", "exercise", evidence),
        ConsumerAcceptance::Missing(1)));
    expect_recipe(matches!(consumer_acceptance(&["a","zzz"], &names, "different", "exercise", evidence),
        ConsumerAcceptance::Unexercised(0)));
    expect_recipe(matches!(consumer_acceptance(&["zzz","a"], &names, "different", "exercise", evidence),
        ConsumerAcceptance::Missing(0)));
    expect_recipe(matches!(consumer_acceptance(&[], &names, "sha", "exercise", evidence),
        ConsumerAcceptance::Undeclared));
    expect_recipe(matches!(consumer_acceptance(&["a"], &names, "sha", "", evidence),
        ConsumerAcceptance::Undeclared));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_requires_a_named_successful_step_on_the_selected_job_and_commit() {
    proof { reveal_strlit("exercise"); reveal_strlit(""); assert("exercise"@.len() != 0); }
    expect_recipe(delivery::acceptance_declared(1, "exercise"));
    expect_recipe(!delivery::acceptance_declared(0, "exercise"));
    expect_recipe(!delivery::acceptance_declared(1, ""));
    let steps = [(Some("exercise"), Some("success"))];
    expect_recipe(delivery::acceptance_job(Some("job"), "job", Some("success"), Some("sha"), "sha", &steps, "exercise"));
    expect_recipe(!delivery::acceptance_job(Some("job"), "job", Some("success"), None, "sha", &steps, "exercise"));
    expect_recipe(!delivery::acceptance_job(Some("job"), "job", Some("success"), Some("sha"), "sha", &[], "exercise"));
}

#[cfg(verus_keep_ghost)]
fn every_run_identity_field_is_required(omitted: usize)
    requires omitted < 8,
{
    let mut fields = [Some("repo"), Some("repo"), Some("path"), Some("dev"),
                      Some("sha"), Some("push"), Some("completed"), Some("success")];
    fields[omitted] = None;
    assert(omitted == 0 || omitted == 1 || omitted == 2 || omitted == 3
        || omitted == 4 || omitted == 5 || omitted == 6 || omitted == 7);
    expect_recipe(!delivery::landed_run(&fields, "repo", "path", "dev", "sha"));
}

#[cfg(verus_keep_ghost)]
fn landing_and_assets_reserve_their_whole_request() {
    proof {
        reveal_strlit("recover-dependency-landing"); reveal_strlit("checkout-dependency-landing");
        reveal_strlit("publish-component-action"); reveal_strlit("select-dependency-landing");
        reveal_strlit("publish-assets"); reveal_strlit("--copier-diagnostic"); reveal_strlit("--");
    }
    let recovery = ["recover-dependency-landing".to_string(),
        "--copier-diagnostic".to_string(), "--help".to_string()];
    let r = command::named_command(&recovery);
    assert(r is Recover && (r->Recover_0)@ == recovery@.skip(1));
    let assets = ["publish-assets".to_string(), "--copier-diagnostic".to_string(), "--".to_string()];
    let selected = command::named_command(&assets);
    assert(assets@.skip(1)[1]@ == "--"@);
    assert(command::has_separator(assets@.skip(1)));
    assert(selected is Content && (selected->Content_0)@ == assets@.skip(1));
}

#[cfg(verus_keep_ghost)]
fn copier_route_keeps_paths_and_empty_arguments(args:&[String])
    requires args.len() == 6, args@[0]@ == "publish-component-action"@,
        args@[1]@ == "--copier-cli"@, args@[2]@ == "path to launcher"@,
        args@[3]@ == "80"@, args@[4]@ == ""@, args@[5]@ == "last value"@,
{
    proof {
        reveal_strlit("recover-dependency-landing"); reveal_strlit("checkout-dependency-landing");
        reveal_strlit("publish-component-action");
    }
    let r = command::named_command(args);
    assert(r is Copier && (r->Copier_0)@ == "path to launcher"@ && (r->Copier_1)@ == "80"@);
    assert((r->Copier_2)@.len() == 2 && (r->Copier_2)@[0]@ == ""@
        && (r->Copier_2)@[1]@ == "last value"@);
    let missing = command::named_command(&args[..2]);
    assert(missing == command::Route::Invalid("missing Copier launcher path"));
}

#[cfg(verus_keep_ghost)]
fn script_and_workflow_results_keep_the_original_failure(reason:String) {
    let script = command::script_prefix(Some("build-template-binary"), Some("--script"));
    let other = command::script_prefix(None, Some("--script"));
    assert(script && !other);
    let failed = command::workflow_completion(Err(reason));
    let signal = command::workflow_completion(Ok(143));
    assert(failed == (1i32, Some(reason)) && signal == (143i32, None));
}

#[cfg(verus_keep_ghost)]
fn github_field_preserves_writer_errors() {
    let result = command::emit_tag("false\n", true,
        |_:&str| -> (r:Result<(),u8>) requires false { Ok(()) },
        |key:&str, line:&str| -> (r:Result<(),u8>)
            requires key@ == "prerelease="@, line@ == "false\n"@,
            ensures r == Err(37u8),
        { Err(37) });
    assert(result == Err(37u8));
    let plain = command::emit_tag("true\n", false,
        |line:&str| -> (r:Result<(),u8>) requires line@ == "true\n"@
            ensures r == Ok(()) { Ok(()) },
        |_:&str, _:&str| -> (r:Result<(),u8>) requires false { Err(1) });
    assert(plain == Ok(()));
}

#[cfg(verus_keep_ghost)]
fn roadmap_language_defaults_to_english() {
    proof {
        reveal_strlit("zh-CN");
        reveal_strlit("en");
        reveal_strlit("");
        assert("zh-CN"@.len() != "en"@.len());
        assert("zh-CN"@.len() != ""@.len());
    }
    expect_recipe(command::roadmap_english(None));
    expect_recipe(command::roadmap_english(Some("")));
    expect_recipe(command::roadmap_english(Some("en")));
    expect_recipe(!command::roadmap_english(Some("zh-CN")));
}

#[cfg(verus_keep_ghost)]
fn run_command_requires_one_complete_argument(command: String, other: String, first: String, second: String)
    requires command@ == "template-run-v1"@, other@ != "template-run-v1"@,
{
    expect_recipe(command::template_run_command(&[command]));
    expect_recipe(!command::template_run_command(&[]));
    expect_recipe(!command::template_run_command(&[other]));
    expect_recipe(!command::template_run_command(&[first, second]));
}

#[cfg(verus_keep_ghost)]
fn release_probe_rejects_wrong_exit_and_missing_text(stderr: &[u8])
{
    let marker = "usage: chrono-host-release ROOT ABSENT_OUTPUT";
    proof {
        reveal_strlit("usage: chrono-host-release ROOT ABSENT_OUTPUT");
        reveal_strlit("0"); reveal_strlit("2");
        assert("0"@[0] != "2"@[0]);
        assert(marker.spec_bytes().subrange(0, marker.spec_bytes().len() as int) =~= marker.spec_bytes());
        assert(policy::roadmap::marker_at(marker.spec_bytes(), marker.spec_bytes(), 0));
    }
    let valid = policy::release_usage_observed("2", marker.as_bytes());
    let success_exit = policy::release_usage_observed("0", stderr);
    let missing = policy::release_usage_observed("2", &[]);
    assert(valid && !success_exit && !missing);
}

#[cfg(verus_keep_ghost)]
fn template_validation_is_silent_and_preserves_failure(args: &[String])
    requires args.len() == 1, args@[0]@ == "template-run-v1"@,
{
    use command::{Validation, Query};
    proof {
        reveal_strlit("template-run-v1");
        reveal_strlit("template-promotion-v1"); reveal_strlit("template-binary-origins-v1");
        reveal_strlit("template-latest-stable-v1"); reveal_strlit("template-next-version-v1");
        reveal_strlit("template-consumer-pin-v1"); reveal_strlit("template-publication-v1");
        assert(command::query(args@) is None);
    }
    let result = command::dispatch_template(args,
        |check:Validation| -> (r:Result<(),String>)
            requires check is Run,
            ensures r is Err && r->Err_0@ == "wrong run"@ { Err("wrong run".to_string()) },
        |_:Query| -> (r:Result<u8,String>) requires false { Ok(7u8) },
        |_:u8| -> (r:Result<(),String>) requires false { Ok(()) });
    assert(result is Some && result.unwrap() is Err && result.unwrap()->Err_0@ == "wrong run"@);
}

#[cfg(verus_keep_ghost)]
fn template_query_delivers_the_selected_value(args: &[String])
    requires args.len() == 1, args@[0]@ == "template-promotion-v1"@,
{
    use command::{Validation, Query};
    proof {
        reveal_strlit("template-promotion-v1"); reveal_strlit("template-run-v1");
        reveal_strlit("template-acceptance-v1"); reveal_strlit("template-release-v1");
        assert(command::validation(args@) is None);
    }
    let result = command::dispatch_template(args,
        |_:Validation| -> (r:Result<(),String>) requires false { Ok(()) },
        |request:Query| -> (r:Result<u8,String>)
            requires request is Promotion, ensures r == Ok(23u8) { Ok(23u8) },
        |value:u8| -> (r:Result<(),String>)
            requires value == 23, ensures r == Ok(()) { Ok(()) });
    assert(result == Some(Ok(0i32)));
}

#[cfg(verus_keep_ghost)]
fn recipe_unit_preserves_paths_id_and_status(args: &[String])
    requires args.len() == 4, args@[0]@ == "root"@, args@[1]@ == "out"@,
        args@[2]@ == "--unit"@, args@[3]@ == "other job"@,
{
    let result = command::dispatch_recipe(args,
        |root:&String, output:&String, mode:command::RecipeMode| -> (r:i32)
            requires root@ == "root"@, output@ == "out"@,
                mode is Unit && mode->Unit_0@ == "other job"@,
            ensures r == 23 { 23 });
    assert(result == Some(23i32));
}

#[cfg(verus_keep_ghost)]
fn recipe_rejects_a_missing_preview_operand(args: &[String])
    requires args.len() == 4, args@[2]@ == "--plan-preview"@,
{
    proof {
        reveal_strlit("--plan-preview"); reveal_strlit("--deliver"); reveal_strlit("--unit");
        assert(command::recipe_mode(args) is None);
    }
    let result = command::dispatch_recipe(args,
        |_:&String, _:&String, _:command::RecipeMode| -> (r:i32) requires false { 0 });
    assert(result is None);
}

#[cfg(verus_keep_ghost)]
fn installer_download_keeps_transport_status(cmd:String, mode:String, repo:String, dir:String)
    requires cmd@ == "resolve-install-v1"@, mode@ == "--download-pages"@,
        repo@ == "x/y"@, dir@ == "pages here"@,
{
    let args = [cmd, mode, repo, dir];
    let result = command::dispatch_install(&args,
        || -> (code:i32) requires false { 0 },
        |_:&str| -> (code:i32) requires false { 0 },
        |r:&String, d:&String| -> (code:i32)
            requires r@ == "x/y"@ && d@ == "pages here"@,
            ensures code == 23,
        { 23 },
        |_:&String, _:&String, _:&String, _:&String, _:&String, _:&[String], _:bool|
            -> (code:i32) requires false { 0 });
    assert(result == Some(23i32));
    let exit = command::cli_completion(Ok(result.unwrap()));
    assert(exit == (23u8, None));
}

#[cfg(verus_keep_ghost)]
fn installer_distinguishes_disposable_tool_and_preserves_both_pages(args:&[String])
    requires args.len() == 9, args@[0]@ == "resolve-install-v1"@,
        args@[1]@ == "--fresh-mise-tool"@, args@[4]@ == "preview"@,
        args@[5]@ == "linux"@, args@[6]@ == "macos"@,
        args@[7]@ == "first"@, args@[8]@ == "last"@,
{
    let rendered = command::dispatch_install(args,
        || -> (code:i32) requires false { 0 },
        |_:&str| -> (code:i32) requires false { 0 },
        |_:&String, _:&String| -> (code:i32) requires false { 0 },
        |_:&String, _:&String, selector:&String, linux:&String, mac:&String,
            pages:&[String], fresh:bool| -> (code:i32)
            requires fresh, selector@ == "preview"@, linux@ == "linux"@, mac@ == "macos"@,
                pages.len() == 2, pages@[0]@ == "first"@, pages@[1]@ == "last"@,
            ensures code == 17,
        { 17 });
    assert(rendered == Some(17i32));
}

#[cfg(verus_keep_ghost)]
fn installer_no_partial_output_and_no_truncated_success(reason:String) {
    let failed = command::write_resolved(Err(reason),
        |_:u8| -> (r:Result<(),String>) requires false { Ok(()) });
    let exit = command::cli_completion(failed);
    assert(exit == (2u8, Some(reason)));
    let broken = command::write_resolved(Ok(7u8),
        |v:u8| -> (r:Result<(),String>) requires v == 7
            ensures r is Err && r->Err_0@ == "broken pipe"@ { Err("broken pipe".to_string()) });
    assert(broken is Err && broken->Err_0@ == "broken pipe"@);
    let valid = command::cli_completion(Ok(255));
    let large = command::cli_completion(Ok(256));
    let negative = command::cli_completion(Ok(-1));
    assert(valid == (255u8, None) && large == (2u8, None) && negative == (2u8, None));
}

#[cfg(verus_keep_ghost)]
fn installer_receives_the_complete_page_result(error: String) {
    let more = command::release_page_output(Ok(true));
    let last = command::release_page_output(Ok(false));
    let failed = command::release_page_output(Err(error));
    assert(more is Ok && more.unwrap()@ == "next"@);
    assert(last is Ok && last.unwrap()@ == "done"@);
    assert(failed is Err && failed.unwrap_err()@ == error@);
}

#[cfg(verus_keep_ghost)]
fn installer_forwards_only_its_page_headers(args: &[String])
{
    let actual = command::release_page_headers(args);
    proof {
        if args.len() != 3 {
            assert(actual.is_none());
        } else if args[0]@ == "resolve-install-v1"@ && args[1]@ == "--page-state"@ {
            assert(actual.is_some() && actual.unwrap()@ == args[2]@);
        } else {
            assert(actual.is_none());
        }
    }
}

#[cfg(verus_keep_ghost)]
fn decoder_only_relabels_the_reported_duplicate(key: &str, at: &str) {
    use policy::codec::duplicate_member;
    proof {
        reveal_strlit("duplicate entry with key "); reveal_strlit("ordinary error");
        assert("ordinary error"@.len() != "duplicate entry with key "@.len());
    }
    let record = duplicate_member(Some("duplicate entry with key "), Some(key), Some(at));
    assert(record == Some((key, at)));
    let unrelated = duplicate_member(Some("ordinary error"), Some(key), Some(at));
    let no_key = duplicate_member(Some("duplicate entry with key "), None, Some(at));
    let no_location = duplicate_member(Some("duplicate entry with key "), Some(key), None);
    assert(unrelated.is_none() && no_key.is_none() && no_location.is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_requires_the_selected_successful_push() {
    proof {
        reveal_strlit("success"); reveal_strlit("failure"); reveal_strlit("pull_request"); reveal_strlit("push");
        reveal_strlit("schedule");
        assert("success"@.len() != "failure"@.len() || "success"@[0] != "failure"@[0]);
        assert("pull_request"@.len() != "push"@.len());
        assert("pull_request"@.len() != "schedule"@.len());
    }
    let mut fields = [Some("repo"), Some("repo"), Some("path"), Some("dev"), Some("sha"), Some("push"), Some("completed"), Some("success")];
    expect_recipe(delivery::landed_run(&fields, "repo", "path", "dev", "sha"));
    fields[7] = Some("failure");
    expect_recipe(!delivery::landed_run(&fields, "repo", "path", "dev", "sha"));
    fields[7] = Some("success");
    fields[5] = Some("pull_request");
    expect_recipe(!delivery::landed_run(&fields, "repo", "path", "dev", "sha"));
    fields[5] = Some("push");
    fields[1] = None;
    expect_recipe(!delivery::landed_run(&fields, "repo", "path", "dev", "sha"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn scheduled_pages_requires_the_same_successful_workflow_and_commit() {
    proof {
        reveal_strlit(".github/workflows/pages.yml"); reveal_strlit(".github/workflows/file-checks.yml");
        reveal_strlit("sha"); reveal_strlit("other"); reveal_strlit("main"); reveal_strlit("dev");
        reveal_strlit("schedule"); reveal_strlit("push"); reveal_strlit("pull_request");
        assert(".github/workflows/pages.yml"@.len() != ".github/workflows/file-checks.yml"@.len());
        assert("sha"@.len() != "other"@.len());
        assert("main"@.len() != "dev"@.len());
        assert("pull_request"@.len() != "schedule"@.len() && "pull_request"@.len() != "push"@.len());
    }
    let pages = ".github/workflows/pages.yml";
    let file_checks = ".github/workflows/file-checks.yml";
    let mut fields = [Some("repo"), Some("repo"), Some(pages), Some("main"),
                      Some("sha"), Some("schedule"), Some("completed"), Some("success")];
    expect_recipe(delivery::landed_run(&fields, "repo", pages, "main", "sha"));
    expect_recipe(!delivery::landed_run(&fields, "repo", pages, "dev", "sha"));
    expect_recipe(!delivery::landed_run(&fields, "repo", pages, "main", "other"));
    fields[1] = None;
    expect_recipe(!delivery::landed_run(&fields, "repo", pages, "main", "sha"));
    fields[1] = Some("repo");
    fields[5] = Some("pull_request");
    expect_recipe(!delivery::landed_run(&fields, "repo", pages, "main", "sha"));
    fields[5] = Some("schedule");
    fields[2] = Some(file_checks);
    expect_recipe(!delivery::landed_run(&fields, "repo", file_checks, "main", "sha"));
}

#[cfg(verus_keep_ghost)]
fn export_success_keeps_the_original_producer<P,W,B,E: policy::frontend::Export<P,W,B>>(
    io: &mut E, original: &policy::frontend::Producer<P>, running: &policy::transport::ExecutableIdentity)
{
    use policy::frontend::{export_checked, ExportEvent};
    let ghost n = io.events().len() as int;
    let result = export_checked(io, original, running, Ok(()));
    if result.is_ok() {
        assert(running.sha256@ == original.installed.sha256@);
        assert(running.size == original.installed.size);
        assert(io.events().len() == n + 4);
        assert(io.events()[n] matches ExportEvent::Pack(source,Ok((_,packed)))
            && source == original.source && packed.executable.mode == original.installed.mode);
        assert(io.events()[n+1] matches ExportEvent::Retain(Ok(_)));
        assert(io.events()[n+2] matches ExportEvent::Source(Ok(last))
            && last.dirty == original.source.dirty);
        assert(io.events()[n+3] matches ExportEvent::Manifest(written,_,_,_,None)
            && written == *original);
    }
}

#[cfg(verus_keep_ghost)]
fn export_rejects_mode_drift_and_distinguishes_an_absent_field() {
    use policy::{bootstrap::SourceObservation, transport::ExecutableIdentity};
    let a = ExecutableIdentity {sha256:"same".to_string(), size:10, mode:493};
    let b = ExecutableIdentity {sha256:"same".to_string(), size:10, mode:448};
    assert(policy::frontend::content_matches(&a,&b));
    let packed = policy::frontend::same(&a,&b);
    assert(!packed);
    let before = SourceObservation {commit:None,tree:None,dirty:Some(false),error:None};
    let after = SourceObservation {commit:None,tree:None,dirty:Some(false),error:Some("".to_string())};
    let matched = policy::frontend::same_source(&before,&after);
    assert(!matched);
}

#[cfg(verus_keep_ghost)]
struct ToolField(u8);

#[cfg(verus_keep_ghost)]
impl policy::receipt::Field for ToolField {
    closed spec fn equals(&self, rhs: &Self) -> bool { self.0 == rhs.0 }
    fn agrees(&self, rhs: &Self) -> bool { self.0 == rhs.0 }
}

#[cfg(verus_keep_ghost)]
fn receipt_sources_and_mixed_selection() {
    use policy::receipt::{dependency_source, select_dependencies};
    proof { reveal_strlit("job"); reveal_strlit("unit"); }
    let matches = [7u8,8u8];
    let local = dependency_source(true,"job","job",&matches);
    let wrong = dependency_source(true,"job","unit",&matches);
    let ambiguous = dependency_source(false,"job","job",&matches);
    assert(local == Ok(None) && wrong.is_err() && ambiguous.is_err());
    let needs = [1u8,2u8];
    let mixed = select_dependencies(true,&needs,
        |id:&u8| -> (r:Option<Result<u8,String>>)
            ensures r == if *id == 1 { Some(Ok(41)) } else { None }
            { if *id == 1 { Some(Ok(41)) } else { None } },
        |id:&u8| -> (r:Result<u8,String>) requires *id == 2, ensures r == Ok(42) { Ok(42) },
        true);
    assert(mixed matches Ok(v) && v@ =~= seq![41u8,42u8]);
    let broken = |_:&u8| -> (r:Option<Result<u8,String>>)
        ensures r matches Some(Err(e)) && e@ == "skipped"@
        { Some(Err("skipped".to_string())) };
    let unused = |_:&u8| -> (r:Result<u8,String>) requires false { Ok(0) };
    let invalid = select_dependencies(true,&needs,broken,unused,false);
    assert forall|p:Seq<u8>| #[trigger] policy::receipt::selected_prefix(&needs,broken,unused,p)
        implies p.len() == 0 by {
        if p.len() > 0 { assert(policy::receipt::chosen(&needs[0],broken,unused,Ok(p[0]))); }
    }
    assert(invalid matches Err(e) && e@ == "skipped"@);
    let incomplete = select_dependencies(false,&needs,
        |_:&u8| -> (r:Option<Result<u8,String>>) requires false { None },
        |_:&u8| -> (r:Result<u8,String>) requires false { Ok(0) }, false);
    assert(incomplete matches Err(e) && e@ == "E_RELEASE_RECEIPT: current dependency membership differs from registered needs"@);
    let extra = select_dependencies(true,&[1u8],
        |_:&u8| -> (r:Option<Result<u8,String>>) ensures r == None { None },
        |_:&u8| -> (r:Result<u8,String>) ensures r == Ok(1) { Ok(1) }, false);
    assert(extra matches Err(e) && e@ == "E_RELEASE_RECEIPT: retained producer is not a registered dependency"@);
}

#[cfg(verus_keep_ghost)]
fn receipt_recipe_commands_bind_the_manifest_and_each_argument() {
    use policy::execution::{build_args, verification_args};
    let build = build_args("cargo".to_string(),"second.toml");
    assert(build.len() == 6 && build@[0]@ == "cargo"@ && build@[1]@ == "build"@
        && build@[2]@ == "--release"@ && build@[3]@ == "--locked"@
        && build@[4]@ == "--manifest-path"@ && build@[5]@ == "second.toml"@);
    let options = ["--assets".to_string(), "tool and other".to_string()];
    let verify = verification_args("check".to_string(),&options);
    let empty = verification_args("check".to_string(),&[]);
    assert(verify.len() == 3 && verify@[0]@ == "check"@ && verify@[1]@ == "--assets"@
        && verify@[2]@ == "tool and other"@);
    assert(empty.len() == 1 && empty@[0]@ == "check"@);
}

#[cfg(verus_keep_ghost)]
fn receipt_local_digest_and_remote_artifact_are_distinct() {
    use policy::receipt::{compatible, original_digest};
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof {
        reveal_strlit("a1"); reveal_strlit("42"); reveal_strlit("a2");
        assert(vstd::string::is_ascii("42") && vstd::string::is_ascii("a1"));
        let id = "42".spec_bytes();
        assert forall|i:int| 0 <= i < id.len() implies 48 <= #[trigger] id[i] <= 57 by {
            assert(i == 0 || i == 1);
        }
        assert("a1".spec_bytes()[0] > 57);
    }
    let ok = DependencyResult::Success;
    let local = compatible(&ok,"42","42",1,2,"a1",false);
    let remote = compatible(&ok,"42","42",1,2,"42",true);
    let wrong = compatible(&ok,"42","42",1,2,"a1",true);
    let later = compatible(&ok,"42","42",2,1,"42",true);
    let unequal = original_digest(false,"a1","a2");
    let external = original_digest(true,"42","a2");
    assert(local && remote && !wrong && !later && !unequal && external);
}

#[cfg(verus_keep_ghost)]
fn receipt_original_clock_and_lineage_have_priority() {
    use policy::receipt::{Producer, original_error};
    proof { reveal_strlit("v"); reveal_strlit("r"); }
    let producer = Producer { job: "v", run: "r", attempt: 1, github: true };
    let other = Producer { job: "v", run: "r", attempt: 1, github: false };
    let bad = original_error(&producer,&other,None,None,1);
    let start = original_error(&producer,&producer,Some(0),None,1);
    let missing = original_error(&producer,&producer,Some(1),None,1);
    let reversed = original_error(&producer,&producer,Some(2),Some(1),1);
    let limit = original_error(&producer,&producer,Some(1),Some(1000000001),1);
    let over = original_error(&producer,&producer,Some(1),Some(1000000002),1);
    assert(bad == Some("E_RELEASE_RECEIPT: selected artifact lineage mismatch"));
    assert(start == Some("E_RELEASE_RECEIPT: missing original unit start"));
    assert(missing == Some("E_RELEASE_RECEIPT: missing original unit finish"));
    assert(reversed == Some("E_RELEASE_RECEIPT: original unit timing exceeds registered bound"));
    assert(limit.is_none() && over == reversed);
}

#[cfg(verus_keep_ghost)]
fn receipt_earlier_stream_precedes_later_failed_exit() {
    use policy::receipt::{Producer, check_record, original_prefix, checked_row};
    proof { reveal_strlit("v"); reveal_strlit("r"); reveal_strlit("stdout"); reveal_strlit("stderr"); }
    let producer = Producer { job: "v", run: "r", attempt: 1, github: true };
    let rows = [0u8,1u8];
    let exit = |row:&u8| -> (c:Option<i64>) ensures c == Some(*row as i64) { Some(*row as i64) };
    let read = |row:&u8, stream:&'static str| -> (r:Result<(),String>)
        ensures if *row == 0 && stream@ == "stderr"@ {
            r matches Err(e) && e@ == "first"@
        } else { r == Ok(()) }
        {
            if *row == 0 && policy::same_text(stream,"stderr") { Err("first".to_string()) }
            else { Ok(()) }
        };
    assert(!checked_row(&rows[0],exit,read,Ok(())));
    assert forall|i:int| #[trigger] original_prefix(&rows,exit,read,i) implies i == 0 by {
        if i > 0 { assert(checked_row(&rows[0],exit,read,Ok(()))); }
    }
    let out = check_record(&producer,&producer,Some(1),Some(2),1,&rows,exit,read,
        || -> (r:Result<(),String>) requires false { Ok(()) },
        || -> (r:Result<(),String>) requires false { Ok(()) });
    assert(out matches Err(e) && e@ == "first"@);
}

#[cfg(verus_keep_ghost)]
fn absent_or_wrong_frontend_never_opens_an_original() {
    use policy::{bootstrap::SourceObservation,receipt::frontend_manifest};
    proof { reveal_strlit("frontend/frontend.json"); reveal_strlit("other.json"); }
    let never = |_:&u8| -> (r:Result<(),String>) requires false { Ok(()) };
    let no_query = |_:&'static str,_:(),_:SourceObservation,_:&u8| -> (r:Result<u8,String>)
        requires false { Ok(0u8) };
    let changed = frontend_manifest(false,None,(&3u8,None),None,None,never,never,no_query);
    let absent = frontend_manifest(true,None,(&3u8,None),None,None,never,never,no_query);
    let missing = frontend_manifest(true,Some(&1u8),(&3u8,None),None,None,never,never,no_query);
    let alias = frontend_manifest(true,Some(&1u8),(&3u8,Some("other.json")),None,None,never,never,no_query);
    assert(changed matches Err(e) && e@ == "E_RELEASE_RECEIPT: selected dependencies differ from original current input"@);
    assert(absent == Ok(None));
    assert(missing matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing original frontend metadata reference"@);
    assert(alias matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing original frontend metadata reference"@);
}

#[cfg(verus_keep_ghost)]
fn frontend_original_then_declaration_then_revision() {
    use policy::{bootstrap::SourceObservation,receipt::frontend_manifest};
    proof { reveal_strlit(""); reveal_strlit("c"); }
    let input = (&4u8,Some("frontend/frontend.json"));
    let chosen = Some(&9u8);
    let read = |p:&u8| -> (r:Result<(),String>) requires *p == 4 ensures r == Ok(()) { Ok(()) };
    let lookup = |s:&u8| -> (r:Result<(),String>) requires *s == 9 ensures r == Ok(()) { Ok(()) };
    let never = |_:&'static str,_:(),_:SourceObservation,_:&u8| -> (r:Result<u8,String>)
        requires false { Ok(0u8) };
    let damaged = frontend_manifest(true,chosen,input,None,None,
        |_:&u8| -> (r:Result<(),String>) ensures r matches Err(e) && e@ == "bytes"@ { Err("bytes".to_string()) },
        |_:&u8| -> (r:Result<(),String>) requires false { Ok(()) },never);
    let unknown = frontend_manifest(true,chosen,input,None,None,read,
        |_:&u8| -> (r:Result<(),String>) ensures r matches Err(e) && e@ == "job"@ { Err("job".to_string()) },never);
    let commit = frontend_manifest(true,chosen,input,Some(""),None,read,lookup,never);
    let tree = frontend_manifest(true,chosen,input,Some("c"),Some(""),read,lookup,never);
    assert(damaged matches Err(e) && e@ == "bytes"@);
    assert(unknown matches Err(e) && e@ == "job"@);
    assert(commit matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing source_commit"@);
    assert(tree matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing source_tree"@);
}

#[cfg(verus_keep_ghost)]
fn frontend_validation_gets_the_selected_revision_and_forwards_its_result(fail:bool) {
    use policy::{bootstrap::SourceObservation,receipt::frontend_manifest};
    proof { reveal_strlit("commit"); reveal_strlit("tree"); }
    let out = frontend_manifest(true,Some(&9u8),(&4u8,Some("frontend/frontend.json")),Some("commit"),Some("tree"),
        |r:&u8| -> (v:Result<(),String>) requires *r == 4 ensures v == Ok(()) { Ok(()) },
        |s:&u8| -> (v:Result<u8,String>) requires *s == 9 ensures v == Ok(17u8) { Ok(17u8) },
        |dir:&'static str,declared:u8,source:SourceObservation,job:&u8| -> (v:Result<u8,String>)
            requires dir@ == "frontend"@ && declared == 17 && *job == 9,
                source.commit matches Some(c) && c@ == "commit"@,
                source.tree matches Some(t) && t@ == "tree"@,
                source.dirty == Some(false) && source.error.is_none(),
            ensures if fail { v matches Err(e) && e@ == "query"@ } else { v == Ok(31u8) }
            { if fail { Err("query".to_string()) } else { Ok(31u8) } });
    if fail { assert(out matches Err(e) && e@ == "query"@); }
    else { assert(out == Ok(Some(31u8))); }
}

#[cfg(verus_keep_ghost)]
fn frontend_validation_and_manifest_errors_precede_unit_decoding() {
    use policy::{receipt::bind_frontend,transport::ExecutableIdentity};
    let never = |_:&u8,_:&'static str| -> (r:Result<ExecutableIdentity,String>)
        requires false { Err("late".to_string()) };
    let absent = bind_frontend(Ok(None),&2u8,never);
    let failed = bind_frontend(Err("query".to_string()),&2u8,never);
    let malformed = bind_frontend(Ok(Some(1u8)),&2u8,
        |v:&u8,key:&'static str| -> (r:Result<ExecutableIdentity,String>)
            requires *v == 1 && key@ == "executable"@
            ensures r matches Err(e) && e@ == "manifest"@
            { Err("manifest".to_string()) });
    assert(absent == Ok(()));
    assert(failed matches Err(e) && e@ == "query"@);
    assert(malformed matches Err(e) && e@ == "manifest"@);
}

#[cfg(verus_keep_ghost)]
fn frontend_binding_compares_both_records_and_all_three_fields(changed:u8) {
    use policy::{receipt::bind_frontend,transport::ExecutableIdentity};
    proof { reveal_strlit("ok"); reveal_strlit("other"); }
    let out = bind_frontend(Ok(Some(1u8)),&2u8,
        |v:&u8,key:&'static str| -> (r:Result<ExecutableIdentity,String>)
            requires (*v == 1 && key@ == "executable"@) || (*v == 2 && key@ == "producer"@)
            ensures if *v == 2 && changed == 4 { r matches Err(e) && e@ == "producer"@ }
                else { r matches Ok(id)
                    && id.sha256@ == (if *v == 2 && changed == 1 { "other"@ } else { "ok"@ })
                    && id.size == (if *v == 2 && changed == 2 { 5u64 } else { 4u64 })
                    && id.mode == (if *v == 2 && changed == 3 { 489u32 } else { 493u32 }) }
        {
            if *v == 2 && changed == 4 { return Err("producer".to_string()); }
            Ok(ExecutableIdentity {
                sha256:if *v == 2 && changed == 1 { "other".to_string() } else { "ok".to_string() },
                size:if *v == 2 && changed == 2 { 5 } else { 4 },
                mode:if *v == 2 && changed == 3 { 489 } else { 493 },
            })
        });
    if changed == 4 { assert(out matches Err(e) && e@ == "producer"@); }
    else if 1 <= changed && changed <= 3 {
        assert(out matches Err(e) && e@ == "E_RELEASE_RECEIPT: original unit producer differs from selected frontend"@);
    } else { assert(out == Ok(())); }
}

#[cfg(verus_keep_ghost)]
fn tool_selection_preserves_presence_before_member_checks() {
    use policy::receipt::tool_source;
    proof { reveal_strlit("check"); reveal_strlit("other"); }
    let ordinary = tool_source(false,Some("check"),Some("check"),&7u8,None);
    let from_chain = tool_source(true,None,Some("other"),&7u8,Some(&9u8));
    let missing = tool_source(true,None,None,&7u8,None);
    let undeclared = tool_source(false,None,None,&7u8,Some(&9u8));
    let action = tool_source(false,Some("check"),Some("other"),&7u8,Some(&9u8));
    let omitted = tool_source(true,Some("check"),None,&7u8,None);
    assert(ordinary == Ok(&7u8) && from_chain == Ok(&9u8));
    assert(missing matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing original selected tool evidence"@);
    assert(undeclared matches Err(e) && e@ == "E_RELEASE_RECEIPT: undeclared Rust toolchain execution"@);
    assert(action matches Err(e) && e@ == "E_RELEASE_RECEIPT: selected verification action tool differs"@);
    assert(omitted matches Err(e) && e@ == "E_RELEASE_RECEIPT: selected verification action tool differs"@);
}

#[cfg(verus_keep_ghost)]
fn compiler_action_already_in_the_tool_set() {
    use policy::receipt::tool_members;
    proof {
        reveal_strlit("git"); reveal_strlit("cargo"); reveal_strlit("rustc");
        reveal_strlit("rustup"); reveal_strlit("extra"); reveal_strlit("check");
    }
    let built = ["cargo","rustup","git","rustc"];
    let build = tool_members(true,None,&built);
    let alias = tool_members(true,Some("cargo"),&built);
    let extra = tool_members(true,None,&["git","cargo","rustup","rustc","extra"]);
    let distinct = tool_members(true,Some("check"),&built);
    let plain = tool_members(false,Some("git"),&["git"]);
    let separate = tool_members(true,Some("check"),&["git","cargo","rustup","check","rustc"]);
    let verifier = tool_members(false,Some("cargo"),&["cargo","git"]);
    let absent = tool_members(true,None,&["cargo","git","rustc","extra"]);
    assert(separate && verifier && !absent);
    let wrong = tool_members(false,Some("check"),&["git","extra"]);
    assert(build && alias && plain);
    assert(!extra && !distinct && !wrong);
}

#[cfg(verus_keep_ghost)]
fn selected_executables_precede_comparison_of_the_two_copies() {
    use policy::receipt::check_tools;
    proof {
        reveal_strlit("git"); reveal_strlit("cargo"); reveal_strlit("rustc");
        reveal_strlit("rustup"); reveal_strlit("first"); reveal_strlit("second");
    }
    let keys:&[&str] = &["cargo","git","rustc","rustup"];
    let read = |_:usize,name:&&str| -> (r:Result<(),String>)
        ensures r matches Err(e) && e@ == if (*name)@ == "cargo"@ { "first"@ } else { "second"@ },
    {
        if policy::same_text(*name,"cargo") { Err("first".to_string()) } else { Err("second".to_string()) }
    };
    let good = |_:usize,_:&&str| -> (r:Result<(),String>) ensures r == Ok(()) { Ok(()) };
    let a = ToolField(1);
    let b = ToolField(2);
    let absent = check_tools(true,None,None,&a,&b,good);
    let membership = check_tools(true,None,Some(&["git"]),&a,&b,read);
    let first = check_tools(true,None,Some(keys),&a,&b,read);
    let differs = check_tools(true,None,Some(keys),&a,&b,good);
    let exact = check_tools(true,None,Some(keys),&a,&a,good);
    assert(absent matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing original selected tool evidence"@);
    assert(membership matches Err(e) && e@ == "E_RELEASE_RECEIPT: selected executable membership differs"@);
    assert(!read.ensures((0usize,&keys[0]),Ok(())));
    assert(first matches Err(e) && e@ == "first"@) by {
        if let Err(e) = first {
            let i = choose|i:usize| i < keys.len() && #[trigger] read.ensures((i,&keys[i as int]),Err(e))
                && forall|j:usize| j < i ==> #[trigger] read.ensures((j,&keys[j as int]),Ok(()));
            assert(i == 0);
        }
    }
    assert(differs matches Err(e) && e@ == "E_RELEASE_RECEIPT: execution/toolchain tool observations differ"@);
    assert(exact.is_ok());
}

#[cfg(verus_keep_ghost)]
fn tool_metadata_checks_path_size_mode_then_digest(hash:&str)
    requires hash.spec_bytes().len() == 64, delivery::lower_hex(hash.spec_bytes()), hash@.len() > 0,
{
    use policy::receipt::tool_identity;
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof { reveal_strlit(""); reveal_strlit("x"); }
    assert(vstd::string::is_ascii("x"));
    assert("x".spec_bytes().len() == 1);
    assert(73u64 & 73u64 == 73u64) by(bit_vector);
    assert(420u64 & 73u64 == 0u64) by(bit_vector);
    let empty = tool_identity(Some("x"),true,Some(1),Some(73),Some(""));
    let good = tool_identity(Some("x"),true,Some(1),Some(73),Some(hash));
    let readonly = tool_identity(Some("x"),true,Some(1),Some(420),Some(hash));
    let path = tool_identity(Some(""),false,None,None,None);
    let size = tool_identity(Some("x"),false,None,None,None);
    let mode = tool_identity(Some("x"),false,Some(0),None,None);
    let relative = tool_identity(Some("x"),false,Some(1),Some(73),None);
    let missing = tool_identity(Some("x"),true,Some(1),Some(73),None);
    let bad = tool_identity(Some("x"),true,Some(1),Some(73),Some("x"));
    assert(path == Some("E_RELEASE_RECEIPT: missing path"));
    assert(size == Some("E_RELEASE_RECEIPT: invalid executable size"));
    assert(mode == Some("E_RELEASE_RECEIPT: invalid executable mode"));
    assert(relative == Some("E_RELEASE_RECEIPT: invalid original tool executable identity"));
    assert(missing == Some("E_RELEASE_RECEIPT: missing sha256"));
    assert(bad == Some("E_RELEASE_RECEIPT: invalid original tool executable identity"));
    assert(empty == missing && good.is_none() && readonly == relative);
}

#[cfg(verus_keep_ghost)]
fn compiler_grouping_keeps_the_original_rows_and_their_order() {
    use policy::receipt::{compiler_rows,by_phase};
    let rows = [
        (0u8,Some("compiler-version")), (1u8,None), (2u8,Some("toolchain-install")),
        (3u8,Some("compiler-executable")), (4u8,Some("compiler-version")),
    ];
    let label = |r:&(u8,Option<&'static str>)| -> (v:Option<&str>) ensures v == r.1 { r.1 };
    let actual = compiler_rows(true,&rows,label);
    assert(actual.is_ok());
    let g = actual.unwrap();
    proof {
        let seen = choose|seen:Seq<(&(u8,Option<&'static str>),Option<&str>)>|
            seen.len()==rows.len() && g.installs@ == #[trigger] by_phase(seen,"toolchain-install"@)
            && g.versions@ == by_phase(seen,"compiler-version"@)
            && g.selectors@ == by_phase(seen,"compiler-executable"@)
            && forall|i:int| 0 <= i < rows.len() ==> (#[trigger] seen[i]).0 == &rows[i]
                && label.ensures((&rows[i],),seen[i].1);
        assert forall|i:int| 0 <= i < 5 implies #[trigger] seen[i] == (&rows[i],rows[i].1) by {
            assert(label.ensures((&rows[i],),seen[i].1));
        }
        reveal_strlit("compiler-version"); reveal_strlit("toolchain-install"); reveal_strlit("compiler-executable");
        reveal_with_fuel(by_phase,6);
        assert(g.versions@ =~= seq![&rows[0],&rows[4]]);
        assert(g.selectors@ =~= seq![&rows[3]]);
        assert(g.installs@ =~= seq![&rows[2]]);
    }
}

#[cfg(verus_keep_ghost)]
fn a_selector_by_itself_still_requires_a_declared_compiler() {
    use policy::receipt::compiler_rows;
    let row = [7u8];
    let extra = compiler_rows(false,&row,
        |_:&u8| -> (v:Option<&str>) ensures v == Some("compiler-executable") { Some("compiler-executable") });
    let unrelated = compiler_rows(false,&row,
        |_:&u8| -> (v:Option<&str>) ensures v == Some("verification") { Some("verification") });
    proof {
        reveal_strlit("verification"); reveal_strlit("compiler-version");
        reveal_strlit("toolchain-install"); reveal_strlit("compiler-executable");
    }
    assert(extra matches Err(e) && e@ == "E_RELEASE_RECEIPT: undeclared Rust toolchain execution"@);
    assert(unrelated.is_ok());
}
#[cfg(verus_keep_ghost)]
fn original_phase_requires_one_matching_name() {
    use policy::receipt::{phase,field_match};
    let rows = [0u8,1u8,2u8,3u8];
    let field = |n:&u8| -> (s:Option<&str>)
        ensures s == (if *n == 0 { None } else if *n == 2 { Some("build") } else { Some("tree") }),
    {
        if *n == 0 { None } else if *n == 2 { Some("build") } else { Some("tree") }
    };
    proof { reveal_strlit("build"); reveal_strlit("tree"); reveal_strlit("other"); }
    let found = phase(&rows,"build",field);
    let many = phase(&rows,"tree",field);
    let none = phase(&rows,"other",field);
    assert(!field_match(&rows[2],"build"@,field,false));
    assert(!field_match(&rows[1],"tree"@,field,false));
    assert(!field_match(&rows[3],"tree"@,field,false));
    assert forall|i:usize| i < 4 && #[trigger] field_match(&rows[i as int],"build"@,field,true)
        implies i == 2 by {
        assert(i==0 || i==1 || i==2 || i==3);
    }
    assert(found == Ok(&rows[2]));
    assert(many matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing or repeated original "@ + "tree"@ + " invocation"@);
    assert(none matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing or repeated original "@ + "other"@ + " invocation"@);
}

#[cfg(verus_keep_ghost)]
fn arguments_are_positional_and_preserve_empty_strings() {
    use policy::receipt::{arguments,field_match};
    proof { reveal_strlit("tool"); reveal_strlit(""); }
    let expected = ["tool".to_string(),"".to_string()];
    let read = |n:&u8| -> (s:Option<&str>)
        ensures s == (if *n == 0 { None } else if *n == 1 { Some("tool") } else { Some("") }),
    { if *n == 0 { None } else if *n == 1 { Some("tool") } else { Some("") } };
    let valid:&[u8] = &[1u8,2u8];
    let exact = arguments(Some(valid),&expected,read);
    let reversed = arguments(Some(&[2u8,1u8]),&expected,read);
    let invalid = arguments(Some(&[1u8,0u8]),&expected,read);
    let extra = arguments(Some(&[1u8,2u8,2u8]),&expected,
        |_:&u8| -> (s:Option<&str>) requires false { None });
    let missing = arguments(None,&[],read);
    assert forall|i:int| 0 <= i < 2 implies
        #[trigger] field_match(&valid[i],expected[i]@,read,false) == false by {
        assert(i == 0 || i == 1);
    }
    assert(exact.is_ok()) by {
        if exact.is_err() {
            let i = choose|i:int| 0 <= i < 2 && #[trigger] field_match(&valid[i],expected[i]@,read,false);
            assert(!field_match(&valid[i],expected[i]@,read,false));
        }
    }
    assert(reversed matches Err(e) && e@ == "E_RELEASE_RECEIPT: original registered invocation differs"@);
    assert(invalid.is_err() && extra.is_err() && missing.is_err());
}

#[cfg(verus_keep_ghost)]
fn source_identity_checks_the_object_before_stdout(wrong:bool) {
    use policy::receipt::source_call;
    proof { reveal_strlit("pin"); reveal_strlit("changed"); }
    let out = source_call("git",Some(("HEAD^{tree}","pin")),
        |a:Vec<String>| -> (v:Result<(),String>)
            requires a.len()==3, a@[0]@=="git"@, a@[1]@=="rev-parse"@, a@[2]@=="HEAD^{tree}"@,
            ensures v == Ok(()), { Ok(()) },
        || -> (v:Result<String,String>)
            ensures v matches Ok(s) && s@ == (if wrong { "changed"@ } else { "pin"@ }),
        { if wrong { Ok("changed".to_string()) } else { Ok("pin".to_string()) } },
        || -> (v:Result<Vec<u8>,String>) requires false { Ok(vec![]) });
    assert(if wrong { out matches Err(e) && e@ == "E_RELEASE_RECEIPT: original source observation differs"@ }
           else { out == Ok(()) });
    let changed = source_call("git",Some(("HEAD","pin")),
        |a:Vec<String>| -> (v:Result<(),String>)
            requires a.len()==3, a@[2]@=="HEAD"@,
            ensures v matches Err(e) && e@=="argv"@, { Err("argv".to_string()) },
        || -> (v:Result<String,String>) requires false { Ok(String::new()) },
        || -> (v:Result<Vec<u8>,String>) requires false { Ok(vec![]) });
    assert(changed matches Err(e) && e@=="argv"@);
}

#[cfg(verus_keep_ghost)]
fn source_status_keeps_every_byte_and_original_read_error() {
    use policy::receipt::source_call;
    let command = |a:Vec<String>| -> (r:Result<(),String>)
        requires a.len()==4, a@[0]@=="g"@, a@[1]@=="status"@, a@[2]@=="--porcelain"@,
                 a@[3]@=="--untracked-files=normal"@,
        ensures r == Ok(()), { Ok(()) };
    let skip = || -> (v:Result<String,String>) requires false { Ok(String::new()) };
    let dirty = source_call("g",None,command,skip,|| -> (r:Result<Vec<u8>,String>)
        ensures r matches Ok(v) && v.len()==1 && v@[0]==10, { Ok(vec![10u8]) });
    let clean = source_call("g",None,command,skip,|| -> (r:Result<Vec<u8>,String>)
        ensures r matches Ok(v) && v.len()==0, { Ok(vec![]) });
    let failed = source_call("g",None,command,skip,|| -> (r:Result<Vec<u8>,String>)
        ensures r matches Err(e) && e@=="read"@, { Err("read".to_string()) });
    assert(dirty matches Err(e) && e@ == "E_RELEASE_RECEIPT: selected source has no original clean observation"@);
    assert(clean == Ok(()));
    assert(failed matches Err(e) && e@=="read"@);
}

#[cfg(verus_keep_ghost)]
fn recorded_build_selects_the_manifest_and_keeps_the_row(unit:&policy::recipe::Unit)
    requires unit is Build,
{
    use policy::receipt::unit_call;
    let result = unit_call(unit,
        |p:&'static str| -> (r:Result<(u8,Option<&str>),String>)
            requires p@=="build"@, ensures r==Ok((7u8,None)), { Ok((7,None)) },
        || -> (r:Result<String,String>) ensures r matches Ok(s) && s@=="cargo"@,
        { Ok("cargo".to_string()) },
        |_:&str| -> (r:Result<(String,&[String]),String>) requires false { Ok((String::new(),&[])) });
    assert(result matches Ok((k,a)) && k == 7 && a.len() == 6 && a@[0]@=="cargo"@
        && a@[1]@=="build"@ && a@[2]@=="--release"@ && a@[3]@=="--locked"@
        && a@[4]@=="--manifest-path"@ && (unit matches policy::recipe::Unit::Build{manifest,..} && a@[5]@ == manifest@));
}

#[cfg(verus_keep_ghost)]
fn verification_selects_the_operation_before_looking_up_its_tool(unit:&policy::recipe::Unit)
    requires unit is Verify,
{
    use policy::receipt::unit_call;
    let no_cargo = || -> (r:Result<String,String>) requires false { Ok(String::new()) };
    let no_action = |_:&str| -> (r:Result<(String,&[String]),String>) requires false { Ok((String::new(),&[])) };
    let missing = unit_call(unit,
        |p:&'static str| -> (r:Result<(u8,Option<&str>),String>)
            requires p@=="verification"@, ensures r matches Err(e) && e@=="missing"@,
        { Err("missing".to_string()) },no_cargo,no_action);
    let invalid = unit_call(unit,
        |p:&'static str| -> (r:Result<(u8,Option<&str>),String>)
            requires p@=="verification"@, ensures r==Ok((1u8,None)), { Ok((1,None)) },
        no_cargo,no_action);
    assert(missing matches Err(e) && e@=="missing"@);
    assert(invalid matches Err(e) && e@=="E_RELEASE_RECEIPT: original verification operation differs"@);
    let op = unit.operation();
    let options = ["a b".to_string()];
    let matched = unit_call(unit,
        |p:&'static str| -> (r:Result<(u8,Option<&str>),String>)
            requires p@=="verification"@, ensures r==Ok((3u8,op)), { Ok((3,op)) },
        no_cargo,
        |key:&str| -> (r:Result<(String,&[String]),String>)
            requires (unit matches policy::recipe::Unit::Verify{operation,..} && key@ == operation@),
            ensures r matches Ok((path,args)) && path@=="check"@ && args@==options@,
        { Ok(("check".to_string(),&options)) });
    assert(matched matches Ok((k,a)) && k==3 && a.len()==2 && a@[0]@=="check"@ && a@[1]@=="a b"@);
}

#[cfg(verus_keep_ghost)]
fn receipt_source_requires_the_final_clean_file() {
    use policy::receipt::check_source;
    proof {
        reveal_strlit("source-identity"); reveal_strlit("source-tree"); reveal_strlit("source-final");
        reveal_strlit("tree-final"); reveal_strlit("source-clean"); reveal_strlit("source-clean-final");
    }
    let out = check_source("head","tree",
        |name:&'static str, expected:Option<(&'static str,&str)>| -> (r:Result<(),String>)
            ensures if name@ == "source-clean-final"@ && expected.is_none() {
                r matches Err(e) && e@ == "dirty"@
            } else { r == Ok(()) }
            {
                if policy::same_text(name,"source-clean-final") && expected.is_none() {
                    Err("dirty".to_string())
                } else { Ok(()) }
            });
    assert(out matches Err(e) && e@ == "dirty"@);
}

#[cfg(verus_keep_ghost)]
fn receipt_checks_both_recomputed_selections() {
    use policy::receipt::selection_matches;
    let a = ToolField(1);
    let b = ToolField(2);
    let same = selection_matches(&a,&a,&b,|| -> (v:ToolField) ensures v.0 == 2 { ToolField(2) });
    let units = selection_matches(&a,&b,&b,|| -> (v:ToolField) requires false { ToolField(2) });
    let frontend = selection_matches(&a,&a,&b,|| -> (v:ToolField) ensures v.0 == 1 { ToolField(1) });
    assert(same && !units && !frontend);
}

#[cfg(verus_keep_ghost)]
fn staging_uses_only_the_resolved_asset_and_keeps_both_paths(row:&policy::recipe::StageRow)
    requires row.asset@ == "tool"@, row.source@ == "src"@, row.destination@ == "dst"@,
{
    use policy::receipt::{Consumption, StagedFile, staging_assets, expected_pair};
    proof { reveal_strlit("tool"); reveal_strlit("other"); reveal_strlit("src"); reveal_strlit("dst"); }
    let value = 8u8;
    let other = 3u8;
    let rows = [
        Consumption { producer:"tool", asset:"other", lineage:&other, selection:&value,
            used:None,selected:None },
        Consumption { producer:"other", asset:"tool", lineage:&value, selection:&other,
            used:None,selected:None },
    ];
    let assets = staging_assets(&rows);
    proof { reveal_with_fuel(policy::receipt::asset_prefix, 3); }
    assert(assets@["tool"@] == &value);
    let pair = expected_pair(&assets,row,|v:&u8| -> (r:Option<StagedFile>)
        requires *v == 8,
        ensures r matches Some(f) && f.path@ == "src"@ && f.clear
            && f.digest == Some("hash") && f.mode == Some(493u64) && f.size == Some(9u64),
        { Some(StagedFile{path:"src",clear:true,digest:Some("hash"),mode:Some(493),size:Some(9)}) });
    assert(pair matches Ok(Some(p)) && p[0].path@ == "src"@ && p[1].path@ == "dst"@
        && p[1].digest == Some("hash") && p[1].mode == Some(493u64) && p[1].size == Some(9u64) && p[1].clear);
    let empty = staging_assets::<u8>(&[]);
    let skipped = expected_pair(&empty,row,|_:&u8| -> (r:Option<StagedFile>) requires false {None});
    assert(skipped == Ok(None));
    let missing = expected_pair(&assets,row,|_:&u8| -> (r:Option<StagedFile>) ensures r == None {None});
    assert(missing matches Err(e) && e@ == "E_RELEASE_RECEIPT: selected build source differs from staging"@);
}

#[cfg(verus_keep_ghost)]
fn expected_source_needs_its_registered_path_and_a_clear_identity(row:&policy::recipe::StageRow, changed:bool)
    requires row.asset@ == "tool"@, row.source@ == "src"@,
{
    use policy::receipt::{Consumption, StagedFile, staging_assets, expected_pair};
    proof { reveal_strlit("src"); reveal_strlit("dst"); }
    let value = 1u8;
    let assets = staging_assets(&[Consumption {producer:"job",asset:"tool",lineage:&value,
        selection:&value,used:None,selected:None}]);
    let result = expected_pair(&assets,row,|_:&u8| -> (r:Option<StagedFile>)
        ensures r matches Some(f) && f.clear == changed && f.path@ == (if changed {"dst"@} else {"src"@}),
        { Some(StagedFile {path:if changed {"dst"} else {"src"},clear:changed,
            digest:None,size:None,mode:None}) });
    assert(result matches Err(e) && e@ == "E_RELEASE_RECEIPT: selected build source differs from staging"@);
}

#[cfg(verus_keep_ghost)]
fn only_the_plan_collapses_repeated_paths() {
    use policy::receipt::{StagedFile,distinct_paths,observed_files};
    proof { reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("c"); }
    let first = StagedFile {path:"a",digest:None,size:Some(1u64),mode:None,clear:true};
    let second = StagedFile {path:"a",digest:None,size:Some(2u64),mode:None,clear:true};
    let b = StagedFile {path:"b",digest:None,size:None,mode:None,clear:true};
    let c = StagedFile {path:"c",digest:None,size:None,mode:None,clear:true};
    let plan = distinct_paths(vec![first,second,b,c,c]);
    proof { reveal_with_fuel(policy::receipt::plan_prefix, 6); }
    assert(plan@ == seq![second,b,c]);
    let rows = [first,second,b,c,c];
    let read = |file:&StagedFile<'static>| -> (r:Option<StagedFile>)
        ensures r == Some(*file) { Some(*file) };
    let files = observed_files(Some(&rows),read);
    assert forall|p:Seq<StagedFile>,bad:Option<StagedFile>|
        !(#[trigger] policy::receipt::bad_path(&rows,read,p,bad)) by {
        if p.len() < 5 {
            let file = rows@[p.len() as int];
            assert(file.path@.len() == 1);
            assert(read.ensures((&file,),bad) ==> bad == Some(file));
        }
    }
    assert(files is Ok);
    assert forall|i:int| 0 <= i < 5 implies #[trigger] files.unwrap()@[i] == rows@[i] by {
        assert(read.ensures((&rows@[i],),Some(files.unwrap()@[i])));
    }
    assert(files.unwrap()@ =~= seq![first,second,b,c,c]);
}

#[cfg(verus_keep_ghost)]
fn staged_vector_and_path_diagnostics_are_distinct(absent:bool) {
    use policy::receipt::{StagedFile,observed_files};
    proof { reveal_strlit(""); }
    let missing = observed_files(None,|_:&u8| -> (r:Option<StagedFile>) { None });
    assert(missing matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing staging file vector"@);
    let rows = [1u8];
    let read = |_:&u8| -> (r:Option<StagedFile>)
        ensures if absent { r == None } else { r matches Some(f) && f.path@ == ""@ },
        { if absent { None } else { Some(StagedFile{path:"",clear:true,digest:None,size:None,mode:None}) } };
    let invalid = observed_files(Some(&rows),read);
    if let Ok(values) = &invalid {
        assert(read.ensures((&rows@[0],),Some(values@[0])));
        assert(values@[0].path@.len() > 0);
    }
    assert(invalid matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing path"@);
}

#[cfg(verus_keep_ghost)]
fn consumption_accepts_only_the_verifiers_operation(swapped:bool) {
    use policy::receipt::{check_consumption, Consumption, StagedFile, Observation};
    proof { reveal_strlit("check"); reveal_strlit("other"); }
    let op = if swapped { "other" } else { "check" };
    let checked = check_consumption(Ok((op,Vec::new())),Some(0),Some(0),Some(&[1u8,2,3]),
        |rows:Vec<Consumption<ToolField>>| -> (r:Result<Vec<StagedFile>,String>)
            requires rows.len() == 0,
            ensures r matches Ok(v) && v.len() == 0 { Ok(Vec::new()) },
        |_:&[u8]| -> (r:Result<Vec<Observation>,String>)
            ensures r matches Ok(v) && v.len() == 3
                && v@[0].phase == Some("staged") && v@[0].null_operation
                && v@[1].phase == Some("before-verification") && v@[1].operation == Some("check")
                && v@[2].phase == Some("after-verification") && v@[2].operation == Some("check")
                && forall|i:int| 0 <= i < 3 ==> v@[i].matches == Some(true) && v@[i].files.len() == 0,
            {
                Ok(vec![
                    Observation { phase:Some("staged"), matches:Some(true),
                        operation:None, null_operation:true, files:Vec::new() },
                    Observation { phase:Some("before-verification"), matches:Some(true),
                        operation:Some("check"), null_operation:false, files:Vec::new() },
                    Observation { phase:Some("after-verification"), matches:Some(true),
                        operation:Some("check"), null_operation:false, files:Vec::new() },
                ])
            });
    if swapped {
        assert(checked matches Err(e) && e@ == "E_RELEASE_RECEIPT: verification staging phase, file membership or identity differs"@);
    } else { assert(checked == Ok(())); }
}

#[cfg(verus_keep_ghost)]
fn consumption_looks_up_the_asset_and_the_producer_separately(build:&policy::recipe::Unit)
    requires build matches policy::recipe::Unit::Build{asset,..} && asset@ == "tool"@,
{
    use policy::receipt::{Lookups,resolve_need};
    use policy::recipe::Unit;
    let lineage = ToolField(11);
    let choice = ToolField(22);
    let name = "builder".to_string();
    let facts = Lookups {
        unit: |_:&str| -> (r:Result<&Unit,String>) ensures r == Ok(build) { Ok(build) },
        lineage: |_:&str| -> (r:Option<(&ToolField,&ToolField)>)
            ensures r == Some((&lineage,&choice)) { Some((&lineage,&choice)) },
        used: |key:&str| -> (r:Option<(&str,&ToolField)>)
            ensures if key@ == "tool"@ { r == Some(("tool",&lineage)) } else { r == None }
            { if policy::same_text(key,"tool") { Some(("tool",&lineage)) } else { None } },
        selected: |key:&str| -> (r:Option<(&str,&ToolField)>)
            ensures if key@ == "builder"@ { r == Some(("builder",&choice)) } else { r == None }
            { if policy::same_text(key,"builder") { Some(("builder",&choice)) } else { None } },
    };
    let row = resolve_need(&facts,&name);
    assert(row matches Ok(v) && v.producer@ == "builder"@ && v.asset@ == "tool"@
        && v.lineage.0 == 11 && v.selection.0 == 22
        && v.used == Some(("tool",&lineage)) && v.selected == Some(("builder",&choice)));
}

#[cfg(verus_keep_ghost)]
fn consumption_returns_the_first_recipe_error() {
    use policy::receipt::{Lookups, Consumption, resolve_inputs, resolved_prefix, resolved};
    use policy::recipe::Unit;
    let needs = vec!["z".to_string(),"a".to_string()];
    let verify = Unit::Verify { id:String::new(), operation:"check".to_string(),
        rust_toolchain:false, needs, handoff:String::new() };
    let facts = Lookups {
        unit: |id:&str| -> (r:Result<&Unit,String>)
            ensures r matches Err(e) && e@ == id@
            { Err(id.to_string()) },
        lineage: |_:&str| -> (r:Option<(&ToolField,&ToolField)>) ensures r == None { None },
        used: |_:&str| -> (r:Option<(&str,&ToolField)>) ensures r == None { None },
        selected: |_:&str| -> (r:Option<(&str,&ToolField)>) ensures r == None { None },
    };
    let result = resolve_inputs(&verify,&facts);
    assert forall|p:Seq<Consumption<ToolField>>| #[trigger] resolved_prefix(&facts,needs@,p)
        implies p.len() == 0 by {
        if p.len() > 0 { assert(resolved(&facts,&needs@[0],Ok(p[0]))); }
    }
    if let Ok((_,rows)) = &result {
        assert(resolved_prefix(&facts,needs@,rows@));
    }
    assert(result matches Err(e) && e@ == "z"@);
}

#[cfg(verus_keep_ghost)]
fn consumption_delivers_lookup_then_mapping_then_staging_errors() {
    use policy::receipt::{check_consumption, Consumption, StagedFile, Observation};
    let never = |_:Vec<Consumption<ToolField>>| -> (r:Result<Vec<StagedFile>,String>)
        requires false { Ok(Vec::new()) };
    let skipped = |_:&[u8]| -> (r:Result<Vec<Observation>,String>)
        requires false { Ok(Vec::new()) };
    let failed = check_consumption(Err("unit".to_string()),None,None,None,never,skipped);
    assert(failed matches Err(e) && e@ == "unit"@);
    let wrong = check_consumption(Ok(("op",Vec::new())),Some(0),Some(1),None,never,skipped);
    assert(wrong matches Err(e)
        && e@ == "E_RELEASE_RECEIPT: selected binary or producer lineage changed after verification"@);
    let missing = check_consumption(Ok(("op",Vec::new())),Some(0),Some(0),None,never,skipped);
    assert(missing matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing consumer staging observations"@);
    let files = check_consumption(Ok(("op",Vec::new())),Some(0),Some(0),Some(&[9u8]),
        |_:Vec<Consumption<ToolField>>| -> (r:Result<Vec<StagedFile>,String>)
            ensures r matches Err(e) && e@ == "source"@ { Err("source".to_string()) },skipped);
    assert(files matches Err(e) && e@ == "source"@);
    let decode = check_consumption(Ok(("op",Vec::new())),Some(0),Some(0),Some(&[9u8]),
        |_:Vec<Consumption<ToolField>>| -> (r:Result<Vec<StagedFile>,String>)
            ensures r matches Ok(v) && v.len() == 0 { Ok(Vec::new()) },
        |bytes:&[u8]| -> (r:Result<Vec<Observation>,String>)
            requires bytes.len() == 1 && bytes@[0] == 9,
            ensures r matches Err(e) && e@ == "decode"@ { Err("decode".to_string()) });
    assert(decode matches Err(e) && e@ == "decode"@);
}

#[cfg(verus_keep_ghost)]
fn verifier_checks_every_producer_and_asset() {
    use policy::receipt::{Consumption, associated, verifier_inputs};
    proof {
        reveal_strlit("a"); reveal_strlit("second");
        reveal_strlit("job"); reveal_strlit("other");
    }
    let first = ToolField(1);
    let second = ToolField(2);
    let choice = ToolField(3);
    let mut rows = [
        Consumption { asset:"a", producer:"job", lineage:&first, selection:&first,
            used:Some(("a",&first)), selected:Some(("job",&first)) },
        Consumption { asset:"second", producer:"other", lineage:&second, selection:&choice,
            used:Some(("second",&second)), selected:Some(("other",&choice)) },
    ];
    let pass = verifier_inputs(&rows,Some(2),Some(2));
    assert(pass);
    let extra = verifier_inputs(&rows,Some(3),Some(2));
    let missing = verifier_inputs(&rows,Some(2),None);
    assert(!extra && !missing);
    rows[1].used = Some(("second",&first));
    let swapped = verifier_inputs(&rows,Some(2),Some(2));
    assert(!associated(&rows@[1]));
    assert(!swapped);
    rows[1].used = Some(("a",&second));
    let key = verifier_inputs(&rows,Some(2),Some(2));
    assert(!associated(&rows@[1]));
    assert(!key);
    rows[1].used = Some(("second",&second));
    rows[1].selected = Some(("job",&choice));
    let job = verifier_inputs(&rows,Some(2),Some(2));
    assert(!associated(&rows@[1]));
    assert(!job);
    rows[1].selected = Some(("other",&first));
    let selection = verifier_inputs(&rows,Some(2),Some(2));
    assert(!associated(&rows@[1]));
    assert(!selection);
    rows[1].selected = None;
    let absent = verifier_inputs(&rows,Some(2),Some(2));
    assert(!associated(&rows@[1]));
    assert(!absent);
}

#[cfg(verus_keep_ghost)]
fn compiler_fingerprint_keeps_direct_tools_and_resolves_each_proxy() {
    use policy::receipt::compiler_pair;
    let x = ToolField(1);
    let y = ToolField(2);
    let z = ToolField(3);
    let proxy = (&x,&x,&x);
    let cargo = (&y,&y,&y);
    let rustc = (&z,&z,&z);
    let direct = (&x,&x,&z);
    let both = compiler_pair(proxy,proxy,proxy,cargo,rustc);
    assert(both == (cargo,rustc));
    let mixed = compiler_pair(proxy,direct,proxy,cargo,rustc);
    assert(mixed == (direct,rustc));
}

#[cfg(verus_keep_ghost)]
fn collector_compares_values_but_returns_file_bytes(mismatch:bool, invalid:bool) {
    use policy::execution::checked_dependencies;
    let raw = [1u8,2u8];
    let current:&[u8] = &[3u8];
    let out = checked_dependencies("metadata",&raw,
        |b:&[u8]| -> (r:Result<ToolField,String>)
            requires b@ == raw@ || b@ == current@,
            ensures if b@ == raw@ || !invalid {
                r == Ok(ToolField(if b@ == raw@ || !mismatch {7u8} else {8u8}))
            } else { r matches Err(e) && e@ == "needs JSON"@ }
            {
                if b.len() == 2 { Ok(ToolField(7)) }
                else if invalid { Err("needs JSON".to_string()) }
                else { Ok(ToolField(if mismatch {8} else {7})) }
            },
        |name:&str| -> (r:Result<&[u8],String>)
            requires name@ == "CHRONO_RELEASE_DEPENDENCIES"@,
            ensures r == Ok(current)
            { Ok(current) });
    if invalid {
        assert(out matches Err(e) && e@ == "needs JSON"@);
    } else if mismatch {
        assert(out matches Err(e) && e@ ==
            "E_RELEASE_EXECUTION: native current dependency metadata differs from selected downloads"@);
    } else {
        assert(out matches Ok((source,bytes)) && source@ == "metadata"@ && bytes@ == seq![1u8,2u8]);
    }
}

#[cfg(verus_keep_ghost)]
fn dependency_file_error_precedes_needs(bad_file:bool) {
    use policy::execution::checked_dependencies;
    let raw = [8u8];
    let out = checked_dependencies("file",&raw,
        |b:&[u8]| -> (r:Result<ToolField,String>)
            requires b@ == raw@,
            ensures if bad_file { r matches Err(e) && e@ == "file JSON"@ } else { r == Ok(ToolField(1)) }
            { if bad_file { Err("file JSON".to_string()) } else { Ok(ToolField(1)) } },
        |_:&str| -> (r:Result<&[u8],String>)
            requires !bad_file,
            ensures r matches Err(e) && e@ == "binding"@ { Err("binding".to_string()) });
    assert(out matches Err(e) && e@ == if bad_file {"file JSON"@} else {"binding"@});
}

#[cfg(verus_keep_ghost)]
fn dependency_declaration_requires_the_same_flushed_file(fault:u8) {
    use policy::execution::retain_dependencies;
    let raw = [3u8,4u8];
    let bytes:&[u8] = &raw;
    let checked = if fault == 0 { Err("mismatch".to_string()) } else { Ok(("path",bytes)) };
    let result = retain_dependencies(checked,
        |name:&str| -> (r:Result<u8,String>)
            requires fault != 0 && name@ == "dependency-file.json"@,
            ensures if fault == 1 { r matches Err(e) && e@ == "create"@ } else { r == Ok(12) }
            { if fault == 1 { Err("create".to_string()) } else { Ok(12) } },
        |f:&u8,b:&[u8]| -> (r:Result<(),String>)
            requires fault >= 2 && *f == 12 && b@ == seq![3u8,4u8],
            ensures if fault == 2 { r matches Err(e) && e@ == "write"@ } else { r == Ok(()) }
            { if fault == 2 { Err("write".to_string()) } else { Ok(()) } },
        |f:&u8| -> (r:Result<(),String>)
            requires fault >= 3 && *f == 12,
            ensures if fault == 3 { r matches Err(e) && e@ == "flush"@ } else { r == Ok(()) }
            { if fault == 3 { Err("flush".to_string()) } else { Ok(()) } },
        |src:&str,dst:&str,b:&[u8]|
            requires fault >= 4 && src@ == "path"@ && dst@ == "dependency-file.json"@
                && b@ == seq![3u8,4u8] { });
    if fault < 4 {
        assert(result matches Err(e) && e@ == match fault {
            0 => "mismatch"@, 1 => "create"@, 2 => "write"@, _ => "flush"@,
        });
    } else {
        assert(result == Ok(()));
    }
}

#[cfg(verus_keep_ghost)]
fn selected_job_is_distinct_from_the_recipe_key<'a>(unit:&'a policy::recipe::Unit, retained:bool) {
    use policy::execution::{selected_source,unit_id};
    let pick = |id:&str| -> (p:(u8,&'a str))
        requires id@ == unit_id(*unit),
        ensures p.0 == 31 && p.1@ == "compile"@ { (31,"compile") };
    let from_job = selected_source(unit,Some(4u8),pick,
        |map:u8,job:&str| -> (o:Option<u8>)
        requires map == 4 && job@ == "compile"@,
        ensures o == if retained { Some(23u8) } else { None }
        { if retained { Some(23) } else { None } });
    assert(from_job == (31u8,if retained { Some(23u8) } else { None }));
    let ordinary = selected_source(unit,None,pick,
        |_:u8,_:&str| -> (o:Option<u8>) requires false { None });
    assert(ordinary == (31u8,None));
}

#[cfg(verus_keep_ghost)]
fn selected_build_projects_the_imported_original(unit:&policy::recipe::Unit, prior:bool, failed:bool)
    requires unit is Build,
{
    use policy::execution::{read_selected,SelectedInput,unit_id};
    use policy::recipe::Unit;
    let mut phase = String::new();
    let unavailable = |_:&Unit,_:u8| -> (r:Result<u8,String>) requires false { Ok(0) };
    let out = read_selected(unit,&mut phase,(3u8,if prior {Some(8u8)} else {None}),
        |row:&Unit,s:u8| -> (r:Result<u8,String>)
            requires !prior && row == unit && s == 3,
            ensures if failed { r matches Err(e) && e@ == "archive"@ } else { r == Ok(19) }
            { if failed { Err("archive".to_string()) } else { Ok(19) } },
        |row:&Unit,o:u8| -> (r:Result<u8,String>)
            requires prior && row == unit && o == 8,
            ensures if failed { r matches Err(e) && e@ == "member"@ } else { r == Ok(21) }
            { if failed { Err("member".to_string()) } else { Ok(21) } },
        unavailable,unavailable,
        |b:u8| -> (parts:(u8,String,u8))
            requires !failed && b == if prior {21u8} else {19u8},
            ensures parts.0 == b && parts.1@ == "tool"@ && parts.2 == 7
            { (b,"tool".to_string(),7) },
        |v:&u8| -> (key:Option<u8>)
            requires !failed && *v == if prior {21u8} else {19u8},
            ensures key == Some(*v) { Some(*v) });
    assert(phase@ == "selected-build:"@ + unit_id(*unit));
    if failed {
        assert(out matches Err(e) && e@ == if prior {"member"@} else {"archive"@});
    } else {
        assert(out matches Ok((SelectedInput::Build(v,a,l),Some(k)))
            && a@ == "tool"@ && l == 7 && k == v && v == if prior {21u8} else {19u8});
    }
}

#[cfg(verus_keep_ghost)]
fn selected_verifier_uses_its_own_key(unit:&policy::recipe::Unit, prior:bool, failed:bool)
    requires unit is Verify,
{
    use policy::execution::{read_selected,SelectedInput,unit_id};
    use policy::recipe::Unit;
    let mut phase = String::new();
    let unavailable = |_:&Unit,_:u8| -> (r:Result<u8,String>) requires false { Ok(0) };
    let out = read_selected(unit,&mut phase,(3u8,if prior {Some(8u8)} else {None}),
        unavailable,unavailable,
        |row:&Unit,s:u8| -> (r:Result<u8,String>)
            requires !prior && row == unit && s == 3,
            ensures if failed { r matches Err(e) && e@ == "receipt"@ } else { r == Ok(11) }
            { if failed { Err("receipt".to_string()) } else { Ok(11) } },
        |row:&Unit,o:u8| -> (r:Result<u8,String>)
            requires prior && row == unit && o == 8,
            ensures if failed { r matches Err(e) && e@ == "attempt"@ } else { r == Ok(28) }
            { if failed { Err("attempt".to_string()) } else { Ok(28) } },
        |_:u8| -> (parts:(u8,String,u8)) requires false { (0,String::new(),0) },
        |v:&u8| -> (key:Option<u8>)
            requires !failed && *v == if prior {28u8} else {11u8},
            ensures key == if prior {None} else {Some(37u8)}
            { if prior {None} else {Some(37)} });
    assert(phase@ == "selected-verification:"@ + unit_id(*unit));
    if failed {
        assert(out matches Err(e) && e@ == if prior {"attempt"@} else {"receipt"@});
    } else if prior {
        assert(out == Ok((SelectedInput::Verification(28u8),None)));
    } else {
        assert(out == Ok((SelectedInput::Verification(11u8),Some(37u8))));
    }
}

#[cfg(verus_keep_ghost)]
fn consumption_checks_only_verifiers_and_records_keep_the_unit(unit:&policy::recipe::Unit) {
    use policy::execution::{check_selected,record_selected,SelectedInput,unit_id};
    let build:SelectedInput<u8,u8> = SelectedInput::Build(3,"tool".to_string(),17);
    let denied = check_selected(&build,2u8,
        |_:&u8,_:u8| -> (r:Result<(),String>) requires false { Ok(()) });
    assert(denied matches Err(e) && e@ == "E_RELEASE_EXECUTION: expected verification unit"@);
    let first = record_selected(unit,build,4u8,
        |report:u8,name:String,lineage:u8|
            requires report == 4 && name@ == "tool"@ && lineage == 17 { },
        |_:u8,_:&str,_:&u8| requires false { });
    assert(first.0@ == unit_id(*unit) && first.1 == 3);
    let item:SelectedInput<u8,u8> = SelectedInput::Verification(8);
    let bad = check_selected(&item,9u8,
        |v:&u8,a:u8| -> (r:Result<(),String>)
            requires *v == 8 && a == 9, ensures r matches Err(e) && e@ == "staging"@
            { Err("staging".to_string()) });
    assert(bad matches Err(e) && e@ == "staging"@);
    let ok = check_selected(&item,5u8,
        |v:&u8,a:u8| -> (r:Result<(),String>)
            requires *v == 8 && a == 5, ensures r == Ok(()) { Ok(()) });
    assert(ok == Ok(()));
    let second = record_selected(unit,item,6u8,
        |_:u8,_:String,_:u8| requires false { },
        |report:u8,id:&str,v:&u8| requires report == 6 && id@ == unit_id(*unit) && *v == 8 { });
    assert(second.0@ == unit_id(*unit) && second.1 == 8);
}

#[cfg(verus_keep_ghost)]
proof fn only_selected_builds_supply_keys(build:policy::recipe::Unit,
    verifier:policy::recipe::Unit, other:policy::recipe::Unit,
    keys:Set<Seq<char>>, a:ToolField,b:ToolField)
    requires
        (build matches policy::recipe::Unit::Build{id,..} && keys.contains(id@)),
        (other matches policy::recipe::Unit::Build{id,..} && !keys.contains(id@)),
        (verifier matches policy::recipe::Unit::Verify{rust_toolchain:true,..}),
        a.0 != b.0,
{
    use policy::execution::{required,conflict};
    assert(required(build,keys,true));
    assert(!required(other,keys,true));
    assert(!required(verifier,keys,true));
    assert(required(verifier,keys,false));
    assert(conflict(build,None,Some(a)).is_none());
    assert(conflict(build,Some(a),None).is_some());
    assert(conflict(build,Some(a),Some(b)) == Some("E_RELEASE_EXECUTION: selected producer toolchain versions differ"@));
    assert(conflict(verifier,Some(a),Some(b)) == Some("E_RELEASE_EXECUTION: selected verification toolchain differs from producers"@));
}

#[cfg(verus_keep_ghost)]
proof fn failed_package_keeps_the_after_snapshot_and_original_exit<F,T,S>(
    stage:S, last:S, argv:Vec<String>, error:String)
{
    use policy::execution::{attempted, Event};
    let log:Seq<Event<F,T,S>> = Seq::empty();
    let after=log.push(Event::Run("package"@,argv,None,Err(error)))
        .push(Event::Observe(stage,"after-package"@,None,false,last))
        .push(Event::Save(last));
    assert(attempted(log,stage,argv,None,after,Err(error)));
}

#[cfg(verus_keep_ghost)]
proof fn changed_package_input_stops_before_plan<F,T,S>(stage:S, bad:S, error:String)
    requires error@ == "E_RELEASE_EXECUTION: changed consumer before package"@,
{
    use policy::execution::{consumed,Event};
    let log:Seq<Event<F,T,S>> = Seq::empty();
    let after=log.push(Event::Observe(stage,"before-package"@,None,false,bad)).push(Event::Save(bad));
    assert(consumed(log,stage,None,after,Err(error)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn component_recovery_checks_the_entrypoint_paths_and_copied_bytes() {
    proof {
        reveal_strlit("--select-preview"); reveal_strlit("--plan-preview");
        reveal_strlit("bin"); reveal_strlit("other"); reveal_strlit("report"); reveal_strlit("old");
        reveal_strlit("executable.tar"); reveal_strlit("other.tar"); reveal_strlit("digest");
        assert("--plan-preview"@.len() != "--select-preview"@.len());
        assert("other"@.len() != "bin"@.len());
        assert("old"@.len() != "report"@.len());
        assert("other.tar"@.len() != "executable.tar"@.len());
        assert("other"@.len() != "digest"@.len());
    }
    expect_recipe(command::select_preview_command("--select-preview"));
    expect_recipe(!command::select_preview_command("--plan-preview"));
    expect_recipe(policy::frontend::artifact_paths("bin", "bin", "report", "report", "executable.tar"));
    expect_recipe(!policy::frontend::artifact_paths("other", "bin", "report", "report", "executable.tar"));
    expect_recipe(!policy::frontend::artifact_paths("bin", "bin", "old", "report", "executable.tar"));
    expect_recipe(!policy::frontend::artifact_paths("bin", "bin", "report", "report", "other.tar"));
    expect_recipe(policy::staging::copied_member("digest", "digest", 8, 8));
    expect_recipe(!policy::staging::copied_member("other", "digest", 8, 8));
    expect_recipe(!policy::staging::copied_member("digest", "digest", 7, 8));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn preview_reuse_binds_the_original_landing_base() {
    proof { reveal_strlit("base"); reveal_strlit("earlier"); assert("base"@.len() != "earlier"@.len()); }
    expect_recipe(policy::recipe::preview::matching_predecessor(true, "base", "base"));
    expect_recipe(!policy::recipe::preview::matching_predecessor(false, "base", "base"));
    expect_recipe(!policy::recipe::preview::matching_predecessor(true, "earlier", "base"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn milestone_release_selection_keeps_first_tie_and_last_final() {
    use policy::roadmap::{ReleaseFacts, Selection, select_release, event_or_newest};
    proof { reveal_strlit(""); reveal_strlit("event"); }
    let preview = ReleaseFacts { tag: &[118u8,49,45,112], date: &[50u8], draft: false, preview: true };
    let stable = ReleaseFacts { tag: &[118u8,49], date: &[49u8], draft: false, preview: false };
    let draft = ReleaseFacts { tag: &[118u8,49,45,100], date: &[50u8], draft: true, preview: true };
    let rows = [draft, stable, preview, preview, stable];
    proof {
        reveal_with_fuel(policy::roadmap::later, 3);
        assert(policy::roadmap::later(preview.date@,stable.date@,0));
        assert(!policy::roadmap::later(preview.date@,preview.date@,0));
        assert(!policy::roadmap::later(stable.date@,preview.date@,0));
        assert(policy::roadmap::marker_at(preview.tag@, stable.tag@, 0)) by {
            assert(preview.tag@.subrange(0,2) =~= stable.tag@);
        }
        reveal_with_fuel(policy::roadmap::choice, 7); reveal_with_fuel(policy::roadmap::later, 2); }
    expect_recipe(select_release(&rows, Selection::Newest) == Some(2));
    expect_recipe(select_release(&rows, Selection::Preview(&[118u8,49])) == Some(2));
    expect_recipe(select_release(&rows, Selection::Final(&[118u8,49])) == Some(4));
    expect_recipe(select_release(&rows, Selection::Preview(&[118u8,49,48])).is_none());
    expect_recipe(select_release(&[], Selection::Newest).is_none());
    expect_recipe(event_or_newest(Some("event"), None).is_some());
    expect_recipe(event_or_newest(Some(""), None).is_none());
}

#[cfg(verus_keep_ghost)]
fn roadmap_fixed_and_rolling_targets_use_different_sources() {
    use policy::roadmap::version_target;
    let fixed = version_target(0u8, Some("1.0.0"), false,
        |_:u8, _:&'static str| -> (r:Result<(u8,Option<String>),String>)
            requires false { Ok((2,None)) },
        |_:u8, _:&'static str, _:&str, _:Option<String>| -> (r:Result<(u8,String),String>)
            requires false { Err("unexpected".to_string()) });
    assert(fixed is Ok && fixed->Ok_0.0 == 0
        && fixed->Ok_0.1.unwrap()@ == "v"@ + "1.0.0"@);
    let malformed = version_target(0u8, Some("1.0.0"), true,
        |c:u8, cmd:&'static str| -> (r:Result<(u8,Option<String>),String>)
            requires c == 0 && cmd@ == "template-latest-stable-v1"@,
            ensures r is Err && r->Err_0@ == "missing flag"@ { Err("missing flag".to_string()) },
        |_:u8, _:&'static str, _:&str, _:Option<String>| -> (r:Result<(u8,String),String>)
            requires false { Err("unexpected".to_string()) });
    assert(malformed is Err && malformed->Err_0@ == "missing flag"@);
    let rolling = version_target(0u8, Some("1.0.0"), true,
        |c:u8, cmd:&'static str| -> (r:Result<(u8,Option<String>),String>)
            requires c == 0 && cmd@ == "template-latest-stable-v1"@,
            ensures r is Ok && r->Ok_0.0 == 1 && r->Ok_0.1 is Some
                && r->Ok_0.1.unwrap()@ == "v1.2.9"@
        { Ok((1,Some("v1.2.9".to_string()))) },
        |c:u8, cmd:&'static str, floor:&str, tag:Option<String>| -> (r:Result<(u8,String),String>)
            requires c == 1 && cmd@ == "template-next-version-v1"@ && floor@ == "1.0.0"@
                && tag is Some && tag.unwrap()@ == "v1.2.9"@,
            ensures r is Ok && r->Ok_0.0 == 2 && r->Ok_0.1@ == "1.2.10"@
        { Ok((2,"1.2.10".to_string())) });
    assert(rolling is Ok && rolling->Ok_0.0 == 2 && rolling->Ok_0.1 is Some
        && rolling->Ok_0.1.unwrap()@ == "v"@ + "1.2.10"@);
}

#[cfg(verus_keep_ghost)]
fn roadmap_failed_links_do_not_decode_milestones() {
    let failed = policy::roadmap::decode_catalog(0u8, 9u8, 7u8,
        |c:u8, cmd:&'static str, rows:u8| -> (r:Result<(u8,u8),String>)
            requires c == 0 && cmd@ == "roadmap-v1"@ && rows == 9,
            ensures r is Err && r->Err_0@ == "missing link"@
        { Err("missing link".to_string()) },
        |_:u8, _:&'static str, _:u8| -> (r:Result<(u8,u8),String>)
            requires false { Ok((1,7)) });
    assert(failed is Err && failed->Err_0@ == "missing link"@);
}

#[cfg(verus_keep_ghost)]
fn roadmap_unchanged_refresh_skips_patch_and_changed_refresh_propagates_rejection() {
    use policy::roadmap::{client::Method, refresh_if_changed};
    let same = refresh_if_changed(10, true, 0, "text", "text", "closed",
        |_:Method, _:&'static str, _:&str| -> (r:Result<(),String>) requires false { Ok(()) });
    assert(same == Ok(()));
    proof { reveal_strlit("text"); reveal_strlit(""); }
    let changed = refresh_if_changed(30, true, 2, "", "text", "open",
        |method:Method, state:&'static str, description:&str| -> (r:Result<(),String>)
            requires method == Method::UpdateMilestone(30) && state@ == "open"@ && description@ == "text"@,
            ensures r is Err && r->Err_0@ == "denied"@
        { Err("denied".to_string()) });
    assert(changed is Err && changed->Err_0@ == "denied"@);
}

#[cfg(verus_keep_ghost)]
fn roadmap_keeps_duplicates_and_rows_across_empty_pages() {
    use policy::roadmap::client::{flatten_pages, page_rows};
    let pages = vec![vec![2u8, 2u8], vec![], vec![4u8]];
    let rows = flatten_pages(pages);
    proof {
        reveal_with_fuel(page_rows, 4);
        assert(rows@ =~= seq![2u8, 2u8, 4u8]);
    }
}

#[cfg(verus_keep_ghost)]
fn roadmap_assignment_requires_a_destination() {
    use policy::roadmap::{client::Method, assign_issue};
    let error = assign_issue(31, Err("no milestone".to_string()),
        |_:Method, _:u64| -> (r:Result<(),String>) requires false { Ok(()) });
    assert(error is Err && error->Err_0@ == "no milestone"@);
    let rejected = assign_issue(31, Ok(9),
        |method:Method, number:u64| -> (r:Result<(),String>)
            requires method == Method::UpdateIssue(31) && number == 9,
            ensures r is Err && r->Err_0@ == "denied"@ { Err("denied".to_string()) });
    assert(rejected is Err && rejected->Err_0@ == "denied"@);
}

#[cfg(verus_keep_ghost)]
fn roadmap_failed_history_never_decodes(bytes: &[u8]) {
    use policy::roadmap::client::{Method, page_response};
    let result = page_response(Method::History, 23, bytes,
        |_:&[u8]| -> (r:Result<u8,String>) requires false { Ok(1) },
        |_:&[u8]| -> (r:Result<u8,String>) requires false { Ok(2) },
        |_:&[u8]| -> (r:Result<u8,String>) requires false { Ok(3) },
        |history:bool, code:i32| -> (e:String)
            requires history && code == 23,
            ensures e@ == "history"@ { "history".to_string() });
    assert(result is Err && result->Err_0@ == "history"@);
}

#[cfg(verus_keep_ghost)]
fn roadmap_frame_requires_a_complete_line_and_preserves_writer_errors(fault:u8) {
    use policy::roadmap::client::{read_frame,send_frame};
    let end = read_frame(Ok((0,"".to_string())),
        |_:String| -> (r:Result<u8,String>) requires false { Ok(9) });
    assert(end matches Err(e) && e@ == "roadmap client closed the response stream"@);
    let present = read_frame(Ok((3,"row".to_string())),
        |line:String| -> (r:Result<u8,String>) requires line@ == "row"@ ensures r == Ok(11u8) { Ok(11) });
    assert(present == Ok(11u8));
    let sent = send_frame(15u8,
        |w:u8| -> (r:Result<u8,String>) requires w == 15
            ensures if fault==0 { r matches Err(e) && e@=="encode"@ } else { r==Ok(16u8) }
        { if fault==0 { Err("encode".to_string()) } else { Ok(16) } },
        |w:u8| -> (r:Result<u8,String>) requires fault>0 && w==16
            ensures if fault==1 { r matches Err(e) && e@=="newline"@ } else { r==Ok(17u8) }
        { if fault==1 { Err("newline".to_string()) } else { Ok(17) } },
        |w:u8| -> (r:Result<(),String>) requires fault>1 && w==17
            ensures if fault==2 { r matches Err(e) && e@=="flush"@ } else { r==Ok(()) }
        { if fault==2 { Err("flush".to_string()) } else { Ok(()) } });
    if fault==0 { assert(sent matches Err(e) && e@=="encode"@); }
    else if fault==1 { assert(sent matches Err(e) && e@=="newline"@); }
    else if fault==2 { assert(sent matches Err(e) && e@=="flush"@); }
    else { assert(sent==Ok(())); }
}

#[cfg(verus_keep_ghost)]
fn roadmap_report_failure_keeps_the_original_decision_and_label_exit() {
    use policy::roadmap::client::{label_observation,report_decision};
    let failure = report_decision(Err::<u8,String>("original".to_string()),"roadmap-v1",
        |command:&'static str| -> (r:Result<(),String>) requires command == "roadmap-v1"
            ensures r matches Err(e) && e@ == "write loss"@
        { Err("write loss".to_string()) });
    assert(failure matches Err(e) && e@=="original"@);
    let success = report_decision(Ok(5u8),"roadmap-v1",
        |_:&'static str| -> (r:Result<(),String>) requires false { Ok(()) });
    assert(success == Ok(5u8));
    let label = label_observation(Ok((1i32,22u8)),
        |bytes:u8| -> (r:Result<u16,String>) requires bytes==22 ensures r==Ok(422u16) { Ok(422) });
    assert(label == Ok((1i32,422u16)));
}

#[cfg(verus_keep_ghost)]
fn roadmap_requires_the_opened_plan_before_dispatching(fault:u8) {
    use policy::roadmap::reconcile_plan;
    let file = if fault==0 { Err("open first".to_string()) } else if fault==1 { Ok(None) } else { Ok(Some(9u8)) };
    let result = reconcile_plan(file,
        |file:u8| -> (r:Result<Option<u8>,String>) requires fault>1 && file==9
            ensures if fault==2 { r matches Err(e) && e@=="parse first"@ } else { r==Ok(Some(12u8)) }
        { if fault==2 { Err("parse first".to_string()) } else { Ok(Some(12)) } },
        |plan:Option<u8>| -> (r:Result<(),String>) requires (fault==1 && plan is None) || (fault>2 && plan==Some(12u8))
            ensures r==Ok(()) { Ok(()) });
    if fault==0 { assert(result matches Err(e) && e@=="open first"@); }
    else if fault==2 { assert(result matches Err(e) && e@=="parse first"@); }
    else { assert(result==Ok(())); }
}

#[cfg(verus_keep_ghost)]
fn roadmap_request_numbers_and_label_creation_use_the_selected_operation() {
    use policy::roadmap::{LabelStep,client::{Fields,Method,label_action}};
    let update = Method::UpdateMilestone(47).octokit_request();
    assert(update == ("issues","updateMilestone",Fields::Milestone(47)));
    let get = Method::Run(32).rest_request();
    assert(get == ("GET","actions/runs/",Some(32u64)));
    let label = label_action(LabelStep::Post);
    assert(label == (Method::CreateLabel,Some(("release-failure","b60205","Failed product release run"))));
    let recheck = label_action(LabelStep::Recheck);
    assert(recheck == (Method::GetLabel,None));
}

#[cfg(verus_keep_ghost)]
fn roadmap_failed_issue_list_stops_before_writes() {
    use policy::roadmap::{client::Method, reconcile_issues};
    let failed = reconcile_issues(3u8,
        |c:u8, method:Method| -> (r:Result<(u8,u8),String>)
            requires c == 3 && method is OpenIssues,
            ensures r is Err && r->Err_0@ == "offline"@ { Err("offline".to_string()) },
        |_:u8, _:u8| -> (r:Result<(u8,Vec<u8>),String>) requires false { Err("decode".to_string()) },
        |_:u8, _:Vec<u8>| -> (r:Result<(),String>) requires false { Ok(()) });
    assert(failed is Err && failed->Err_0@ == "offline"@);
    let invalid = reconcile_issues(3u8,
        |c:u8, method:Method| -> (r:Result<(u8,u8),String>)
            requires c == 3 && method is OpenIssues,
            ensures r == Ok((4u8,9u8)) { Ok((4,9)) },
        |c:u8, raw:u8| -> (r:Result<(u8,Vec<u8>),String>)
            requires c == 4 && raw == 9,
            ensures r is Err && r->Err_0@ == "bad page"@ { Err("bad page".to_string()) },
        |_:u8, _:Vec<u8>| -> (r:Result<(),String>) requires false { Ok(()) });
    assert(invalid is Err && invalid->Err_0@ == "bad page"@);
}

// 同一预期在 Verus 中证明，在普通 Rust 中实际执行。
#[cfg_attr(not(verus_keep_ghost), test)]
fn roadmap_uses_only_public_releases_unassigned_open_issues_and_completed_milestones() {
    use policy::roadmap::{issue_destination,milestone_state,published,unassigned_issue};
    proof {
        reveal_strlit(""); reveal_strlit("date"); reveal_strlit("open"); reveal_strlit("closed");
        assert("closed"@.len() != "open"@.len());
    }
    expect_recipe(published(false,"date"));
    expect_recipe(!published(true,"date"));
    expect_recipe(!published(false,""));
    expect_recipe(unassigned_issue(false,"open",false));
    expect_recipe(!unassigned_issue(true,"open",false));
    expect_recipe(!unassigned_issue(false,"open",true));
    expect_recipe(!unassigned_issue(false,"closed",false));
    expect_recipe(policy::same_text(issue_destination(None,None),"Backlog"));
    expect_recipe(policy::same_text(issue_destination(Some("v2.0.0"),None),"v2.0.0"));
    expect_recipe(policy::same_text(issue_destination(Some("v2.0.0"),Some(0)),"Backlog"));
    expect_recipe(policy::same_text(milestone_state(true,0),"closed"));
    expect_recipe(policy::same_text(milestone_state(true,1),"open"));
    expect_recipe(policy::same_text(milestone_state(false,0),"open"));
}

#[cfg(verus_keep_ghost)]
fn canonical_version_components_need_a_tag_prefix(parts: &[&str])
    requires parts.len() == 3,
        forall|i:int| 0 <= i < 3 ==> delivery::decimal(parts@[i].spec_bytes(), true),
{
    expect_recipe(policy::roadmap::managed_title(true, parts));
    expect_recipe(!policy::roadmap::managed_title(false, parts));
}

#[cfg(verus_keep_ghost)]
fn noncanonical_version_component_excludes_the_milestone(parts: &[&str], i: usize)
    requires i < parts.len(), !delivery::decimal(parts@[i as int].spec_bytes(), true),
{
    expect_recipe(!policy::roadmap::managed_title(true, parts));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn roadmap_milestones_require_canonical_titles_and_a_public_release() {
    use policy::roadmap::{managed_title, refresh_milestone, changed_milestone};
    proof {
        reveal_strlit("1"); reveal_strlit("0"); reveal_strlit("01");
        reveal_strlit("open"); reveal_strlit("closed"); reveal_strlit("a"); reveal_strlit("b");
        assert("open"@.len() != "closed"@.len());
        assert("a"@[0] != "b"@[0]);
    }
    expect_recipe(policy::roadmap::ensure_released(false, "a", None).is_none());
    expect_recipe(policy::roadmap::ensure_released(true, "a", Some("a")).is_none());
    expect_recipe(policy::roadmap::ensure_released(true, "a", Some("b")).is_some());
    expect_recipe(policy::roadmap::ensure_released(true, "a", None).is_some());
    expect_recipe(!managed_title(true, &["1","0"]));
    expect_recipe(refresh_milestone(true, None, Some(0)));
    expect_recipe(refresh_milestone(true, Some(0), None));
    expect_recipe(!refresh_milestone(true, None, None));
    expect_recipe(!refresh_milestone(false, Some(0), Some(1)));
    expect_recipe(!changed_milestone("a","a","open","open"));
    expect_recipe(changed_milestone("a","b","open","open"));
    expect_recipe(changed_milestone("a","a","open","closed"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn issue_recovery_keeps_the_body_and_appends_a_missing_note_once() {
    use policy::roadmap::recovery_body;
    broadcast use vstd::array::group_array_axioms;
    let body = [11u8,12];
    let note = [12u8];
    let other = [14u8];
    proof {
        assert(body@.subrange(1,2) =~= note@);
        assert(policy::roadmap::marker_at(body@,note@,1));
        assert(exists|i:int| policy::roadmap::marker_at(body@,note@,i));
        assert forall|i:int| !policy::roadmap::marker_at(body@,other@,i) by {
            if 0 <= i < 2 { assert(body@.subrange(i,i+1)[0] == body@[i]); }
        }
    }
    let kept = recovery_body(&body,&note);
    let updated = recovery_body(&body,&other);
    expect_recipe(kept.len() == 2 && kept[0] == 11 && kept[1] == 12);
    expect_recipe(updated.len() == 5 && updated[0] == 11 && updated[1] == 12
        && updated[2] == 10 && updated[3] == 10 && updated[4] == 14);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn first_release_block_keeps_surrounding_bytes_and_rejects_a_reversed_pair() {
    use policy::roadmap::release_block;
    #[cfg(verus_keep_ghost)]
    use policy::roadmap::{first_at, marker_at};
    broadcast use vstd::array::group_array_axioms;
    let begin = [1u8];
    let end = [2u8];
    let block = [7u8];
    let text = [9u8, 1, 2, 8, 1, 2];
    let reversed = [2u8, 1];
    proof {
        assert(text@.subrange(1, 2) =~= begin@);
        assert(text@.subrange(2, 3) =~= end@);
        assert forall|i:int| 0 <= i < 2 implies !marker_at(text@,end@,i) by {
            assert(text@.subrange(i,i+1)[0] == text@[i]);
        }
        assert(text@.subrange(0,1)[0] != begin@[0]);
        assert(first_at(text@,begin@,1) && first_at(text@,end@,2));
        assert(reversed@.subrange(0,1) =~= end@);
        assert(reversed@.subrange(1,2) =~= begin@);
        assert(reversed@.subrange(0,1)[0] != begin@[0]);
        assert(first_at(reversed@,begin@,1) && first_at(reversed@,end@,0));
    }
    let result = release_block(&text,&begin,&end,&block);
    expect_recipe(result.is_some());
    let bytes = result.unwrap();
    expect_recipe(bytes.len() == 5 && bytes[0] == 9 && bytes[1] == 7
        && bytes[2] == 8 && bytes[3] == 1 && bytes[4] == 2);
    expect_recipe(release_block(&reversed,&begin,&end,&block).is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn milestone_lookup_keeps_the_first_equal_title() {
    use policy::roadmap::existing_milestone;
    broadcast use vstd::array::group_array_axioms;
    let titles=["a","b","b"];
    proof {
        reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("c");
        assert("a"@[0] != "b"@[0]); assert("a"@[0] != "c"@[0]); assert("b"@[0] != "c"@[0]);
    }
    let b = existing_milestone(&titles,"b");
    assert(titles@[1]@ == "b"@);
    assert(titles@[0]@ != "b"@);
    assert(b.is_some());
    assert(b.unwrap() <= 1);
    expect_recipe(b == Some(1));
    let c = existing_milestone(&titles,"c");
    assert forall|i:int| 0 <= i < titles.len() implies titles@[i]@ != "c"@ by {
        assert(i == 0 || i == 1 || i == 2);
        if i == 0 { assert(titles@[0]@ == "a"@); }
        else if i == 1 { assert(titles@[1]@ == "b"@); }
        else { assert(titles@[2]@ == "b"@); }
    }
    expect_recipe(c.is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_failure_label_race_permits_one_readback() {
    use policy::roadmap::{label_response, LabelStep, LabelResponse};
    expect_recipe(matches!(label_response(LabelStep::Lookup, 1, 404), LabelResponse::Create));
    expect_recipe(matches!(label_response(LabelStep::Post, 1, 422), LabelResponse::ReadAgain));
    expect_recipe(matches!(label_response(LabelStep::Recheck, 0, 200), LabelResponse::Present));
    expect_recipe(matches!(label_response(LabelStep::Recheck, 1, 404), LabelResponse::Fail));
    expect_recipe(matches!(label_response(LabelStep::Lookup, 1, 403), LabelResponse::Fail));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn roadmap_updates_only_its_own_original_issue_across_release_attempts() {
    use policy::roadmap::{IssueAction,owns_failure,release_issue};
    broadcast use vstd::array::group_array_axioms;
    let prefix=[60u8,33]; let body=[60u8,33,32]; let other=[32u8,60,33];
    proof {
        assert(body@.take(2) =~= prefix@); assert(other@.take(2)[0] != prefix@[0]);
        reveal_strlit("bot"); reveal_strlit("github-actions[bot]");
        assert("bot"@.len() != "github-actions[bot]"@.len());
    }
    expect_recipe(owns_failure(false,"github-actions[bot]",&body,&prefix));
    expect_recipe(!owns_failure(true,"github-actions[bot]",&body,&prefix));
    expect_recipe(!owns_failure(false,"bot",&body,&prefix));
    expect_recipe(!owns_failure(false,"github-actions[bot]",&other,&prefix));
    let create=release_issue("completed","failure",None,"");
    let close=release_issue("completed","success",Some("open"),"");
    let reopen=release_issue("completed","timed_out",Some("closed"),"completed");
    let dismissed=release_issue("completed","failure",Some("closed"),"not_planned");
    let running=release_issue("in_progress","failure",None,"");
    let duplicate=release_issue("completed","failure",Some("open"),"");
    proof {
        reveal_strlit("completed"); reveal_strlit("in_progress"); reveal_strlit("not_planned");
        reveal_strlit("success"); reveal_strlit("failure"); reveal_strlit("timed_out");
        reveal_strlit("open"); reveal_strlit("closed");
        assert("failure"@[0] != "success"@[0]); assert("completed"@.len() != "in_progress"@.len());
        assert("completed"@.len() != "not_planned"@.len()); assert("open"@.len() != "closed"@.len());
    }
    expect_recipe(matches!(create,IssueAction::Create));
    expect_recipe(matches!(close,IssueAction::Close));
    expect_recipe(matches!(reopen,IssueAction::Reopen));
    expect_recipe(matches!(dismissed,IssueAction::None));
    expect_recipe(matches!(running,IssueAction::None));
    expect_recipe(matches!(duplicate,IssueAction::None));
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn release_fixture_cleanup_preserves_the_original_failure() {
    expect_recipe(execution_fixture::failure_case::propagate_cleanup_error(false, true));
    expect_recipe(!execution_fixture::failure_case::propagate_cleanup_error(true, true));
    expect_recipe(!execution_fixture::failure_case::propagate_cleanup_error(false, false));
    expect_recipe(!execution_fixture::failure_case::propagate_cleanup_error(true, false));
}

#[cfg(verus_keep_ghost)]
fn compiler_command_preserves_component_order() {
    use policy::execution::{install_args, version_args, selector_args, compiler_version};
    let tools = ["rustfmt".to_string(), "clippy".to_string()];
    let install = install_args("/r","1.100.1",&tools);
    assert(install.len() == 10);
    assert(install@[3]@ == "1.100.1"@);
    assert(policy::execution::installed(install@,tools@,0));
    assert(policy::execution::installed(install@,tools@,1));
    assert(install@[6]@ == "--component"@ && install@[7]@ == "rustfmt"@);
    assert(install@[8]@ == "--component"@ && install@[9]@ == "clippy"@);
    let select = selector_args("/r","1.100.1","rustc");
    assert(select@[0]@ == "/r"@ && select@[3]@ == "1.100.1"@ && select@[4]@ == "rustc"@);
    let version = version_args("/c");
    assert(version@[0]@ == "/c"@ && version@[1]@ == "--version"@);
    // The observed rustc 1.100.10 must not match a request for 1.100.1.
    let raw = [114u8,117,115,116,99,32,49,46,49,48,48,46,49,48,32];
    let version = [49u8,46,49,48,48,46,49];
    let other = compiler_version(&raw,&version);
    assert(!other);
}

#[cfg(verus_keep_ghost)]
fn compiler_inventory_stops_before_streams() {
    use policy::receipt::{Toolchain, inventory_error};
    let mut t = Toolchain {
        setting: None, observed: None, expected: &[], rustc: None,
        installs: 1, versions: 2, selectors: 2, active: Some((2,true,true)), direct: None,
    };
    let ok = inventory_error(&t);
    assert(ok.is_none());
    t.direct = Some((true,false,true));
    let bad = inventory_error(&t);
    assert(bad == Some("E_RELEASE_RECEIPT: direct compiler execution differs from selected toolchain"));
    t.selectors = 1;
    let missing = inventory_error(&t);
    assert(missing == Some("E_RELEASE_RECEIPT: missing or repeated original compiler-executable invocation"));
    t.versions = 3;
    let many = inventory_error(&t);
    assert(many == Some("E_RELEASE_RECEIPT: missing or repeated original compiler-version invocation"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn compiler_inventory_and_incremental_mode_are_bound_to_the_recipe() {
    use policy::receipt::{compiler_members, incremental_matches};
    expect_recipe(compiler_members(2, true, true));
    expect_recipe(!compiler_members(3, true, true));
    expect_recipe(!compiler_members(2, false, true));
    expect_recipe(!compiler_members(2, true, false));
    expect_recipe(incremental_matches(None, None));
    expect_recipe(incremental_matches(Some(true), Some("1")));
    expect_recipe(incremental_matches(Some(false), Some("0")));
    expect_recipe(!incremental_matches(Some(false), None));
    expect_recipe(!incremental_matches(Some(true), Some("0")));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn direct_compiler_binding_requires_the_path_and_both_identities() {
    let valid = policy::receipt::direct_compiler_binding(true, true, true);
    let wrong_path = policy::receipt::direct_compiler_binding(false, true, true);
    let wrong_cargo = policy::receipt::direct_compiler_binding(true, false, true);
    let wrong_rustc = policy::receipt::direct_compiler_binding(true, true, false);
    expect_recipe(valid && !wrong_path && !wrong_cargo && !wrong_rustc);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn promotion_requires_one_unexpired_original_with_the_selected_identity() {
    let one = delivery::single_original(Some(1), 1);
    let missing = delivery::single_original(Some(0), 0);
    let ambiguous = delivery::single_original(Some(2), 1);
    let valid = delivery::promotion_artifact(Some(30), Some(30), Some(false), Some(1), &[(Some(20), 20)], &[]);
    let wrong = delivery::promotion_artifact(Some(31), Some(30), Some(false), Some(1), &[], &[]);
    let expired = delivery::promotion_artifact(Some(30), None, Some(true), Some(1), &[], &[]);
    let unknown = delivery::promotion_artifact(None, None, Some(false), Some(1), &[], &[]);
    let empty = delivery::promotion_artifact(Some(30), None, Some(false), Some(0), &[], &[]);
    let wrong_run = delivery::promotion_artifact(Some(30), None, Some(false), Some(1), &[(Some(21),20)], &[]);
    let missing_expiry = delivery::promotion_artifact(Some(30), None, None, Some(1), &[], &[]);
    expect_recipe(one && !missing && !ambiguous && valid && !wrong && !expired && !unknown && !empty && !wrong_run && !missing_expiry);
}

#[cfg(verus_keep_ghost)]
fn mixed_originals_keep_the_current_clock_and_both_files() {
    use policy::execution::{original_start,retain_originals,retained_prefix};
    proof { reveal_strlit("build"); reveal_strlit("verify"); }
    let job = |id:&str| -> (name:&str)
        ensures name == if id@ == "build"@ { "old" } else { "new" }
        { if str::eq(id,"build") { "old" } else { "new" } };
    let has = |_:&u8,name:&str| -> (b:bool)
        ensures b == (name@ == "old"@)
        { str::eq(name,"old") };
    proof { reveal_strlit("old"); reveal_strlit("new"); }
    let origins = 1u8;
    let plan = Some((90u64,&origins));
    let old = original_start(plan,"build",None,&job,&has,90);
    let missing = original_start(plan,"verify",None,&job,&has,90);
    let later = original_start(plan,"verify",Some(95),&job,&has,90);
    assert(old == Ok(90u64) && later == Ok(90u64));
    assert(missing matches Err(e) && e@ == "E_RELEASE_EXECUTION: missing original start"@);
    let a = 3u8;
    let b = 5u8;
    let rows:&[(&str,&u8,Option<u64>)] = &[("build",&a,Some(1)),("verify",&b,Some(70))];
    let copy = |_:&str,f:&u8,n:u64| -> (v:Result<u8,String>)
        requires n == 9,
        ensures v == Ok(*f)
        { Ok(*f) };
    let result = retain_originals(plan,rows,job,has,9,copy);
    match result {
        Ok((start,files)) => {
            assert(files.len() == 2);
            let ghost times = choose|t:Seq<u64>|
                #[trigger] retained_prefix(plan,rows@,job,has,9,copy,t,files@) && t.last() == start;
            assert(files@[0] == ("build",3u8) && files@[1] == ("verify",5u8));
            assert(times[1] == 90 && start == 70);
        },
        Err(_) => assert(false),
    }
}

#[cfg(verus_keep_ghost)]
fn collector_keeps_span_and_first_error_independently() {
    use policy::execution::{receipt_completion,UnitFailure};
    let child = receipt_completion(true,true,Some(15),10,Some(1),0,0);
    let op = receipt_completion(false,true,None,10,Some(1),0,0);
    let backwards = receipt_completion(false,false,Some(9),10,Some(11),1,1);
    let exact = receipt_completion(false,false,Some(1000000001),10,Some(1),1,1);
    let late = receipt_completion(false,false,Some(1000000002),10,Some(1),1,1);
    assert(child == (Some(UnitFailure::Child),Some(Some(14u64))));
    assert(op == (Some(UnitFailure::Operation),None));
    assert(backwards == (Some(UnitFailure::UnitSpan),Some(None)));
    assert(exact == (None,Some(Some(1000000000u64))));
    assert(late == (Some(UnitFailure::PlatformSpan),Some(Some(1000000001u64))));
}

#[cfg(verus_keep_ghost)]
fn collector_requires_the_original_span_before_reading_source() {
    use policy::native_delivery::collector_record;
    let unused = || -> (v:Result<bool,String>) requires false { Ok(false) };
    let pass = || -> (v:Result<bool,String>) ensures v == Ok(true) { Ok(true) };
    let fail = || -> (v:Result<bool,String>) ensures v matches Err(e) && e@ == "read"@
        { Err("read".to_string()) };
    let schema = Some("chrono-release-unit/v1");
    let status = Some("passed");
    let start = collector_record(None,None,None,None,1,1,None,None,false,false,unused,unused);
    let end = collector_record(Some(2),None,None,None,1,1,None,None,false,false,unused,unused);
    let unit = collector_record(Some(2),Some(3),None,None,1,1,None,None,false,false,fail,unused);
    let span = collector_record(Some(2),Some(3),Some(1),Some(1),1,1,schema,status,true,true,pass,unused);
    let source = collector_record(Some(2),Some(3),Some(1),Some(2),1,1,schema,status,true,true,pass,fail);
    let ok = collector_record(Some(2),Some(3),Some(1),Some(2),1,1,schema,status,true,true,pass,pass);
    assert(start matches Err(e) && e@ == "E_RELEASE_DELIVERY: missing collector start"@);
    assert(end matches Err(e) && e@ == "E_RELEASE_DELIVERY: missing collector finish"@);
    assert(unit matches Err(e) && e@ == "read"@);
    assert(span matches Err(e) && e@ == "E_RELEASE_DELIVERY: collector source, identity, lineage or result mismatch"@);
    assert(source matches Err(e) && e@ == "read"@);
    assert(ok == Ok(()));
}

#[cfg(verus_keep_ghost)]
fn declarations_keep_both_streams_and_the_dependency_first<'a>(rows:&'a [u8]) requires rows.len() == 2, rows[1] == 9 {
    use policy::execution::{original_files,stream_failure,stream_prefix,missing_stream};
    proof { reveal_strlit("stdout"); reveal_strlit("stderr"); }
    let get = |row:&'a u8,stream:&'static str| -> (r:(Option<&'a str>,&'a u8))
        ensures r.1 == row && r.0 == Some(stream)
        { (Some(stream),row) };
    let missing = original_files((None,&rows[0]),None,get);
    let input = (Some("dep"),&rows[0]);
    let no_rows = original_files(input,None,get);
    let ok = original_files(input,Some(rows),get);
    assert(missing matches Err(e) && e@ == "E_RELEASE_EXECUTION: missing original dependency path"@);
    assert(no_rows matches Err(e) && e@ == "E_RELEASE_EXECUTION: missing original processes"@);
    assert(!stream_failure(rows,get)) by {
        assert forall|i:int| 0 <= i < rows.len() implies !(#[trigger] missing_stream(&rows[i],get)) by {}
    }
    assert(ok is Ok);
    if let Ok((dep,files)) = ok {
        assert(dep == ("dep",&rows[0]) && files.len() == 2);
        assert(files@[1][0] == ("stdout",&rows[1]) && files@[1][1] == ("stderr",&rows[1]));
    }
    let broken = |row:&'a u8,stream:&'static str| -> (r:(Option<&'a str>,&'a u8))
        ensures *row == 9 && stream@ == "stderr"@ ==> r.0 is None
        { if *row == 9 && str::eq(stream,"stderr") { (None,row) } else { (Some(stream),row) } };
    let late = original_files(input,Some(rows),broken);
    assert(late matches Err(e) && e@ == "E_RELEASE_EXECUTION: missing original stream path"@) by {
        if let Ok((_,files)) = late {
            assert(stream_prefix(rows,broken,files@));
            assert(broken.ensures((&rows[1],"stderr"),(Some(files@[1][1].0),files@[1][1].1)));
        }
    }
}

#[cfg(verus_keep_ghost)]
fn original_metadata_and_copy_are_not_optional_on_failure() {
    use policy::execution::{original_frontend,frontend_entry,copy_original};
    let skip = original_frontend(false,9,|_:u64| -> (r:Result<u8,String>) requires false { Ok(0) });
    let failed = original_frontend(true,9,|n:u64| -> (r:Result<u8,String>)
        requires n == 9, ensures r matches Err(e) && e@ == "read"@ { Err("read".to_string()) });
    let duplicate = frontend_entry("log",|name:String| -> (r:bool)
        requires name@ == "frontend/"@ + "log"@, ensures !r { false });
    assert(skip == Ok(None));
    assert(failed matches Err(e) && e@ == "read"@);
    assert(duplicate matches Err(e) && e@ == "E_RELEASE_EXECUTION: duplicate original frontend evidence path"@);
    let copy = |name:&str,id:&u8| -> (r:Result<(String,u64),String>)
        requires name@ == "err"@ && *id == 1,
        ensures r matches Ok(v) && v.0@ == "sha"@ && v.1 == 8
        { Ok(("sha".to_string(),8u64)) };
    let same = copy_original("err",&1u8,Some("sha"),Some(8),copy);
    let short = copy_original("err",&1u8,Some("sha"),Some(9),copy);
    let bad = copy_original("err",&1u8,None,Some(8),copy);
    let failed = copy_original("err",&1u8,None,None,|_:&str,_:&u8| -> (r:Result<(String,u64),String>)
        ensures r matches Err(e) && e@ == "flush"@ { Err("flush".to_string()) });
    assert(same == Ok(()));
    let changed = "E_RELEASE_EXECUTION: original selected evidence changed during retention";
    assert(short matches Err(e) && e@ == changed@);
    assert(bad matches Err(e) && e@ == changed@);
    assert(failed matches Err(e) && e@ == "flush"@);
}

#[cfg(verus_keep_ghost)]
fn production_requires_the_selected_source_before_member_names() {
    use policy::execution::package_members;
    let v = ToolField(1);
    let c = ToolField(2);
    let t = ToolField(3);
    let known = [&v,&c,&t];
    let schema = Some("chrono-release/v1");
    let keys:&[&str] = &["alpha","beta"];
    let ok = package_members(schema,known,known,1,true,Some(keys),keys);
    let tree = package_members(schema,[&v,&c,&c],known,1,true,None,keys);
    let other = package_members(schema,known,known,1,false,None,keys);
    let null = package_members(schema,known,known,1,true,None,keys);
    let extra = package_members(schema,known,known,1,true,Some(keys),&["alpha"]);
    let wrong = "E_RELEASE_EXECUTION: final package source/version/platform mismatch";
    assert(ok == Ok(keys));
    assert(tree matches Err(e) && e@ == wrong@);
    assert(other matches Err(e) && e@ == wrong@);
    assert(null matches Err(e) && e@ == "E_RELEASE_EXECUTION: missing final package assets"@);
    assert(extra matches Err(e) && e@ == "E_RELEASE_EXECUTION: final package asset membership mismatch"@);
}

#[cfg(verus_keep_ghost)]
fn packaged_files_use_disk_mode_and_the_matching_asset() {
    use policy::execution::packed_asset;
    use policy::transport::ExecutableIdentity;
    proof {
        reveal_strlit("a"); reveal_strlit("-"); reveal_strlit("p"); reveal_strlit("a-p");
        assert("a-p"@ =~= "a"@ + "-"@ + "p"@);
    }
    let row = (Some("a-p"),Some("sha"),Some(8u64));
    let disk = |path:&str| -> (r:Result<ExecutableIdentity,String>)
        requires path@ == "a-p"@,
        ensures r matches Ok(v) && v.sha256@ == "sha"@ && v.size == 8 && v.mode == 493
        { Ok(ExecutableIdentity{sha256:"sha".to_string(),size:8,mode:493}) };
    let read = |key:&str| -> (r:Result<ExecutableIdentity,String>)
        requires key@ == "a"@,
        ensures r matches Ok(v) && v.sha256@ == "sha"@ && v.size == 8 && v.mode == 448
        { Ok(ExecutableIdentity{sha256:"sha".to_string(),size:8,mode:448}) };
    let never = |_:&str| -> (r:Result<ExecutableIdentity,String>) requires false { Err(String::new()) };
    let name = packed_asset("a","p",(None,None,None),never,never);
    let error = packed_asset("a","p",row,|_:&str| -> (r:Result<ExecutableIdentity,String>)
        ensures r matches Err(e) && e@ == "disk"@ { Err("disk".to_string()) },never);
    let mode = packed_asset("a","p",row,disk,read);
    assert(name matches Err(e) && e@ == "E_RELEASE_EXECUTION: final package asset filename mismatch"@);
    assert(error matches Err(e) && e@ == "disk"@);
    assert(mode matches Err(e) && e@ == "E_RELEASE_EXECUTION: final package asset byte/mode mismatch"@);
}

#[cfg(verus_keep_ghost)]
fn extra_file_and_second_asset_errors_precede_the_manifest<N:policy::recipe::preview::Names>(files:&N)
    requires files.keys().contains("release.json"@), files.keys().contains("a"@ + "-"@ + "p"@),
        files.keys().contains("b"@ + "-"@ + "p"@),
{
    use policy::execution::assembled_package;
    proof { reveal_strlit("a"); reveal_strlit("b"); }
    let keys:&[&str] = &["a","b"];
    let read = |name:&str| -> (r:Result<u8,String>)
        ensures if name@ == "a"@ { r == Ok(5) } else { r matches Err(e) && e@ == "late"@ }
        { if str::eq(name,"a") { Ok(5) } else { Err("late".to_string()) } };
    let never = |_:&'static str| -> (r:Result<(String,u64),String>) requires false { Err(String::new()) };
    let extra = assembled_package(keys,"p",files,4,
        |_:&str| -> (r:Result<u8,String>) requires false { Ok(0) },never);
    assert(extra matches Err(e) && e@ == "E_RELEASE_EXECUTION: final package file membership mismatch"@);
    assert(!policy::native_delivery::asset_read(read,keys[1]));
    assert forall|i:int| 0 <= i < 2 implies files.keys().contains(#[trigger] keys@[i]@ + "-"@ + "p"@) by {
        assert(i == 0 || i == 1);
    }
    let late = assembled_package(keys,"p",files,3,read,never);
    assert(late matches Err(e) && e@ == "late"@) by {
        if let Ok((_,rows)) = late { assert(read.ensures((keys[1],),Ok(rows@[1].1))); }
    }
}

#[cfg(verus_keep_ghost)]
fn selected_action_cannot_write_a_plan<'a>(options:&'a [String]) requires options.len() == 2 {
    use policy::execution::selected_plan;
    let verify = |key:&str| -> (r:Result<(String,&'a [String]),String>)
        requires key@ == "check"@,
        ensures r matches Ok(v) && v.0@ == "tool"@ && v.1 == options
        { Ok(("tool".to_string(),options)) };
    let result = selected_plan(Some("check"),verify,
        || -> (r:Result<Vec<String>,String>) requires false { Err(String::new()) });
    assert(result is Ok);
    if let Ok(argv) = result {
        assert(argv.len() == 3 && argv@[0]@ == "tool"@);
        assert(argv@[1]@ == options[0]@ && argv@[2]@ == options[1]@);
    }
    let pack = selected_plan(None,|_:&str| -> (r:Result<(String,&'a [String]),String>)
        requires false { Err(String::new()) },
        || -> (r:Result<Vec<String>,String>) ensures r matches Err(e) && e@ == "plan"@
        { Err("plan".to_string()) });
    assert(pack matches Err(e) && e@ == "plan"@);
}

#[cfg(verus_keep_ghost)]
fn package_plan_uses_the_resolved_version_and_the_written_path() {
    use policy::execution::pack_plan;
    let locate = |asset:&str| -> (r:Result<u8,String>)
        requires asset@ == "self"@, ensures r == Ok(7) { Ok(7) };
    let no_write = |_:&'static str,_:&str| -> (r:Result<u8,String>) requires false { Ok(0) };
    let no_args = |_:u8,_:u8,_:&'static str| -> (r:Result<Vec<String>,String>)
        requires false { Err(String::new()) };
    let missing = pack_plan("self",None,locate,no_write,no_args);
    let first = pack_plan("self",None,|_:&str| -> (r:Result<u8,String>)
        ensures r matches Err(e) && e@ == "path"@ { Err("path".to_string()) },no_write,no_args);
    assert(missing matches Err(e) && e@ == "E_RELEASE_EXECUTION: missing resolved release version"@);
    assert(first matches Err(e) && e@ == "path"@);
    let failed = pack_plan("self",Some("preview"),locate,
        |f:&'static str,v:&str| -> (r:Result<u8,String>)
        requires f@ == "release-plan.json"@ && v@ == "preview"@,
        ensures r matches Err(e) && e@ == "write"@ { Err("write".to_string()) },no_args);
    assert(failed matches Err(e) && e@ == "write"@);
    let ok = pack_plan("self",Some("preview"),locate,
        |f:&'static str,v:&str| -> (r:Result<u8,String>)
        requires f@ == "release-plan.json"@ && v@ == "preview"@,
        ensures r == Ok(9) { Ok(9) },
        |program:u8,file:u8,dir:&'static str| -> (r:Result<Vec<String>,String>)
        requires program == 7 && file == 9 && dir@ == "package"@,
        ensures r matches Ok(a) && a.len() == 1 && a@[0]@ == "used"@
        { Ok(vec!["used".to_string()]) });
    assert(ok matches Ok(a) && a.len() == 1 && a@[0]@ == "used"@);
}

#[cfg(verus_keep_ghost)]
fn pack_arguments_bind_every_path_and_the_first_error() {
    use policy::execution::pack_args;
    let text = |p:&&str| -> (v:Result<String,String>)
        ensures v matches Ok(s) && s@ == (*p)@ { Ok((*p).to_string()) };
    let ok = pack_args(&"bin",&"root",&"file",&"dir",text);
    assert(ok is Ok);
    if let Ok(a) = ok {
        assert(a.len() == 8 && a@[0]@ == "bin"@ && a@[1]@ == "pack"@);
        assert(a@[2]@ == "--root"@ && a@[3]@ == "root"@);
        assert(a@[4]@ == "--plan"@ && a@[5]@ == "file"@);
        assert(a@[6]@ == "--output"@ && a@[7]@ == "dir"@);
    }
    let err = pack_args(&0u8,&1u8,&2u8,&3u8,
        |p:&u8| -> (r:Result<String,String>)
            ensures if *p < 2 { r is Ok } else { r matches Err(e) &&
                e@ == (if *p == 2 { "plan"@ } else { "output"@ }) }
            { if *p < 2 { Ok(String::new()) } else if *p == 2 {
                Err("plan".to_string()) } else { Err("output".to_string()) } });
    assert(err matches Err(e) && e@ == "plan"@);
}

#[cfg(verus_keep_ghost)]
fn member_target_precedes_collision_and_source() {
    use policy::execution::move_member;
    let checked = |name:&str| -> (r:Result<u8,String>) requires name@ == "file"@, ensures r == Ok(3) { Ok(3) };
    let skip = |_:&str,_:u8| -> (r:Result<(),String>) requires false { Ok(()) };
    let link = move_member("file",|_:&str| -> (r:Result<u8,String>)
        ensures r matches Err(e) && e@ == "link"@ { Err("link".to_string()) },
        |_:&u8| -> (r:bool) requires false { false },skip);
    let collision = move_member("file",checked,
        |p:&u8| -> (r:bool) requires *p == 3, ensures r { true },skip);
    let failed = move_member("file",checked,|_:&u8| -> (r:bool) ensures !r { false },
        |name:&str,p:u8| -> (r:Result<(),String>) requires name@ == "file"@ && p == 3,
            ensures r matches Err(e) && e@ == "rename"@ { Err("rename".to_string()) });
    assert(link matches Err(e) && e@ == "link"@);
    assert(collision matches Err(e) && e@ == "E_RELEASE_EXECUTION: package output collision"@);
    assert(failed matches Err(e) && e@ == "rename"@);
}

#[cfg(verus_keep_ghost)]
proof fn second_move_and_removal_failures_leave_distinct_prefixes(
    names:Seq<String>, error:String)
    requires names.len() == 2,
{
    use policy::execution::{handed_off,OutputEvent};
    let start:Seq<OutputEvent<u8>> = Seq::empty();
    let first = start.push(OutputEvent::Move("release.json"@,Ok(())))
        .push(OutputEvent::Move(names[0]@,Ok(())));
    let blocked = first.push(OutputEvent::Move(names[1]@,Err(error)));
    let done = first.push(OutputEvent::Move(names[1]@,Ok(())));
    let retained = done.push(OutputEvent::Remove(Err(error)));
    let success = done.push(OutputEvent::Remove(Ok(()))).push(OutputEvent::Record(7));
    assert(first =~= policy::execution::moved(start,names,1));
    assert(done =~= policy::execution::moved(start,names,2));
    assert(handed_off(start,names,7,blocked,Err(error)));
    assert(handed_off(start,names,7,retained,Err(error)));
    assert(handed_off(start,names,7,success,Ok(())));
    let complete = policy::execution::moved(start,names,2);
    let other = complete.push(OutputEvent::Remove(Ok(()))).push(OutputEvent::Record(9));
    assert(success[4] == OutputEvent::Record(7));
    assert(other[4] == OutputEvent::Record(9));
    assert(!handed_off(start,names,9,success,Ok(())));
    let invalid = retained.push(OutputEvent::Record(7));
    assert(invalid.len() == 5);
    assert forall|i:int| 0 <= i < 2 implies invalid !=
        (#[trigger] policy::execution::moved(start,names,i)).push(OutputEvent::Move(names[i]@,Err(error))) by {
        let attempted = policy::execution::moved(start,names,i).push(OutputEvent::Move(names[i]@,Err(error)));
        assert(attempted.len() == i+2);
    }
    assert(!handed_off(start,names,7,invalid,Err(error)));
}

#[cfg(verus_keep_ghost)]
fn deadline_uses_the_tighter_limit_and_original_fraction() {
    use policy::execution::command_budget;
    let command = [String::new()];
    let empty = command_budget(&[],0,0,10,0);
    assert(empty matches Err(e) && e@ == "E_RELEASE_EXECUTION: empty release command"@);
    let last = command_budget(&command,20,10,9,999999999);
    assert(last matches Ok(b) && b.seconds == 0 && b.nanos == 1 && b.ceiling == 1);
    let whole = command_budget(&command,10,20,4,0);
    assert(whole matches Ok(b) && b.seconds == 6 && b.nanos == 0 && b.ceiling == 6);
    let full = command_budget(&command,u64::MAX,u64::MAX,0,1);
    assert(full matches Ok(b) && b.seconds == u64::MAX-1 && b.ceiling == u64::MAX && b.nanos == 999999999);
    let late = command_budget(&command,20,10,11,1);
    assert(late matches Err(e) && e@ == "E_RELEASE_EXECUTION: registered release unit span exhausted"@);
}

#[cfg(verus_keep_ghost)]
fn command_text_preserves_the_first_failure_and_decodes_only_success() {
    use policy::execution::{command_text, execution_path, required_binding};
    let failed = command_text(Err("spawn failed".to_string()),
        |_:Vec<u8>| -> (r:Result<String,String>) requires false { Ok(String::new()) });
    assert(failed matches Err(e) && e@ == "spawn failed"@);
    let bytes = vec![255u8];
    assert(bytes@ =~= seq![255u8]);
    let invalid = command_text(Ok(bytes),
        |v:Vec<u8>| -> (r:Result<String,String>)
            requires v@ == seq![255u8],
            ensures r matches Err(e) && e@ == "invalid UTF-8"@,
        { Err("invalid UTF-8".to_string()) });
    assert(invalid matches Err(e) && e@ == "invalid UTF-8"@);
    let missing = required_binding(None, "RUN");
    let empty = required_binding(Some(""), "RUN");
    let spaces = required_binding(Some(" "), "RUN");
    proof { reveal_strlit(""); reveal_strlit(" "); }
    assert(missing is Err && empty is Err && missing.unwrap_err()@ == empty.unwrap_err()@);
    assert(spaces == Ok(" "));
    assert(missing matches Err(e) && e@ == "E_RELEASE_EXECUTION: missing original "@ + "RUN"@ + " binding"@);
    let path = execution_path(Some(""));
    let bad = execution_path(None);
    assert(path matches Ok(s) && s@ == ""@);
    assert(bad matches Err(e) && e@ == "E_RELEASE_EXECUTION: non UTF-8 execution path"@);
}

#[cfg(verus_keep_ghost)]
fn no_launch_after_expiry_or_preparation_failure() {
    use policy::execution::{launch,Budget};
    let args = ["tool".to_string(),"flag".to_string(),"two words".to_string()];
    let never = |_:&String,_:&[String],_:Budget,_:u8,_:u8| -> (r:Result<u8,String>)
        requires false { Ok(0) };
    let skip = |_:&str| -> (r:Result<u8,String>) requires false { Ok(0) };
    let expired = launch(&args,"package",3,5,3,0,
        || -> (r:Result<u8,String>) requires false { Ok(0) },skip,never);
    assert(expired matches Err(e) && e@ == "E_RELEASE_EXECUTION: registered release unit span exhausted"@);
    let invalid = launch(&args,"package",3,5,1,0,
        || -> (r:Result<u8,String>) ensures r matches Err(e) && e@ == "env"@
            { Err("env".to_string()) },skip,never);
    assert(invalid matches Err(e) && e@ == "env"@);
    let env = || -> (r:Result<u8,String>) ensures r == Ok(6) { Ok(6) };
    let bad_path = launch(&args,"package",3,5,1,0,env,
        |_:&str| -> (r:Result<u8,String>) ensures r matches Err(e) && e@ == "join"@
            { Err("join".to_string()) },never);
    assert(bad_path matches Err(e) && e@ == "join"@);
    let started = launch(&args,"package",3,5,1,1,env,
        |s:&str| -> (r:Result<u8,String>) requires s@ == "package"@, ensures r == Ok(9) { Ok(9) },
        |tool:&String,rest:&[String],b:Budget,vars:u8,path:u8| -> (r:Result<u8,String>)
            requires tool@ == "tool"@, rest.len() == 2, rest@[0]@ == "flag"@,
                rest@[1]@ == "two words"@, b.seconds == 1, b.nanos == 999999999, b.ceiling == 2,
                vars == 6, path == 9,
            ensures r matches Err(e) && e@ == "spawn"@
            { Err("spawn".to_string()) });
    assert(started matches Err(e) && e@ == "spawn"@);
}

#[cfg(verus_keep_ghost)]
fn environment_errors_and_package_search_are_ordered() {
    use policy::execution::{child_entry,package_path};
    let key = child_entry(None,None,"FD");
    assert(key matches Err(e) && e@ == "E_RELEASE_EXECUTION: non UTF-8 release environment key"@);
    let ignored = child_entry(Some("FD"),None,"FD");
    assert(ignored == Ok(None));
    proof { reveal_strlit("X"); reveal_strlit("FD"); reveal_strlit("Package"); reveal_strlit("package"); }
    let value = child_entry(Some("X"),None,"FD");
    assert(value matches Err(e) && e@ == "E_RELEASE_EXECUTION: non UTF-8 release environment value"@);
    let entry = child_entry(Some("X"),Some("value"),"FD");
    assert(entry == Ok(Some(("X","value"))));
    let never = |_:&'static str| -> (v:Vec<u8>) requires false { Vec::new() };
    let skip = package_path("Package",|_:&'static str| -> (p:Option<Option<u8>>) requires false { None },never);
    assert(skip == Ok(None));
    let missing = package_path("package",|_:&'static str| -> (p:Option<Option<u8>>)
        ensures p == None { None },never);
    assert(missing matches Err(e) && e@ == "E_RELEASE_EXECUTION: registered release Git tool is missing"@);
    let parent = package_path("package",|_:&'static str| -> (p:Option<Option<u8>>)
        ensures p == Some(None) { Some(None) },never);
    assert(parent matches Err(e) && e@ == "E_RELEASE_EXECUTION: registered release Git tool has no parent"@);
    let git = |s:&'static str| -> (p:Option<Option<u8>>) requires s@ == "git"@,
        ensures p == Some(Some(9)) { Some(Some(9)) };
    let search = package_path("package",git,|k:&'static str| -> (v:Vec<u8>)
        requires k@ == "PATH"@, ensures v@ == seq![3u8,9u8,1u8] { vec![3,9,1] });
    assert(search matches Ok(Some(v)) && v@ =~= seq![9u8,3u8,9u8,1u8]);
    let alone = package_path("package",git,|_:&'static str| -> (v:Vec<u8>)
        ensures v.len() == 0 { Vec::new() });
    assert(alone matches Ok(Some(v)) && v@ =~= seq![9u8]);
}

#[cfg(verus_keep_ghost)]
fn signal_precedes_transport_and_preserves_both_streams<J:policy::execution::Journal<u8>>(
    log:&mut J, c:policy::process::CapturedProcess)
    requires c.child_exit == Some(-9i32), c.failures.len() == 1,
        c.stdout.failures.len() == 2, c.stderr.failures.len() == 3,
{
    use policy::execution::{complete_command, JournalEvent};
    let mut child = None;
    let argv = ["a b".to_string()];
    let ghost n = log.events().len() as int;
    let r = complete_command(log,&mut child,"verification",Some("check"),&argv,c,11);
    assert(child matches Some(f) && f.0@ == "verification"@ && f.1 == -9 && (r matches Err(e) && e@ == f.2@));
    assert(log.events().len() == n+5);
    assert(log.events()[n as int] matches JournalEvent::Failure(p,op,code,args,out,err,prior,m,saved)
        && p == "verification"@ && op == Some("check"@) && code == -9 && args == argv@
        && out == c.stdout.bytes@ && err == c.stderr.bytes@ && prior == 11 && m == child.unwrap().2
        && log.events()[n+1] == JournalEvent::Record(saved));
    assert(log.events()[n+2] == JournalEvent::Errors("original process transport"@,c.failures@));
    assert(log.events()[n+3] == JournalEvent::Errors("original process transport"@,c.stdout.failures@));
    assert(log.events()[n+4] == JournalEvent::Errors("original process transport"@,c.stderr.failures@));
}

#[cfg(verus_keep_ghost)]
fn missing_exit_and_incomplete_stream_cannot_pass<J:policy::execution::Journal<u8>>(
    log:&mut J, absent:policy::process::CapturedProcess, broken:policy::process::CapturedProcess,
    ok:policy::process::CapturedProcess)
    requires absent.child_exit.is_none(), broken.child_exit == Some(0i32), !broken.stdout.complete,
        ok.child_exit == Some(0i32), ok.captured(),
{
    use policy::execution::{complete_command,JournalEvent};
    let mut child = None;
    let ghost n = log.events().len() as int;
    let first = complete_command(log,&mut child,"build",None,&[],absent,7);
    assert(child.is_none() && log.events()[n as int] == JournalEvent::Record(7u8));
    assert(first matches Err(e) && e@ == "E_RELEASE_EXECUTION: original process or output transport failed"@);
    child = Some(("old".to_string(),41,"original".to_string()));
    let second = complete_command(log,&mut child,"build",None,&[],broken,8);
    assert(second matches Err(e) && e@ == "original"@);
    let last = complete_command(log,&mut child,"build",None,&[],ok,9);
    assert(last == Ok(ok.stdout.bytes));
    assert(child matches Some(f) && f.0@ == "old"@ && f.1 == 41);
}

#[cfg(verus_keep_ghost)]
fn final_read_precedes_source_verdict() {
    use policy::execution::{fixed_source,SourceCheck};
    let failed = fixed_source(Err("decode".to_string()),None,None);
    assert(failed matches Err(e) && e@ == "decode"@);
    let missing = fixed_source(Ok(SourceCheck {status:vec![],commit:String::new(),tree:String::new()}),
        Some(""),None);
    assert(missing matches Err(e) && e@ == "E_RELEASE_EXECUTION: fixed release source changed during unit"@);
    let dirty = fixed_source(Ok(SourceCheck {status:vec![32],commit:"s".to_string(),tree:"t".to_string()}),
        Some("s"),Some("t"));
    assert(dirty matches Err(e) && e@ == "E_RELEASE_EXECUTION: fixed release source changed during unit"@);
    let clean = fixed_source(Ok(SourceCheck {status:vec![],commit:"s".to_string(),tree:"t".to_string()}),
        Some("s"),Some("t"));
    assert(clean == Ok(()));
}

#[cfg(verus_keep_ghost)]
fn final_git_errors_keep_the_observed_prefix<S:policy::execution::SourceRead>(io:&mut S) {
    use policy::execution::{read_source,SourceEvent};
    let ghost before = io.reads();
    let ghost n = before.len() as int;
    let result = read_source(io);
    let ghost after = io.reads();
    if let Err(e) = result {
        assert(n < after.len() <= n+3);
        proof {
            if after.len() == n+1 {
                assert(after[n] == SourceEvent::Status("source-clean-final"@,
                    seq!["status","--porcelain","--untracked-files=normal"],Err(e)));
            } else if after.len() == n+2 {
                assert(after[n+1] == SourceEvent::Identity("source-final"@,seq!["rev-parse","HEAD"],Err(e)));
            } else {
                assert(after[n+2] == SourceEvent::Identity("tree-final"@,seq!["rev-parse","HEAD^{tree}"],Err(e)));
            }
        }
    } else {
        assert(after.len() == n+3);
    }
}

#[cfg(verus_keep_ghost)]
fn only_builds_read_the_requested_original(unit:&policy::recipe::Unit, failed:bool) {
    use policy::recipe::Unit;
    let result = policy::receipt::read_build(unit,
        |selected:&Unit| -> (r:Result<u8,String>)
            requires selected == unit, selected is Build,
            ensures if failed { r matches Err(e) && e@ == "pin"@ } else { r == Ok(9u8) }
            { if failed { Err("pin".to_string()) } else { Ok(9u8) } });
    match unit {
        Unit::Build {asset,..} => {
            assert(failed ==> (result matches Err(e) && e@ == "pin"@));
            assert(!failed ==> (result matches Ok(p) && p.0@ == asset@ && p.1 == 9));
        },
        _ => assert(result matches Err(e)
            && e@ == "E_RELEASE_RECEIPT: selected executable producer is not a build unit"@),
    }
}

#[cfg(verus_keep_ghost)]
fn executable_receipt_mode_is_checked_before_cast(hash:&str)
    requires hash.spec_bytes().len() == 64, delivery::lower_hex(hash.spec_bytes()),
{
    use policy::transport::decode_executable;
    assert(420u32 & 73u32 == 0) by(bit_vector);
    assert(4095u32 & 73u32 != 0) by(bit_vector);
    let digest = decode_executable(None,None,None);
    assert(digest matches Err(e) && e@ == "E_RELEASE_TRANSPORT: invalid executable digest"@);
    let size = decode_executable(Some(hash),None,None);
    assert(size matches Err(e) && e@ == "E_RELEASE_TRANSPORT: invalid executable size"@);
    let wide = decode_executable(Some(hash),Some(0),Some(4294967297));
    assert(wide matches Err(e) && e@ == "E_RELEASE_TRANSPORT: invalid executable mode"@);
    let plain = decode_executable(Some(hash),Some(0),Some(420));
    assert(plain matches Err(e) && e@ == "E_RELEASE_TRANSPORT: missing executable mode"@);
    let upper = decode_executable(Some(hash),Some(u64::MAX),Some(4095));
    assert(upper matches Ok(id) && id.sha256@ == hash@ && id.size == u64::MAX && id.mode == 4095);
}

#[cfg(verus_keep_ghost)]
fn invalid_members_never_lookup_the_archive(hash:&str, absent:bool,extra:bool,clear:bool,bad_mode:bool,
    bad_path:bool)
    requires hash.spec_bytes().len() == 64, delivery::lower_hex(hash.spec_bytes()),
{
    use policy::receipt::{BuildMember,StagedFile,import_member};
    use policy::transport::{ArchiveIdentity,ExecutableIdentity};
    assert(1u32 & 73u32 != 0) by(bit_vector);
    proof { reveal_strlit("other"); reveal_strlit("executable.tar"); }
    let file = StagedFile {path:"out/bin",digest:Some(hash),size:Some(8),
        mode:if bad_mode { None } else { Some(1) },clear};
    let m = BuildMember {count:if extra {2} else {1},key:Some("bin"),path:Some("out/bin"),file,
        archive:if bad_path { Some("other") } else { Some("executable.tar") },digest:None,size:None};
    let r = import_member("bin",if absent { None } else { Some(m) },
        |_:&str| -> (r:Result<u8,String>) requires false { Ok(0u8) },
        |_:u8,_:ArchiveIdentity,_:ExecutableIdentity,_:&str| -> (r:Result<(),String>) requires false { Ok(()) });
    if absent {
        assert(r matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing build asset identities"@);
    } else if extra || !clear {
        assert(r matches Err(e) && e@ == "E_RELEASE_RECEIPT: build asset membership/path differs"@);
    } else if bad_mode {
        assert(r matches Err(e) && e@ == "E_RELEASE_TRANSPORT: invalid executable mode"@);
    } else if bad_path {
        assert(r matches Err(e) && e@ == "E_RELEASE_RECEIPT: invalid executable transport declaration"@);
    } else {
        assert(r matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing sha256"@);
    }
}

#[cfg(verus_keep_ghost)]
fn import_keeps_the_selected_path_and_both_identities(hash:&str,tar:&str,missing:bool,changed:bool)
    requires hash.spec_bytes().len() == 64, delivery::lower_hex(hash.spec_bytes()),
        tar.spec_bytes().len() == 64, delivery::lower_hex(tar.spec_bytes()), tar@.len() > 0,
{
    use policy::receipt::{BuildMember,StagedFile,import_member};
    use policy::transport::{ArchiveIdentity,ExecutableIdentity};
    assert(493u32 & 73u32 != 0) by(bit_vector);
    let file = StagedFile { path:"out/bin",digest:Some(hash),size:Some(7),mode:Some(493),clear:true };
    let m = BuildMember {count:1,key:Some("bin"),path:Some("out/bin"),file,
        archive:Some("executable.tar"),digest:Some(tar),size:Some(2048)};
    let result = import_member("bin",Some(m),
        |name:&str| -> (r:Result<u8,String>)
            requires name == "executable.tar",
            ensures if missing { r matches Err(e) && e@ == "lookup"@ } else { r == Ok(3u8) }
            { if missing { Err("lookup".to_string()) } else { Ok(3u8) } },
        |p:u8,a:ArchiveIdentity,e:ExecutableIdentity,path:&str| -> (r:Result<(),String>)
            requires !missing, p == 3, path == "out/bin", a.sha256@ == tar@, a.size == 2048,
                e.sha256@ == hash@, e.size == 7, e.mode == 493,
            ensures if changed { r matches Err(err) && err@ == "bytes"@ } else { r == Ok(()) }
            { if changed { Err("bytes".to_string()) } else { Ok(()) } });
    assert(missing ==> (result matches Err(e) && e@ == "lookup"@));
    assert(!missing && changed ==> (result matches Err(e) && e@ == "bytes"@));
    assert(!missing && !changed ==> result == Ok(()));
}

#[cfg(verus_keep_ghost)]
fn literal_tracking_keeps_path_order_and_duplicates() {
    let targets = ["b b",":(glob)*","b b"];
    let args = policy::execution::literal_args(&targets);
    assert(policy::execution::arguments(args@).len() == 7);
    let ghost expected = seq!["--literal-pathspecs","ls-files","-z","--","b b",":(glob)*","b b"];
    assert(args.len() == 7);
    assert forall|i:int| 0 <= i < 7 implies #[trigger] args@[i]@ == expected[i]@ by {
        assert(policy::execution::arguments(args@)[i] == args@[i]@);
    }
}

#[cfg(verus_keep_ghost)]
fn empty_and_failed_tracking_stop_at_the_right_event<F,T,P:policy::execution::Pipeline<F,T,policy::staging::Staging>>(
    io:&mut P,s:&policy::staging::Staging)
{
    use policy::execution::{Event,check_targets};
    let ghost before = io.log();
    let result = check_targets(io,s);
    proof {
        if s.targets().len() == 0 {
            assert(io.log() == before && result == Ok(()));
        } else {
            assert(io.log().len() == before.len()+1);
            let last = io.log().last();
            assert(last matches Event::Track(phase,args,reply) &&
                phase == "consumer-tracking"@ && args.len() == s.targets().len()+4 &&
                match reply {
                    Err(e) => result == Err(e),
                    Ok(bytes) => if bytes.len() > 0 { result matches Err(e) &&
                        e@ == "E_RELEASE_EXECUTION: release consumer destination is tracked by Git"@ }
                    else { result == Ok(()) },
                });
        }
    }
}

#[cfg(verus_keep_ghost)]
fn copy_failure_keeps_the_new_snapshot_and_wins<F,T,P:policy::execution::Pipeline<F,T,u8>>(io:&mut P) {
    use policy::execution::{copy_and_record,Event};
    let ghost n = io.log().len() as int;
    let result = copy_and_record(io,7);
    let ghost events = io.log();
    assert(events.len() == n+3);
    assert(events[n+1] matches Event::Observe(s,phase,op,ok,saved) && s == 7 &&
        phase == "staged"@ && op == None && events[n+2] == Event::Save(saved) &&
        (events[n] matches Event::Copy(initial,copied) && initial == 7 &&
            match copied {
                Err(e) => result == Err(e),
                Ok(()) => if !ok { result matches Err(e) &&
                    e@ == "E_RELEASE_EXECUTION: release staging identity mismatch"@ }
                    else { result == Ok(saved) },
            }));
}

#[cfg(verus_keep_ghost)]
fn changed_mode_or_failed_read_forbids_copy(b:&policy::staging::Binding)
    requires b.expected.sha256@ == "sha"@, b.expected.size == 9, b.expected.mode == 493,
{
    use policy::staging::copy_binding;
    use policy::transport::ExecutableIdentity;
    let never = |_:&String,_:&String,_:&ExecutableIdentity| -> (r:Result<(),String>) requires false { Ok(()) };
    let missing = copy_binding(b,|_:&String| -> (r:Result<ExecutableIdentity,String>)
        ensures r matches Err(e) && e@ == "unreadable"@ { Err("unreadable".to_string()) },never);
    assert(missing matches Err(e) && e@ == "unreadable"@);
    let changed = copy_binding(b,|_:&String| -> (r:Result<ExecutableIdentity,String>)
        ensures r matches Ok(id) && id.sha256@ == "sha"@ && id.size == 9 && id.mode == 448
        { Ok(ExecutableIdentity{sha256:"sha".to_string(),size:9,mode:448}) },never);
    assert(changed matches Err(e) && e@ == "E_RELEASE_STAGING: selected source changed before staging"@);
}

#[cfg(verus_keep_ghost)]
fn matching_source_copies_to_the_bound_destination(b:&policy::staging::Binding)
    requires b.source@ == "out/tool"@, b.destination@ == "bin/x"@,
        b.expected.sha256@ == "sha"@, b.expected.size == 9, b.expected.mode == 493,
{
    use policy::transport::ExecutableIdentity;
    let copied = policy::staging::copy_binding(b,
        |s:&String| -> (r:Result<ExecutableIdentity,String>)
            requires s@ == "out/tool"@,
            ensures r matches Ok(id) && id.sha256@ == "sha"@ && id.size == 9 && id.mode == 493
            { Ok(ExecutableIdentity{sha256:"sha".to_string(),size:9,mode:493}) },
        |s:&String,d:&String,id:&ExecutableIdentity| -> (r:Result<(),String>)
            requires s@ == "out/tool"@, d@ == "bin/x"@, id.sha256@ == "sha"@, id.size == 9, id.mode == 493,
            ensures r matches Err(e) && e@ == "blocked"@ { Err("blocked".to_string()) });
    assert(copied matches Err(e) && e@ == "blocked"@);
}

#[cfg(verus_keep_ghost)]
fn first_mismatch_still_observes_both_paths_of_next_binding<'a,M:policy::staging::Snapshot<'a>>(
    io:&mut M,rows:&'a [policy::staging::Binding])
    requires rows.len() == 2,
{
    let ghost n = io.reads().len() as int;
    let ok = policy::staging::snapshot(rows,io);
    let ghost after = io.reads();
    assert(after.len() == n+4);
    assert(after[n+2*0].0 == rows[0].source@ && after[n+1].0 == rows[0].destination@);
    assert(after[n+2*1].0 == rows[1].source@ && after[n+3].0 == rows[1].destination@);
    assert(!after[n].4 || after[n+1].3 != Some(rows[0].expected.mode as u64)
        || after[n+2].1 != Some(rows[1].expected.sha256@) || after[n+3].2 != Some(rows[1].expected.size) ==> !ok);
}

#[cfg(verus_keep_ghost)]
fn package_eligibility_precedes_the_manifest_read() {
    use policy::native_delivery::package_manifest;
    let never = || -> (r:Result<(String,u64),String>) requires false { Err(String::new()) };
    let measure = || -> (r:Result<(String,u64),String>)
        ensures r matches Ok(v) && v.0@ == "sha"@ && v.1 == 9
        { Ok(("sha".to_string(),9u64)) };
    let schema = Some("chrono-release/v1");
    let fields = &[Some("v"),Some("c"),Some("t")];
    let pinned = &["v","c","t"];
    let members:&[&str] = &["tool","other"];
    let missing = package_manifest(None,members,None,fields,pinned,2,None,never);
    let wrong = package_manifest(Some(members),members,schema,fields,pinned,2,None,never);
    let extra = package_manifest(Some(members),&["tool"],schema,fields,pinned,1,None,never);
    let absent = package_manifest(Some(members),members,schema,fields,pinned,1,None,measure);
    let ok = package_manifest(Some(members),members,schema,fields,pinned,1,Some("sha"),measure);
    let mismatch = "E_RELEASE_DELIVERY: platform package differs from the selected collector";
    assert(missing matches Err(e) && e@ == "E_RELEASE_DELIVERY: missing declared platform"@);
    assert(wrong matches Err(e) && e@ == mismatch@);
    assert(extra matches Err(e) && e@ == mismatch@);
    assert(absent matches Err(e) && e@ == mismatch@);
    assert(ok == Ok(members));
}

#[cfg(verus_keep_ghost)]
fn package_asset_requires_both_records_for_the_same_file() {
    use policy::native_delivery::package_asset;
    proof {
        reveal_strlit("a"); reveal_strlit("-"); reveal_strlit("p"); reveal_strlit("a-p");
        assert("a-p"@ =~= "a"@ + "-"@ + "p"@);
    }
    let read = |path:&str| -> (r:Result<(String,u64),String>)
        requires path@ == "a-p"@,
        ensures r matches Ok(v) && v.0@ == "sha"@ && v.1 == 7
        { Ok(("sha".to_string(),7u64)) };
    let row = (Some("a-p"),Some("sha"),Some(7u64));
    let valid = package_asset("a","p",row,row,read);
    let missing = package_asset("a","p",row,(row.0,None,row.2),read);
    let short = package_asset("a","p",(row.0,row.1,Some(6)),row,read);
    assert(valid == Ok(()));
    assert(missing matches Err(e) && e@ == "E_RELEASE_DELIVERY: platform asset differs: "@ + "a"@);
    assert(short matches Err(e) && e@ == "E_RELEASE_DELIVERY: platform asset differs: "@ + "a"@);
}

#[cfg(verus_keep_ghost)]
fn package_stops_at_the_first_bad_file_before_processes() {
    use policy::native_delivery::{retained_files,package_contents,checked_rows};
    let read = |_:usize,row:&u8| -> (r:Result<(),String>)
        ensures if *row == 1 { r == Ok(()) } else { r matches Err(e) && e@ == "file"@ }
        { if *row == 1 { Ok(()) } else { Err("file".to_string()) } };
    let files:&[u8] = &[1u8,2u8];
    let no_files:&[u8] = &[];
    let empty = retained_files(Some(no_files),read);
    let broken = retained_files(Some(files),read);
    assert(empty is Ok) by {
        if let Err(e) = empty { assert(checked_rows(no_files,read,Err(e))); }
    }
    assert(broken matches Err(e) && e@ == "file"@) by {
        if broken is Ok { assert(read.ensures((1usize,&files[1]),Ok(()))); }
    }
    let good = |_:usize,_:&&str| -> (r:Result<(),String>) ensures r == Ok(()) { Ok(()) };
    let bad = |_:usize,_:&&str| -> (r:Result<(),String>)
        ensures r matches Err(e) && e@ == "unit"@ { Err("unit".to_string()) };
    let ids:&[&str] = &["build"];
    let unit = package_contents(&["tool"],good,Some(ids),ids,bad,None,read);
    assert(!checked_rows(ids,bad,Ok(()))) by { assert(!bad.ensures((0usize,&ids[0]),Ok(()))); }
    assert(unit matches Err(e) && e@ == "unit"@);
    let none = package_contents(&["tool"],good,Some(ids),ids,good,Some(&[]),read);
    assert(none matches Err(e) && e@ == "E_RELEASE_DELIVERY: missing collector processes"@);
    let jobs:&[u8] = &[1u8];
    let assets:&[&str] = &["tool"];
    let ok = package_contents(assets,good,Some(ids),ids,good,Some(jobs),read);
    assert(ok is Ok) by {
        if let Err(e) = ok {
            assert(!checked_rows(assets,good,Err(e)));
            assert(!checked_rows(ids,good,Err(e)));
            assert(checked_rows(jobs,read,Err(e)));
        }
    }
}

#[cfg(verus_keep_ghost)]
fn collector_streams_follow_a_zero_exit_in_order() {
    use policy::native_delivery::collector_process;
    proof { reveal_strlit("stdout"); reveal_strlit("stderr"); }
    let never = |_:&'static str| -> (r:Result<(),String>) requires false { Ok(()) };
    let first = |s:&'static str| -> (r:Result<(),String>)
        requires s@ == "stdout"@,
        ensures r matches Err(e) && e@ == "first"@
        { Err("first".to_string()) };
    let second = |s:&'static str| -> (r:Result<(),String>)
        ensures if s@ == "stdout"@ { r == Ok(()) } else { r matches Err(e) && e@ == "second"@ }
        { if str::eq(s,"stdout") { Ok(()) } else { Err("second".to_string()) } };
    let exit = collector_process(None,never);
    let stdout = collector_process(Some(0),first);
    let stderr = collector_process(Some(0),second);
    assert(exit matches Err(e) && e@ == "E_RELEASE_DELIVERY: failed original collector process"@);
    assert(stdout matches Err(e) && e@ == "first"@);
    assert(stderr matches Err(e) && e@ == "second"@);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn promotion_does_not_refresh_the_original_platform_time_window() {
    let valid = delivery::original_spans(2, 1000000001, Some(1), Some(1000000000), 1, 1);
    let late = delivery::original_spans(2, 1000000002, Some(1), Some(1000000001), 1, 1);
    let missing = delivery::original_spans(2, 3, None, Some(1), 1, 1);
    let rewritten = delivery::original_spans(2, 3, Some(1), Some(1), 1, 1);
    let reversed = delivery::original_spans(2, 1, Some(1), Some(0), 1, 1);
    let unit = delivery::original_spans(2, 1000000003, Some(1), Some(1000000002), 1, 2);
    expect_recipe(valid && !late && !missing && !rewritten && !reversed && !unit);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn promotion_requires_the_original_run_event_and_complete_workflow_head() {
    proof {
        reveal_strlit("workflow_run"); reveal_strlit("workflow_dispatch"); reveal_strlit("push");
        assert("push"@.len() != "workflow_run"@.len());
        assert("push"@.len() != "workflow_dispatch"@.len());
    }
    let head = [97u8; 40];
    let head_bytes: &[u8] = &head;
    proof {
        assert(head_bytes@ == head@);
        assert(head_bytes@.len() == 40);
        assert forall|i: int| 0 <= i < head_bytes@.len() implies head_bytes@[i] == 97 by {
            assert(head@[i] == 97);
        }
        assert(head_bytes@[0] == 97);
        assert(exists|i: int| 0 <= i < head_bytes@.len() && head_bytes@[i] != 48);
        assert(delivery::release_oid(head_bytes@));
        assert(delivery::text_pair((Some("workflow_run"), "workflow_run")));
        assert(delivery::text_pair((Some("workflow_dispatch"), "workflow_dispatch")));
    }
    let numbers = [(Some(2u64),2u64)];
    let no_numbers: &[(Option<u64>, u64)] = &[];
    let no_texts: &[(Option<&str>, &str)] = &[];
    let raw_head = Some(head_bytes);
    let valid = delivery::promotion_run(&numbers, no_texts, Some("workflow_run"), raw_head);
    let manual = delivery::promotion_run(no_numbers, no_texts, Some("workflow_dispatch"), raw_head);
    proof {
        // 显式实例化固定切片与 Option 输入；预期结果仍在下方独立断言。
        assert forall|i: int| 0 <= i < numbers.len() implies numbers@[i].0 == Some(numbers@[i].1) by {}
        assert forall|i: int| 0 <= i < no_numbers.len() implies no_numbers@[i].0 == Some(no_numbers@[i].1) by {}
        assert forall|i: int| 0 <= i < no_texts.len() implies delivery::text_pair(no_texts@[i]) by {}
        assert(match raw_head { Some(value) => delivery::release_oid(value@), None => false });
    }
    let wrong = delivery::promotion_run(&[], &[], Some("push"), Some(head_bytes));
    let missing = delivery::promotion_run(&[], &[], None, Some(head_bytes));
    let short = delivery::promotion_run(&[], &[], Some("workflow_run"), Some(&[97u8]));
    let attempt = delivery::promotion_run(&[(Some(3),2)], &[], Some("workflow_run"), Some(head_bytes));
    expect_recipe(valid);
    expect_recipe(manual);
    expect_recipe(!wrong);
    expect_recipe(!missing);
    expect_recipe(!short);
    expect_recipe(!attempt);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn delivery_missing_fields_are_not_empty_or_zero_values() {
    proof { reveal_strlit(""); }
    let text = delivery::text_fields(&[(None, "")]);
    let number = delivery::number_fields(&[(None, 0)]);
    let boolean = delivery::boolean_fields(&[(None, false)]);
    let complete = delivery::number_fields(&[(Some(0), 0), (Some(u64::MAX), u64::MAX)]);
    let changed = delivery::number_fields(&[(Some(0), 0), (Some(1), u64::MAX)]);
    expect_recipe(!text && !number && !boolean && complete && !changed);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn delivery_requires_all_full_text_fields() {
    proof {
        reveal_strlit("source"); reveal_strlit("source-extra");
        assert("source"@.len() != "source-extra"@.len());
    }
    let exact = delivery::text_fields(&[(Some("source"), "source")]);
    let prefix = delivery::text_fields(&[(Some("source-extra"), "source")]);
    let missing = delivery::text_fields(&[(Some("source"), "source"), (None, "source")]);
    expect_recipe(exact && !prefix && !missing);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn delivery_decimal_ids_reject_zero_leading_zero_and_non_digits() {
    let positive = delivery::decimal_text(&[49u8,50], false);
    let component = delivery::decimal_text(&[48u8], true);
    let zero_id = delivery::decimal_text(&[48u8], false);
    let leading = delivery::decimal_text(&[48u8,49], true);
    let sign = delivery::decimal_text(&[45u8,49], false);
    let suffix = delivery::decimal_text(&[49u8,120], false);
    expect_recipe(positive && component && !zero_id && !leading && !sign && !suffix);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn delivery_public_versions_require_a_complete_draft_or_exact_existing_assets() {
    let draft = delivery::draft_state(Some(true), 99);
    let complete = delivery::draft_state(Some(false), 0);
    let incomplete = delivery::draft_state(Some(false), 1);
    let unknown = delivery::draft_state(None, 0);
    let zero = delivery::positive(Some(0));
    let maximum = delivery::positive(Some(u64::MAX));
    expect_recipe(draft == 1 && complete == 0 && incomplete == 2 && unknown == 2 && !zero && maximum);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn delivery_only_treats_the_original_explicit_404_as_absent() {
    proof {
        reveal_strlit("404"); reveal_strlit("Not Found"); reveal_strlit("403");
        assert("403"@[2] != "404"@[2]);
    }
    let success = delivery::api_outcome(0, None, None, false);
    let absent = delivery::api_outcome(1, Some("404"), Some("Not Found"), true);
    let denied = delivery::api_outcome(1, Some("403"), Some("Not Found"), true);
    let forbidden_absence = delivery::api_outcome(1, Some("404"), Some("Not Found"), false);
    let failed = delivery::api_outcome(2, Some("404"), Some("Not Found"), true);
    expect_recipe(success == 0 && absent == 1 && denied == 2 && forbidden_absence == 2 && failed == 2);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn delivery_asset_names_do_not_allow_paths_or_parent_components() {
    let name = [97u8,45,49,46,95];
    let dots = [46u8,46];
    let dot = [46u8];
    let slashed = [97u8,47,98];
    let line = [97u8,10];
    proof {
        assert(name@ =~= seq![97u8,45,49,46,95]);
        assert(dots@ =~= seq![46u8,46]);
        assert(dot@ =~= seq![46u8]);
        assert(slashed@ =~= seq![97u8,47,98]);
        assert(line@ =~= seq![97u8,10]);
    }
    let valid = delivery::name(&name);
    let parent = delivery::name(&dots);
    let current = delivery::name(&dot);
    let path = delivery::name(&slashed);
    let newline = delivery::name(&line);
    expect_recipe(valid && !parent && !current && !path && !newline);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn delivery_channel_and_requested_version_are_exact() {
    proof {
        reveal_strlit(""); reveal_strlit("build"); reveal_strlit("preview"); reveal_strlit("stable"); reveal_strlit("Preview"); reveal_strlit("v1.2.3"); reveal_strlit("v1.2.3-beta.1");
        assert("preview"@.len() != "build"@.len());
        assert("stable"@.len() != "build"@.len());
        assert("stable"@.len() != "preview"@.len());
        assert("Preview"@.len() != "build"@.len());
        assert("Preview"@.len() != "stable"@.len());
        assert("Preview"@[0] != "preview"@[0]);
        assert("v1.2.3"@.len() != "v1.2.3-beta.1"@.len());
    }
    let build = delivery::channel("");
    let preview = delivery::channel("preview");
    let stable = delivery::channel("stable");
    let unknown = delivery::channel("Preview");
    let derived = delivery::requested_version(1, "", "v1.2.3", "v1.2.3-beta.1");
    let override_version = delivery::requested_version(1, "v1.2.3", "v1.2.3", "v1.2.3");
    let final_version = delivery::requested_version(2, "v1.2.3", "v1.2.3", "v1.2.3");
    let prerelease = delivery::requested_version(2, "v1.2.3-beta.1", "v1.2.3", "v1.2.3-beta.1");
    expect_recipe(build == 0 && preview == 1 && stable == 2 && unknown == 3
        && derived && !override_version && final_version && !prerelease);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn frontend_header_requires_the_original_source_platform_and_github_role() {
    proof {
        reveal_strlit("chrono-release-frontend/v1"); reveal_strlit("other");
        reveal_strlit("commit"); reveal_strlit("other-commit");
        reveal_strlit("tree"); reveal_strlit("other-tree");
        reveal_strlit("system"); reveal_strlit("other-system");
        reveal_strlit("machine"); reveal_strlit("other-machine");
        assert("chrono-release-frontend/v1"@.len() != "other"@.len());
        assert("commit"@.len() != "other-commit"@.len());
        assert("tree"@.len() != "other-tree"@.len());
        assert("system"@.len() != "other-system"@.len());
        assert("machine"@.len() != "other-machine"@.len());
    }
    let same=policy::frontend_header("chrono-release-frontend/v1",true,"commit","tree","system","machine","commit","tree","system","machine");
    let schema=policy::frontend_header("other",true,"commit","tree","system","machine","commit","tree","system","machine");
    let role=policy::frontend_header("chrono-release-frontend/v1",false,"commit","tree","system","machine","commit","tree","system","machine");
    let commit=policy::frontend_header("chrono-release-frontend/v1",true,"other-commit","tree","system","machine","commit","tree","system","machine");
    let tree=policy::frontend_header("chrono-release-frontend/v1",true,"commit","other-tree","system","machine","commit","tree","system","machine");
    let system=policy::frontend_header("chrono-release-frontend/v1",true,"commit","tree","other-system","machine","commit","tree","system","machine");
    let machine=policy::frontend_header("chrono-release-frontend/v1",true,"commit","tree","system","other-machine","commit","tree","system","machine");
    expect_recipe(same && !schema && !role && !commit && !tree && !system && !machine);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn frontend_installation_requires_exactly_the_declared_tool_and_digest() {
    proof {
        reveal_strlit(".chrono-harness/bin/chrono-host-release"); reveal_strlit("other");
        reveal_strlit("hash"); reveal_strlit("other-hash");
        assert(".chrono-harness/bin/chrono-host-release"@.len() != "other"@.len());
        assert("hash"@.len() != "other-hash"@.len());
    }
    let same=policy::frontend_installation(1,1,".chrono-harness/bin/chrono-host-release",".chrono-harness/bin/chrono-host-release","hash","hash");
    let missing=policy::frontend_installation(1,0,".chrono-harness/bin/chrono-host-release",".chrono-harness/bin/chrono-host-release","hash","hash");
    let extra=policy::frontend_installation(2,1,".chrono-harness/bin/chrono-host-release",".chrono-harness/bin/chrono-host-release","hash","hash");
    let tool=policy::frontend_installation(1,1,"other","other","hash","hash");
    let path=policy::frontend_installation(1,1,".chrono-harness/bin/chrono-host-release","other","hash","hash");
    let hash=policy::frontend_installation(1,1,".chrono-harness/bin/chrono-host-release",".chrono-harness/bin/chrono-host-release","other-hash","hash");
    expect_recipe(same && !missing && !extra && !tool && !path && !hash);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn non_rust_verification_and_collection_do_not_require_rust() {
    let verification = policy::requires_rust(&Invocation::Verify { rust_toolchain: false });
    let collection = policy::requires_rust(&Invocation::Collect);
    expect_recipe(!verification && !collection);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn build_and_explicit_verification_require_rust() {
    let build = policy::requires_rust(&Invocation::Build);
    let verification = policy::requires_rust(&Invocation::Verify { rust_toolchain: true });
    expect_recipe(build && verification);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn executable_modes_require_a_regular_file_and_an_execute_bit() {
    proof {
        assert(493u32 & 73u32 == 73u32) by (bit_vector);
        assert(420u32 & 73u32 == 0u32) by (bit_vector);
        assert(1u32 & 73u32 == 1u32) by (bit_vector);
        assert(4095u32 & 73u32 == 73u32) by (bit_vector);
    }
    let normal = policy::executable_file(true, 493);
    let data = policy::executable_file(true, 420);
    let directory = policy::executable_file(false, 493);
    let lowest = policy::executable_file(true, 1);
    let special = policy::executable_file(true, 4095);
    let unknown = policy::executable_file(true, 4096);
    expect_recipe(normal && !data && !directory && lowest && special && !unknown);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn executable_identity_requires_the_full_digest_size_and_mode() {
    proof {
        reveal_strlit("hash"); reveal_strlit("hashx"); reveal_strlit("Hash");
        assert("hash"@.len() != "hashx"@.len());
        assert("hash"@[0] != "Hash"@[0]);
    }
    let same = policy::same_executable("hash", 7, 489, "hash", 7, 489);
    let digest = policy::same_executable("Hash", 7, 489, "hash", 7, 489);
    let prefix = policy::same_executable("hashx", 7, 489, "hash", 7, 489);
    let size = policy::same_executable("hash", 8, 489, "hash", 7, 489);
    let mode = policy::same_executable("hash", 7, 493, "hash", 7, 489);
    expect_recipe(same && !digest && !prefix && !size && !mode);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn tar_entry_requires_the_exact_regular_name_size_and_mode() {
    let name = [101u8,120,101,99,117,116,97,98,108,101];
    proof { assert(name@ =~= seq![101u8,120,101,99,117,116,97,98,108,101]); }
    let same = policy::executable_entry(&name, true, 7, 489, 7, 489);
    let link = policy::executable_entry(&name, false, 7, 489, 7, 489);
    let size = policy::executable_entry(&name, true, 8, 489, 7, 489);
    let mode = policy::executable_entry(&name, true, 7, 493, 7, 489);
    let traversal = [46u8,46,47,101,120,101,99,117,116,97,98,108,101];
    let path = policy::executable_entry(&traversal, true, 7, 489, 7, 489);
    let empty: [u8; 0] = [];
    proof { vstd::array::array_len_matches_n(&empty); }
    let absent = policy::executable_entry(&empty, true, 7, 489, 7, 489);
    expect_recipe(same);
    expect_recipe(!link);
    expect_recipe(!size);
    expect_recipe(!mode);
    expect_recipe(!path);
    expect_recipe(!absent);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn child_failure_wins_over_forwarding_retention_and_receipt_failures() {
    let ordinary = policy::result_exit(Some(41), false);
    let auxiliary = policy::result_exit(Some(41), true);
    let lowest = policy::result_exit(Some(1), true);
    let highest = policy::result_exit(Some(255), true);
    expect_recipe(ordinary == 41 && auxiliary == 41 && lowest == 1 && highest == 255);
    let success = policy::passed(Some(41), true);
    expect_recipe(!success);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn successful_child_fails_when_evidence_cannot_be_published() {
    let success = policy::result_exit(Some(0), false);
    let failure = policy::result_exit(Some(0), true);
    let passed = policy::passed(Some(0), false);
    let rejected = policy::passed(Some(0), true);
    expect_recipe(success == 0 && failure == 2 && passed && !rejected);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn missing_child_status_is_never_success() {
    let no_error = policy::result_exit(None, false);
    let with_error = policy::result_exit(None, true);
    let passed = policy::passed(None, false);
    expect_recipe(no_error == 2 && with_error == 2 && !passed);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn child_signal_survives_auxiliary_io_failures() {
    let killed = policy::result_exit(Some(-9), false);
    let killed_with_io_failure = policy::result_exit(Some(-9), true);
    let first = policy::result_exit(Some(-1), true);
    let last = policy::result_exit(Some(-127), true);
    expect_recipe(killed == 137 && killed_with_io_failure == 137 && first == 129 && last == 255);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn old_success_cannot_hide_current_failed_cancelled_or_skipped_needs() {
    let failed = policy::selected_producer(&DependencyResult::Failure, "run", "run", 1, 2, "artifact");
    let cancelled = policy::selected_producer(&DependencyResult::Cancelled, "run", "run", 1, 2, "artifact");
    let skipped = policy::selected_producer(&DependencyResult::Skipped, "run", "run", 1, 2, "artifact");
    expect_recipe(!failed && !cancelled && !skipped);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn successful_current_needs_can_select_the_original_earlier_attempt() {
    proof { reveal_strlit("run"); reveal_strlit("artifact"); }
    let carried = policy::selected_producer(&DependencyResult::Success, "run", "run", 1, 2, "artifact");
    let same = policy::selected_producer(&DependencyResult::Success, "run", "run", 2, 2, "artifact");
    let large = policy::selected_producer(&DependencyResult::Success, "run", "run", u64::MAX, u64::MAX, "artifact");
    expect_recipe(carried && same && large);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn missing_future_or_foreign_producers_are_rejected() {
    proof {
        reveal_strlit("run"); reveal_strlit("foreign"); reveal_strlit("");
        assert("run"@.len() != "foreign"@.len());
    }
    let zero = policy::selected_producer(&DependencyResult::Success, "run", "run", 0, 2, "artifact");
    let future = policy::selected_producer(&DependencyResult::Success, "run", "run", 3, 2, "artifact");
    let foreign = policy::selected_producer(&DependencyResult::Success, "foreign", "run", 1, 2, "artifact");
    let absent_run = policy::selected_producer(&DependencyResult::Success, "", "", 1, 2, "artifact");
    let absent_artifact = policy::selected_producer(&DependencyResult::Success, "run", "run", 1, 2, "");
    expect_recipe(!zero && !future && !foreign && !absent_run && !absent_artifact);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn installation_asset_identity_and_uploaded_state() {
    use delivery::{installation_asset, uploaded_download, NamedAsset};
    proof {
        reveal_strlit("linux"); reveal_strlit("mac"); reveal_strlit("uploaded"); reveal_strlit("new");
        assert("mac"@.len() != "linux"@.len()); assert("new"@.len() != "uploaded"@.len());
    }
    let names = [None, Some("mac"), Some("linux"), Some("mac")];
    expect_recipe(matches!(installation_asset(&names, "linux"), NamedAsset::Found(2)));
    expect_recipe(matches!(installation_asset(&names, "mac"), NamedAsset::Duplicate));
    expect_recipe(matches!(installation_asset(&[], "mac"), NamedAsset::Missing));
    expect_recipe(!uploaded_download(Some("new"), Some("URL"), "URL", Some("hash")));
    expect_recipe(!uploaded_download(None, Some("URL"), "URL", Some("hash")));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_a_copier_product_can_request_the_next_patch() {
    use delivery::{version_policy, VersionPolicy};
    proof {
        reveal_strlit("explicit"); reveal_strlit("next_patch"); reveal_strlit("copier"); reveal_strlit("binary");
        assert("explicit"@.len() != "next_patch"@.len());
        assert("copier"@[0] != "binary"@[0]);
    }
    expect_recipe(matches!(version_policy(Some("binary"), false, None), VersionPolicy::Explicit));
    expect_recipe(matches!(version_policy(Some("binary"), true, Some("explicit")), VersionPolicy::Explicit));
    expect_recipe(matches!(version_policy(Some("copier"), true, Some("next_patch")), VersionPolicy::NextPatch));
    expect_recipe(matches!(version_policy(Some("binary"), true, Some("next_patch")), VersionPolicy::WrongProduct));
    expect_recipe(matches!(version_policy(None, true, Some("next_patch")), VersionPolicy::WrongProduct));
    expect_recipe(matches!(version_policy(Some("copier"), true, None), VersionPolicy::Unknown));
}

fn unknown_version_policies_stop_before_release_lookup(name: &str, product: &str)
    requires name@ != "explicit"@, name@ != "next_patch"@,
{
    let result = delivery::version_policy(Some(product), true, Some(name));
    expect_recipe(matches!(result, delivery::VersionPolicy::Unknown));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_events_stop_before_unknown_sources_and_writes() {
    use delivery::{release_event, ReleaseEvent, draft_notes, DraftNotes};
    proof {
        reveal_strlit("r"); reveal_strlit("s"); reveal_strlit("main"); reveal_strlit("dev");
        reveal_strlit("topic"); reveal_strlit("workflow_run"); reveal_strlit("workflow_dispatch");
        reveal_strlit("refs/heads/main"); reveal_strlit("refs/heads/dev"); reveal_strlit("commit");
        reveal_strlit("refs/heads/topic"); reveal_strlit("notes"); reveal_strlit("other");
        assert("workflow_run"@.len() != "workflow_dispatch"@.len());
        assert("refs/heads/main"@.len() != "refs/heads/dev"@.len());
        assert("topic"@.len() != "dev"@.len() && "topic"@.len() != "main"@.len());
        assert("r"@[0] != "s"@[0] && "notes"@[0] != "other"@[0]);
    }
    expect_recipe(matches!(release_event("r",Some("r"),"workflow_run",Some("dev"),None), ReleaseEvent::Dev));
    expect_recipe(matches!(release_event("r",Some("r"),"workflow_run",Some("main"),None), ReleaseEvent::Main));
    expect_recipe(matches!(release_event("r",Some("r"),"workflow_dispatch",None,Some("refs/heads/dev")), ReleaseEvent::Dispatch));
    expect_recipe(matches!(release_event("r",Some("r"),"workflow_dispatch",None,Some("refs/heads/main")), ReleaseEvent::WrongEvent));
    expect_recipe(matches!(release_event("r",Some("r"),"workflow_run",Some("topic"),None), ReleaseEvent::WrongBranch));
    expect_recipe(matches!(release_event("r",Some("s"),"workflow_run",Some("dev"),None), ReleaseEvent::WrongRepository));
    expect_recipe(matches!(draft_notes(false,true,Some("other"),"notes"),DraftNotes::Replace));
    expect_recipe(matches!(draft_notes(true,true,Some("other"),"notes"),DraftNotes::Refuse));
    expect_recipe(matches!(draft_notes(true,true,Some("notes"),"notes"),DraftNotes::Keep));
    expect_recipe(matches!(draft_notes(true,false,None,"notes"),DraftNotes::Keep));
}

fn direct_main_precondition(head: &str, older: &str)
    requires delivery::release_oid(head.spec_bytes()), delivery::release_oid(older.spec_bytes()), head@ != older@,
{
    use delivery::{main_ref,MainRef};
    proof { reveal_strlit("refs/heads/main"); reveal_strlit("refs/heads/topic");
        assert("refs/heads/main"@.len() != "refs/heads/topic"@.len()); }
    expect_recipe(matches!(main_ref(Some("refs/heads/main"),Some("commit"),Some(head),head),MainRef::Current));
    expect_recipe(matches!(main_ref(Some("refs/heads/main"),Some("commit"),Some(older),head),MainRef::FastForward));
    expect_recipe(matches!(main_ref(Some("refs/heads/topic"),Some("commit"),Some(older),head),MainRef::Invalid));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn receipt_job_run_and_attempt_must_match_the_selected_producer() {
    proof {
        reveal_strlit("job"); reveal_strlit("other"); reveal_strlit("run"); reveal_strlit("changed");
        reveal_strlit("");
        assert("job"@.len() != "other"@.len());
        assert("run"@.len() != "changed"@.len());
    }
    let valid = policy::producer_lineage("job", "job", "run", "run", 1, 1);
    let job = policy::producer_lineage("other", "job", "run", "run", 1, 1);
    let run = policy::producer_lineage("job", "job", "changed", "run", 1, 1);
    let attempt = policy::producer_lineage("job", "job", "run", "run", 1, 2);
    let zero = policy::producer_lineage("job", "job", "run", "run", 0, 0);
    let empty_job = policy::producer_lineage("", "", "run", "run", 1, 1);
    let empty_run = policy::producer_lineage("job", "job", "", "", 1, 1);
    expect_recipe(valid && !job && !run && !attempt && !zero && !empty_job && !empty_run);
}

}

#[cfg(verus_keep_ghost)]
verus! {
fn workflow_reference_boundaries(repo: &[u8], path: &[u8], reference: &[u8], commit: &[u8])
    requires repo.len() > 0, policy::delivery::release_oid(commit@),
        policy::workflow_identity::segment(reference@, 0, repo@),
        reference.len() > repo.len(), reference@[repo.len() as int] == 47,
        policy::workflow_identity::segment(reference@, repo.len()+1, path@),
        reference.len() >= repo.len()+path.len()+2, reference@[repo.len()+path.len()+1] == 64,
{
    let accepted = policy::workflow_identity::workflow_environment(repo, path, reference, commit, commit);
    assert(accepted == (reference.len() > repo.len()+path.len()+2));
    let empty: [u8; 0] = [];
    let wrong_repository = policy::workflow_identity::workflow_environment(&empty, path, reference, commit, commit);
    assert(!wrong_repository);
    let bad_commit = policy::workflow_identity::workflow_environment(repo, path, reference, &empty, commit);
    assert(!bad_commit);
}
}

#[cfg(verus_keep_ghost)]
verus! {
fn preview_original_stops_before_read_hash_or_decode() {
    use policy::recipe::preview::landing_original;
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof {
        reveal_strlit("x");
        reveal_strlit(".chrono-harness/state/");
        reveal_strlit(".chrono-harness/state/x");
        assert(vstd::string::is_ascii("x"));
        assert(vstd::string::is_ascii(".chrono-harness/state/"));
        assert(vstd::string::is_ascii(".chrono-harness/state/x"));
        assert(".chrono-harness/state/".spec_bytes().len() == 22);
        assert(".chrono-harness/state/x".spec_bytes() =~=
            ".chrono-harness/state/".spec_bytes() + seq![120u8]);
        reveal_strlit("wrong");
        reveal_strlit("actual");
        reveal_strlit("landing original digest differs: ");
        reveal_strlit("landing original digest differs: .chrono-harness/state/x");
        assert("landing original digest differs: .chrono-harness/state/x"@ =~=
            "landing original digest differs: "@ + ".chrono-harness/state/x"@);
    }
    let path = ".chrono-harness/state/x";
    let no_hash = |_:&Vec<u8>| -> (s:String) requires false { String::new() };
    let no_decode = |_:&Vec<u8>| -> (r:Result<u8,String>) requires false { Ok(0) };
    let outside = landing_original("x","wrong",
        |_:&str,_:usize| -> (r:Result<Vec<u8>,String>) requires false { Err(String::new()) },
        no_hash,no_decode);
    assert(outside matches Err(e) && e@ == "landing original outside collection state"@);
    let missing = landing_original(path,"wrong",
        |p:&str,n:usize| -> (r:Result<Vec<u8>,String>) requires p == path, n == 22,
            ensures r matches Err(e) && e@ == "read failed"@ { Err("read failed".to_string()) },
        no_hash,no_decode);
    assert(missing matches Err(e) && e@ == "read failed"@);
    let read = |p:&str,n:usize| -> (r:Result<Vec<u8>,String>) requires p == path, n == 22,
        ensures r matches Ok(bytes) && bytes@ == seq![33u8] {
            let bytes = vec![33u8];
            assert(bytes@ =~= seq![33u8]);
            Ok(bytes)
        };
    let hash = |bytes:&Vec<u8>| -> (s:String) requires bytes@ == seq![33u8],
        ensures s@ == "actual"@ { "actual".to_string() };
    let changed = landing_original(path,"wrong",read,hash,no_decode);
    assert(changed matches Err(e) && e@ == "landing original digest differs: .chrono-harness/state/x"@);
    let invalid = landing_original(path,"actual",read,hash,
        |bytes:&Vec<u8>| -> (r:Result<u8,String>) requires bytes@ == seq![33u8],
            ensures r matches Err(e) && e@ == "decode failed"@ { Err("decode failed".to_string()) });
    assert(invalid matches Err(e) && e@ == "decode failed"@);
    let valid = landing_original(path,"actual",read,hash,
        |bytes:&Vec<u8>| -> (r:Result<u8,String>) requires bytes@ == seq![33u8],
            ensures r == Ok(7u8) { Ok(7) });
    assert(valid == Ok(7u8));
}

type SnapshotFields<'a> = (Option<&'a str>,Option<&'a str>,Option<&'a str>);

impl<'a> policy::recipe::preview::SnapshotText for SnapshotFields<'a> {
    closed spec fn text_at(&self, key: Seq<char>) -> Option<&str> {
        if key == "manifest"@ { self.0 }
        else if key == "id"@ { self.1 }
        else if key == "workflow_path"@ { self.2 }
        else { None }
    }

    fn text(&self, key:&str) -> (out:Option<&str>) {
        if policy::same_text(key,"manifest") { self.0 }
        else if policy::same_text(key,"id") { self.1 }
        else if policy::same_text(key,"workflow_path") { self.2 }
        else { None }
    }
}

struct SnapshotRegistry<'a> {
    rows: Option<&'a [SnapshotFields<'a>]>,
}

impl<'a> policy::recipe::preview::SnapshotProjects for SnapshotRegistry<'a> {
    type Row = SnapshotFields<'a>;

    closed spec fn project_rows(&self) -> Option<&[Self::Row]> { self.rows }

    fn projects(&self) -> (out:Option<&[Self::Row]>) { self.rows }
}

fn preview_snapshot_validates_the_original_rows_before_querying() {
    use policy::recipe::preview::{manifest_prefix,snapshot_inputs};
    proof {
        reveal_strlit("manifest");
        reveal_strlit("id");
        reveal_strlit("workflow_path");
    }
    let unavailable = |_:&SnapshotRegistry,_:u64| -> (out:Result<u8,String>)
        requires false { Ok(0) };
    let no_config = |_:&str| -> (out:Result<SnapshotFields<'static>,String>)
        requires false { Ok((None,None,None)) };
    let no_workflow = |_:&str| -> (out:Result<u8,String>) requires false { Ok(0) };
    let missing = SnapshotRegistry { rows:None };
    let out = snapshot_inputs(&missing,37,"workflow.json",unavailable,no_config,no_workflow);
    assert(out matches Err(e) && e@ == "missing release projects"@);

    let skipped = (None,None,None);
    let first = (Some("Cargo.toml"),Some("build"),None);
    let ghost empty = Map::<Seq<char>,Seq<char>>::empty();
    let ghost base = empty.insert("Cargo.toml"@,"project:"@ + "build"@);
    let missing_id = vec![skipped,first,(Some("Cargo.toml"),None,None)];
    let rows = missing_id.as_slice();
    assert(rows@ =~= seq![skipped,first,(Some("Cargo.toml"),None,None)]);
    assert(manifest_prefix(rows@,0) == Ok(empty));
    assert(manifest_prefix(rows@,1) == Ok(empty));
    assert(manifest_prefix(rows@,2) == Ok(base));
    assert(manifest_prefix(rows@,3) == Err("missing release project id"@));
    let registry = SnapshotRegistry { rows:Some(rows) };
    let out = snapshot_inputs(&registry,37,"workflow.json",unavailable,no_config,no_workflow);
    assert(out matches Err(e) && e@ == "missing release project id"@);

    let duplicate = vec![skipped,first,(Some("Cargo.toml"),Some("rival"),None)];
    let rows = duplicate.as_slice();
    proof {
        reveal_strlit("Cargo.toml");
        reveal_strlit("ambiguous manifest owner: ");
        reveal_strlit("ambiguous manifest owner: Cargo.toml");
        assert("ambiguous manifest owner: Cargo.toml"@ =~=
            "ambiguous manifest owner: "@ + "Cargo.toml"@);
    }
    assert(rows@ =~= seq![skipped,first,(Some("Cargo.toml"),Some("rival"),None)]);
    assert(manifest_prefix(rows@,0) == Ok(empty));
    assert(manifest_prefix(rows@,1) == Ok(empty));
    assert(manifest_prefix(rows@,2) == Ok(base));
    assert(manifest_prefix(rows@,3) == Err("ambiguous manifest owner: Cargo.toml"@));
    let registry = SnapshotRegistry { rows:Some(rows) };
    let out = snapshot_inputs(&registry,37,"workflow.json",unavailable,no_config,no_workflow);
    assert(out matches Err(e) && e@ == "ambiguous manifest owner: Cargo.toml"@);
}

fn preview_snapshot_reads_only_the_configured_workflow_after_the_bound_query() {
    use policy::recipe::preview::{manifest_prefix,snapshot_inputs};
    proof {
        reveal_strlit("manifest");
        reveal_strlit("id");
        reveal_strlit("workflow_path");
    }
    let entries = vec![(None,None,None),(Some("Cargo.toml"),Some("build"),None)];
    let rows = entries.as_slice();
    let registry = SnapshotRegistry { rows:Some(rows) };
    let config = "workflow.json";
    let file = ".github/workflows/check.yml";
    let ghost empty = Map::<Seq<char>,Seq<char>>::empty();
    let ghost model = empty.insert("Cargo.toml"@,"project:"@ + "build"@);
    assert(rows@ =~= seq![(None,None,None),(Some("Cargo.toml"),Some("build"),None)]);
    assert(manifest_prefix(rows@,0) == Ok(empty));
    assert(manifest_prefix(rows@,1) == Ok(empty));
    assert(manifest_prefix(rows@,2) == Ok(model));
    let no_config = |_:&str| -> (out:Result<SnapshotFields<'static>,String>)
        requires false { Ok((None,None,None)) };
    let no_workflow = |_:&str| -> (out:Result<u8,String>) requires false { Ok(0) };
    let failed = snapshot_inputs(&registry,37,config,
        |p:&SnapshotRegistry, seconds:u64| -> (out:Result<u8,String>)
            requires p.rows == Some(rows), seconds == 37,
            ensures out matches Err(e) && e@ == "test owners rejected"@ {
                Err("test owners rejected".to_string())
            },
        no_config,no_workflow);
    assert(failed matches Err(e) && e@ == "test owners rejected"@);

    let test_owners = |p:&SnapshotRegistry, seconds:u64| -> (out:Result<u8,String>)
        requires p.rows == Some(rows), seconds == 37,
        ensures out == Ok(17) { Ok(17) };
    let missing = snapshot_inputs(&registry,37,config,test_owners,
        |p:&str| -> (out:Result<SnapshotFields<'static>,String>) requires p == config,
            ensures out == Ok((None,None,None)) { Ok((None,None,None)) },
        no_workflow);
    assert(missing matches Err(e) && e@ == "missing registered workflow path"@);

    let read_config = |p:&str| -> (out:Result<SnapshotFields<'static>,String>)
        requires p == config,
        ensures out == Ok((None,None,Some(file))) { Ok((None,None,Some(file))) };
    let read_error = snapshot_inputs(&registry,37,config,test_owners,read_config,
        |p:&str| -> (out:Result<u8,String>) requires p == file,
            ensures out matches Err(e) && e@ == "workflow read rejected"@ {
                Err("workflow read rejected".to_string())
            });
    assert(read_error matches Err(e) && e@ == "workflow read rejected"@);
    let valid = snapshot_inputs(&registry,37,config,test_owners,read_config,
        |p:&str| -> (out:Result<u8,String>) requires p == file,
            ensures out == Ok(41) { Ok(41) });
    proof {
        reveal_strlit("project:");
        reveal_strlit("build");
        reveal_strlit("project:build");
        assert("project:build"@ =~= "project:"@ + "build"@);
    }
    assert(valid matches Ok((owners,17,41)) && owners@.contains_key("Cargo.toml"@)
        && owners@["Cargo.toml"@]@ == "project:build"@);
}

struct FrontendTestProfile<'a> {
    names: Option<&'a [Option<&'a str>]>,
    projects: Option<&'a str>,
    bindings: Option<&'a str>,
}

impl<'a> policy::recipe::preview::SnapshotText for FrontendTestProfile<'a> {
    closed spec fn text_at(&self, key:Seq<char>) -> Option<&str> {
        if key == "projects"@ { self.projects }
        else if key == "tool_bindings_registry"@ { self.bindings }
        else { None }
    }

    fn text(&self, key:&str) -> (out:Option<&str>) {
        if policy::same_text(key,"projects") { self.projects }
        else if policy::same_text(key,"tool_bindings_registry") { self.bindings }
        else { None }
    }
}

impl<'a> policy::recipe::preview::FrontendProfile for FrontendTestProfile<'a> {
    type Row = Option<&'a str>;

    closed spec fn operation_rows(&self) -> Option<&[Self::Row]> { self.names }
    closed spec fn operation_name<'b>(&self, row:&'b Self::Row) -> Option<&'b str> { *row }
    fn operations(&self) -> (out:Option<&[Self::Row]>) { self.names }
    fn operation<'b>(&self, row:&'b Self::Row) -> (out:Option<&'b str>) { *row }
}

type FrontendTestMethod = (&'static str,u8);

struct FrontendTestRegistry<'a> {
    bootstrap: &'a [FrontendTestMethod],
    sign: &'a [FrontendTestMethod],
    duplicate: &'a [FrontendTestMethod],
}

impl<'a> policy::recipe::preview::FrontendRegistry for FrontendTestRegistry<'a> {
    type Method = FrontendTestMethod;

    closed spec fn group_at(&self, name:Seq<char>) -> Option<&[Self::Method]> {
        if name == "bootstrap"@ { Some(self.bootstrap) }
        else if name == "sign"@ { Some(self.sign) }
        else if name == "duplicate"@ { Some(self.duplicate) }
        else { None }
    }

    closed spec fn owner_at<'b>(&self, method:&'b Self::Method) -> &'b str { method.0 }

    fn group(&self, name:&str) -> (out:Option<&[Self::Method]>) {
        if policy::same_text(name,"bootstrap") { Some(self.bootstrap) }
        else if policy::same_text(name,"sign") { Some(self.sign) }
        else if policy::same_text(name,"duplicate") { Some(self.duplicate) }
        else { None }
    }

    fn owner<'b>(&self, method:&'b Self::Method) -> (out:&'b str) { method.0 }
}

struct FrontendTestOwners(Vec<String>);

spec fn frontend_test_keys(rows:Seq<String>) -> Set<Seq<char>>
    decreases rows.len(),
{
    if rows.len() == 0 { Set::empty() }
    else { frontend_test_keys(rows.drop_last()).insert(rows.last()@) }
}

proof fn frontend_test_key_membership(rows:Seq<String>,key:Seq<char>)
    ensures frontend_test_keys(rows).contains(key)
        <==> exists|i:int| 0 <= i < rows.len() && (#[trigger] rows[i])@ == key,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let before = rows.drop_last();
        frontend_test_key_membership(before,key);
        if frontend_test_keys(before).contains(key) {
            let i = choose|i:int| 0 <= i < before.len() && (#[trigger] before[i])@ == key;
            assert(rows[i]@ == key);
        }
        if rows.last()@ == key {
            assert(rows[rows.len()-1]@ == key);
        }
        if exists|i:int| 0 <= i < rows.len() && (#[trigger] rows[i])@ == key {
            let i = choose|i:int| 0 <= i < rows.len() && (#[trigger] rows[i])@ == key;
            if i < before.len() {
                assert(before[i]@ == key);
            } else {
                assert(rows.last()@ == key);
            }
        }
    }
}

impl policy::recipe::preview::Names for FrontendTestOwners {
    closed spec fn keys(&self) -> Set<Seq<char>> { frontend_test_keys(self.0@) }

    fn include(&mut self, key:&str) -> (fresh:bool) {
        if self.has(key) { return false; }
        let ghost before = self.0@;
        self.0.push(key.to_string());
        assert(self.0@.drop_last() =~= before);
        assert(frontend_test_keys(self.0@) == frontend_test_keys(before).insert(key@));
        true
    }

    fn has(&self, key:&str) -> (found:bool) {
        let mut i = 0usize;
        while i < self.0.len()
            invariant i <= self.0.len(),
                forall|j:int| 0 <= j < i ==> (#[trigger] self.0@[j])@ != key@,
            decreases self.0.len()-i,
        {
            if policy::same_text(self.0[i].as_str(),key) {
                assert(self.0@[i as int]@ == key@);
                proof { frontend_test_key_membership(self.0@,key@); }
                return true;
            }
            i += 1;
        }
        proof { frontend_test_key_membership(self.0@,key@); }
        false
    }

    fn is_empty(&self) -> (empty:bool) {
        let empty = self.0.len() == 0;
        if empty {
            assert(self.keys() =~= Set::empty());
        } else {
            proof { frontend_test_key_membership(self.0@,self.0@[0]@); }
            assert(self.keys().contains(self.0@[0]@));
        }
        empty
    }
}

fn preview_frontend_selects_only_named_methods_in_the_declared_order() {
    use policy::recipe::preview::{frontend_owner_keys,frontend_prefix,select_frontend,FrontendRegistry,Names};
    proof {
        reveal_strlit("bootstrap"); reveal_strlit("sign"); reveal_strlit("duplicate");
        reveal_strlit("missing"); reveal_strlit("shared");
    }
    let bootstrap: &[FrontendTestMethod] = &[("shared",17)];
    let sign: &[FrontendTestMethod] = &[("shared",41)];
    let duplicate: &[FrontendTestMethod] = &[("other",53),("other",57)];
    let registry = FrontendTestRegistry { bootstrap,sign,duplicate };

    let rows: &[Option<&str>] = &[Some("sign"),Some("bootstrap"),Some("sign")];
    let profile = FrontendTestProfile { names:Some(rows), projects:None, bindings:None };
    assert(rows@ =~= seq![Some("sign"),Some("bootstrap"),Some("sign")]);
    let ghost one = Seq::empty().push(&sign[0]);
    let ghost two = one.push(&bootstrap[0]);
    let ghost three = two.push(&sign[0]);
    assert(frontend_prefix(&profile,&registry,rows@,0) == Ok(Seq::empty()));
    assert(frontend_prefix(&profile,&registry,rows@,1) == Ok(one));
    assert(frontend_prefix(&profile,&registry,rows@,2) == Ok(two));
    assert(frontend_prefix(&profile,&registry,rows@,3) == Ok(three));
    assert(three =~= seq![&sign[0],&bootstrap[0],&sign[0]]);
    assert(one.drop_last() =~= Seq::empty());
    assert(two.drop_last() =~= one);
    assert(registry.owner_at(&sign[0])@ == "shared"@);
    assert(registry.owner_at(&bootstrap[0])@ == "shared"@);
    assert(frontend_owner_keys(&registry,Seq::empty()) == Set::<Seq<char>>::empty());
    assert(three.drop_last() =~= two);
    assert(frontend_owner_keys(&registry,one) =~= set!["shared"@]);
    assert(frontend_owner_keys(&registry,two) =~= set!["shared"@]);
    assert(frontend_owner_keys(&registry,three) =~= set!["shared"@]);
    let out = select_frontend(&profile,&registry,FrontendTestOwners(Vec::new()));
    assert(out matches Ok((selected,owners)) && selected@ == three
        && owners.keys() =~= set!["shared"@]);

    let rows: &[Option<&str>] = &[None,Some("duplicate")];
    let profile = FrontendTestProfile { names:Some(rows), projects:None, bindings:None };
    assert(frontend_prefix(&profile,&registry,rows@,0) == Ok(Seq::empty()));
    assert(frontend_prefix(&profile,&registry,rows@,1) == Err("invalid frontend operation"@));
    assert(frontend_prefix(&profile,&registry,rows@,2) == Err("invalid frontend operation"@));
    let out = select_frontend(&profile,&registry,FrontendTestOwners(Vec::new()));
    assert(out matches Err(e) && e@ == "invalid frontend operation"@);

    let rows: &[Option<&str>] = &[Some("duplicate"),None];
    let profile = FrontendTestProfile { names:Some(rows), projects:None, bindings:None };
    assert(frontend_prefix(&profile,&registry,rows@,0) == Ok(Seq::empty()));
    assert(frontend_prefix(&profile,&registry,rows@,1) == Err("missing or ambiguous frontend operation"@));
    assert(frontend_prefix(&profile,&registry,rows@,2) == Err("missing or ambiguous frontend operation"@));
    let out = select_frontend(&profile,&registry,FrontendTestOwners(Vec::new()));
    assert(out matches Err(e) && e@ == "missing or ambiguous frontend operation"@);
}

fn preview_frontend_stops_before_bindings_when_registration_fails() {
    use policy::recipe::preview::snapshot_frontend;
    let profile_path = "profile";
    let registry_path = "registry";
    let binding_path = "bindings";
    proof { reveal_strlit("projects"); reveal_strlit("tool_bindings_registry"); }
    let failed = snapshot_frontend(profile_path,37,
        FrontendTestOwners(Vec::new()),
        |path:&str| -> (out:Result<FrontendTestProfile<'static>,String>)
            requires path == profile_path || path == registry_path,
            ensures out matches Ok(doc) && doc.names.is_none()
                && doc.projects == (if path == profile_path { Some(registry_path) } else { None })
                && doc.bindings == (if path == profile_path { Some(binding_path) } else { None }) {
            Ok(if policy::same_text(path,profile_path) {
                FrontendTestProfile { names:None, projects:Some(registry_path), bindings:Some(binding_path) }
            } else { FrontendTestProfile { names:None, projects:None, bindings:None } })
        },
        |registry:&FrontendTestProfile, seconds:u64| -> (out:Result<FrontendTestRegistry<'static>,String>)
            requires registry.projects.is_none(), seconds==37,
            ensures out matches Err(e) && e@ == "frontend registration failed"@ {
            Err("frontend registration failed".to_string())
        },
        |_:&FrontendTestProfile,_:&FrontendTestProfile,_:&[&FrontendTestMethod]|
            -> (out:u8) requires false { 0 });
    assert(failed matches Err(e) && e@ == "frontend registration failed"@);
}

fn preview_frontend_platforms_stop_at_the_first_reported_failure() {
    use policy::recipe::preview::{frontend_platform_prefix,snapshot_frontends};
    let rows: &[(&str,&str)] = &[("alpha","first"),("omega","later")];
    let read = |path:&str| -> (out:Result<u8,String>)
        requires path == "first",
        ensures out matches Err(e) && e@ == "first frontend failure"@ {
        Err("first frontend failure".to_string())
    };
    assert forall|prefix:Seq<(&str,u8)>| prefix.len() < rows.len()
        && #[trigger] frontend_platform_prefix(rows,read,prefix)
        implies read.requires((rows[prefix.len() as int].1,)) by {
        if prefix.len() > 0 {
            assert(read.ensures((rows[0].1,),Ok(prefix[0].1)));
            assert(false);
        }
    }
    let result = snapshot_frontends(rows,read);
    if let Ok(results) = &result {
        assert(read.ensures((rows[0].1,),Ok(results@[0].1)));
        assert(false);
    }
    assert(result matches Err(e) && e@ == "first frontend failure"@);
}

fn preview_binds_only_the_unit_key_after_the_frontend_misses() {
    use policy::recipe::{Unit,preview::source_affected};
    let build = Unit::Build { id:"compile".to_string(), manifest:"Cargo.toml".to_string(),
        asset:"binary".to_string(), needs:Vec::new(), handoff:String::new() };
    let verify = Unit::Verify { id:"smoke".to_string(), operation:"check".to_string(),
        rust_toolchain:false, needs:Vec::new(), handoff:String::new() };
    let skip_build = |_:&String| -> (v:Option<bool>) requires false { None };
    let skip_verify = |_:&String| -> (v:Option<(bool,Option<bool>)>) requires false { None };
    let skip_targets = |_:bool| -> (v:bool) requires false { false };
    let absent = source_affected(None,&build,skip_build,skip_verify,skip_targets);
    assert(absent matches Err(e) && e@ == "missing frontend owners"@);
    let all = source_affected(Some(true),&verify,skip_build,skip_verify,skip_targets);
    assert(all == Ok(true));
    let unknown = source_affected(Some(false),&build,
        |key:&String| -> (v:Option<bool>) requires key@ == "Cargo.toml"@ ensures v == None { None },
        skip_verify,skip_targets);
    proof {
        reveal_strlit("unregistered release manifest: ");
        reveal_strlit("Cargo.toml");
        reveal_strlit("unregistered release manifest: Cargo.toml");
        assert("unregistered release manifest: Cargo.toml"@ =~= "unregistered release manifest: "@ + "Cargo.toml"@);
    }
    assert(unknown matches Err(e) && e@ == "unregistered release manifest: Cargo.toml"@);
    let missing = source_affected(Some(false),&verify,skip_build,
        |key:&String| -> (v:Option<(bool,Option<bool>)>)
            requires key@ == "check"@ ensures v == None { None },skip_targets);
    assert(missing matches Err(e) && e@ == "missing verification action"@);
    let unbound = source_affected(Some(false),&verify,skip_build,
        |_:&String| -> (v:Option<(bool,Option<bool>)>)
            ensures v == Some((true,None)) { Some((true,None)) },skip_targets);
    assert(unbound matches Err(e) && e@ == "missing verification test binding"@);
    let reached = source_affected(Some(false),&verify,skip_build,
        |_:&String| -> (v:Option<(bool,Option<bool>)>)
            ensures v == Some((true,Some(false))) { Some((true,Some(false))) },skip_targets);
    assert(reached == Ok(true));
}

fn preview_accepts_either_bound_verification_hit(owner:bool, selected:bool) {
    use policy::recipe::{Unit,preview::source_affected};
    let build = Unit::Build { id:"compile".to_string(), manifest:"Cargo.toml".to_string(),
        asset:"binary".to_string(), needs:Vec::new(), handoff:String::new() };
    let built = source_affected(Some(false),&build,
        |_:&String| -> (v:Option<bool>) ensures v == Some(owner) { Some(owner) },
        |_:&String| -> (v:Option<(bool,Option<bool>)>) requires false { None },
        |_:bool| -> (v:bool) requires false { false });
    assert(built == Ok(owner));
    let unit = Unit::Verify { id:"smoke".to_string(), operation:"check".to_string(),
        rust_toolchain:false, needs:Vec::new(), handoff:String::new() };
    let result = source_affected(Some(false),&unit,
        |_:&String| -> (v:Option<bool>) requires false { None },
        |_:&String| -> (v:Option<(bool,Option<bool>)>)
            ensures v == Some((owner,Some(selected))) { Some((owner,Some(selected))) },
        |value:bool| -> (v:bool) ensures v == value { value });
    assert(result == Ok(owner || selected));
}

fn preview_unbound_or_changed_inputs_skip_later_reads() {
    use policy::recipe::preview::compare;
    let missing = compare(false,
        || -> (v:Result<bool,String>) requires false { Ok(false) },
        || -> (v:Result<bool,String>) requires false { Ok(false) },
        || -> (v:Result<bool,String>) requires false { Ok(true) });
    assert(missing == Ok(true));
    let changed = compare(true,
        || -> (v:Result<bool,String>) ensures v == Ok(true) { Ok(true) },
        || -> (v:Result<bool,String>) requires false { Ok(false) },
        || -> (v:Result<bool,String>) requires false { Ok(true) });
    assert(changed == Ok(true));
    let before = compare(true,
        || -> (v:Result<bool,String>) ensures v == Ok(false) { Ok(false) },
        || -> (v:Result<bool,String>) ensures v == Ok(true) { Ok(true) },
        || -> (v:Result<bool,String>) requires false { Ok(true) });
    assert(before == Ok(true));
    let failure = compare(true,
        || -> (v:Result<bool,String>) ensures v == Ok(false) { Ok(false) },
        || -> (v:Result<bool,String>) ensures v matches Err(e) && e@ == "old"@ { Err("old".to_string()) },
        || -> (v:Result<bool,String>) requires false { Ok(false) });
    assert(failure matches Err(e) && e@ == "old"@);
    let different = compare(true,
        || -> (v:Result<bool,String>) ensures v == Ok(false) { Ok(false) },
        || -> (v:Result<bool,String>) ensures v == Ok(false) { Ok(false) },
        || -> (v:Result<bool,String>) ensures v == Ok(false) { Ok(false) });
    assert(different == Ok(true));
    let unchanged = compare(true,
        || -> (v:Result<bool,String>) ensures v == Ok(false) { Ok(false) },
        || -> (v:Result<bool,String>) ensures v == Ok(false) { Ok(false) },
        || -> (v:Result<bool,String>) ensures v == Ok(true) { Ok(true) });
    assert(unchanged == Ok(false));
}

proof fn preview_reverse_order_keeps_the_unrelated_job(
    verify: policy::recipe::Unit, build: policy::recipe::Unit, other: policy::recipe::Unit,
    name:String, v:&str, b:&str, o:&str)
    requires
        policy::recipe::preview::key(&build) == name@,
        policy::recipe::preview::dependencies(&verify) == seq![name],
        policy::recipe::preview::key(&other) != name@,
        policy::recipe::preview::dependencies(&other).len() == 0,
{
    use policy::recipe::preview::{routed,affected,marked};
    let units = seq![verify,build,other];
    let jobs = seq![v,b,o];
    let empty = Set::<Seq<char>>::empty();
    reveal_with_fuel(marked, 4);
    reveal_with_fuel(routed, 4);
    let direct = marked(units,empty,seq![false,true,false]);
    assert(direct =~= set![name@]);
    assert(direct.contains(seq![name][0]@));
    assert(affected(seq![name],direct));
    assert(routed(units,direct,empty,jobs,true) =~= set![v@,b@]);
    assert(routed(units,direct,empty,jobs,false) =~= set![o@]);
}

proof fn preview_cycle_stops_before_the_next_read(head:String, next:String)
    requires head@ != next@,
{
    use policy::recipe::preview::{walked,stopped,Reads};
    let log: Reads<u8> = Seq::empty();
    let seen = set![head@];
    let links = seq![22u8,99u8];
    let first = log.push((22u8,next@,Ok(Some((head,true)))));
    assert(walked(links,Some(next),seen,log,0,Some(next),seen,log));
    let both = seen.insert(next@);
    assert(walked(links,Some(next),seen,log,1,Some(head),both,first));
    assert forall|e:String| e@ == "repeated intermediate landing"@
        implies #[trigger] stopped(99u8,Some(head),both,first,first,e) by {};
}
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn repeated_preview_head_preserves_the_exact_history(
    link:u8, head:String, visited:Set<Seq<char>>,
    prior:policy::recipe::preview::Reads<u8>, after:policy::recipe::preview::Reads<u8>,
    error:String)
    requires visited.contains(head@),
        policy::recipe::preview::stopped(link,Some(head),visited,prior,after,error),
    ensures after == prior, error@ == "repeated intermediate landing"@,
{}

fn preview_discovery_keeps_the_head_and_stops_at_the_fixed_tag() {
    use policy::recipe::preview::{discover_prior,PriorStep,Names};
    let mut seen = FrontendTestOwners(Vec::new());
    proof { assert(seen.keys() =~= Set::empty()); }
    let found = discover_prior(&mut seen,"landing",3u8,
        |session:u8,head:&str| -> (out:Result<(u8,Option<u8>),String>)
            requires session == 3, head@ == "landing"@
            ensures out == Ok((5,Some(7)))
        { Ok((5,Some(7))) },
        |_:u8,_:&str| -> (out:Result<(u8,Option<u8>),String>) requires false
        { Ok((0,None)) });
    assert(found matches Ok((5,PriorStep::Found(7))));
    let repeated = discover_prior(&mut seen,"landing",0u8,
        |_:u8,_:&str| -> (out:Result<(u8,Option<u8>),String>) requires false
        { Ok((0,None)) },
        |_:u8,_:&str| -> (out:Result<(u8,Option<u8>),String>) requires false
        { Ok((0,None)) });
    assert(repeated matches Err(e) && e@ == "repeated intermediate landing"@);
}

fn preview_predecessor_keeps_the_first_marker_and_original_attempt() {
    use policy::recipe::preview::{prior_fields,prior_identity};
    use policy::workflow_identity::Channel;
    proof {
        reveal_strlit("v1.2.3-dev.17.3.gsource"); reveal_strlit("-dev.17.3.gsource");
        reveal_strlit(".gsource"); reveal_strlit("-dev."); reveal_strlit(".");
        reveal_strlit("17"); reveal_strlit("3"); reveal_strlit("3.9");
        assert(vstd::string::is_ascii("v1.2.3-dev.17.3.gsource"));
        assert(vstd::string::is_ascii("-dev.17.3.gsource"));
        assert(vstd::string::is_ascii("-dev.") && vstd::string::is_ascii(".gsource"));
        assert(vstd::string::is_ascii("."));
        assert(vstd::string::is_ascii("17") && vstd::string::is_ascii("3"));
        let marker = "-dev.".spec_bytes();
        let dot = ".".spec_bytes();
        let prefix = "v1.2.3-dev.17.3.gsource".spec_bytes().take(15);
        let short = "-dev.17.3.gsource".spec_bytes().take(9);
        assert(prefix.subrange(6,11) =~= marker);
        assert(short.subrange(0,5) =~= marker);
        assert forall|i:int| 0 <= i < 6 implies !policy::roadmap::marker_at(prefix,marker,i) by {
            assert(prefix[i] != marker[0]);
            assert(prefix.subrange(i,i+5)[0] != marker[0]);
        }
        assert(policy::roadmap::first_at(prefix,marker,6));
        assert(policy::roadmap::first_at(short,marker,0));
        assert(prefix.skip(11) =~= short.skip(5));
        let ids = prefix.skip(11);
        assert(ids.subrange(2,3) =~= dot);
        assert(ids.subrange(0,1)[0] != dot[0]);
        assert(ids.subrange(1,2)[0] != dot[0]);
        assert(policy::roadmap::first_at(ids,dot,2));
        assert(prefix.skip(11).take(2) =~= "17".spec_bytes());
        assert(prefix.skip(11).skip(3) =~= "3".spec_bytes());
    }
    let tag = "v1.2.3-dev.17.3.gsource";
    let fields = prior_fields(tag.as_bytes(),".gsource".as_bytes());
    let coreless = prior_fields("-dev.17.3.gsource".as_bytes(),".gsource".as_bytes());
    assert(fields matches Ok((true,run,attempt))
        && run@ == "17".spec_bytes() && attempt@ == "3".spec_bytes());
    assert(coreless matches Ok((false,run,attempt))
        && run@ == "17".spec_bytes() && attempt@ == "3".spec_bytes());
    let matched = prior_identity(&Channel::Preview,tag,tag,true);
    assert(matched == Ok(()));
    let mismatch = prior_identity(&Channel::Preview,"v1.2.3-dev.17.7.gsource",tag,true);
    assert(mismatch == Err("previous tag differs from its original release recipe"));
}

fn preview_predecessor_preserves_the_rest_of_the_attempt() {
    use policy::recipe::preview::prior_fields;
    proof {
        reveal_strlit("v1.2.3-dev.17.3.9.gsource"); reveal_strlit(".gsource");
        reveal_strlit("-dev."); reveal_strlit("."); reveal_strlit("17"); reveal_strlit("3.9");
        assert(vstd::string::is_ascii("v1.2.3-dev.17.3.9.gsource"));
        assert(vstd::string::is_ascii("-dev.") && vstd::string::is_ascii(".gsource"));
        assert(vstd::string::is_ascii(".") && vstd::string::is_ascii("17") && vstd::string::is_ascii("3.9"));
        let prefix = "v1.2.3-dev.17.3.9.gsource".spec_bytes().take(17);
        assert(policy::workflow_identity::segment("v1.2.3-dev.17.3.9.gsource".spec_bytes(),17,".gsource".spec_bytes()));
        let marker = "-dev.".spec_bytes();
        assert(prefix.subrange(6,11) =~= marker);
        assert forall|i:int| 0 <= i < 6 implies !policy::roadmap::marker_at(prefix,marker,i) by {
            assert(prefix[i] != marker[0]);
            assert(prefix.subrange(i,i+5)[0] != marker[0]);
        }
        let ids = prefix.skip(11);
        assert(ids.subrange(2,3) =~= ".".spec_bytes());
        assert(ids.subrange(0,1)[0] != ".".spec_bytes()[0]);
        assert(ids.subrange(1,2)[0] != ".".spec_bytes()[0]);
        assert(ids.take(2) =~= "17".spec_bytes());
        assert(ids.skip(3) =~= "3.9".spec_bytes());
        assert(policy::roadmap::first_at(prefix,marker,6));
        assert(policy::roadmap::first_at(ids,".".spec_bytes(),2));
    }
    let extra = prior_fields("v1.2.3-dev.17.3.9.gsource".as_bytes(),".gsource".as_bytes());
    assert(extra matches Ok((true,run,attempt))
        && run@ == "17".spec_bytes() && attempt@ == "3.9".spec_bytes());
}

fn preview_predecessor_requires_a_separator_before_the_tree_read() {
    use policy::recipe::preview::prior_fields;
    proof {
        reveal_strlit("v1.2.3-dev.17.gsource"); reveal_strlit(".gsource");
        reveal_strlit("-dev."); reveal_strlit(".");
        assert(vstd::string::is_ascii("v1.2.3-dev.17.gsource"));
        assert(vstd::string::is_ascii("-dev.") && vstd::string::is_ascii(".gsource"));
        assert(vstd::string::is_ascii("."));
        let prefix = "v1.2.3-dev.17.gsource".spec_bytes().take(13);
        assert(policy::workflow_identity::segment("v1.2.3-dev.17.gsource".spec_bytes(),13,".gsource".spec_bytes()));
        let marker = "-dev.".spec_bytes();
        assert(prefix.subrange(6,11) =~= marker);
        assert forall|i:int| 0 <= i < 6 implies !policy::roadmap::marker_at(prefix,marker,i) by {
            assert(prefix[i] != marker[0]);
            assert(prefix.subrange(i,i+5)[0] != marker[0]);
        }
        let ids = prefix.skip(11);
        assert(ids.subrange(0,1)[0] != ".".spec_bytes()[0]);
        assert(ids.subrange(1,2)[0] != ".".spec_bytes()[0]);
        assert(policy::roadmap::first_at(prefix,marker,6));
        assert forall|i:int| !policy::roadmap::marker_at(ids,".".spec_bytes(),i) by {
            if 0 <= i < 2 { assert(i == 0 || i == 1); }
        }
        assert(policy::recipe::preview::missing_attempt(prefix,marker,".".spec_bytes()));
    }
    let missing = prior_fields("v1.2.3-dev.17.gsource".as_bytes(),".gsource".as_bytes());
    assert(missing == Err("missing landing identity in preview tag"));
}

fn preview_hands_on_the_bridge_base_and_the_selected_attempt() {
    use policy::recipe::preview::bridge_target;
    let skipped = bridge_target(false,"base".to_string(),22,3,
        || -> (out:Result<String,String>) requires false { Ok("missing".to_string()) });
    assert(skipped == Ok(None));
    let continued = bridge_target(true,"base".to_string(),22,3,
        || -> (out:Result<String,String>)
            ensures out matches Ok(path) && path@ == "landing-22-3"@
        { Ok("landing-22-3".to_string()) });
    assert(continued matches Ok(Some((base,link))) && base@ == "base"@
        && link.run_id == 22 && link.attempt == 3 && link.collection@ == "landing-22-3"@);
}

fn preview_record_first_error_prevents_follow_up_writes() {
    use policy::recipe::preview::{write_platform_selection,write_then_finish,package_for_plan,Names};
    let record = 13u8;
    let occupied = write_platform_selection(&record,&["compile"],
        |record:&u8| -> (out:Result<(),String>)
            requires *record == 13
            ensures out matches Err(e) && e@ == "occupied original"@
        { Err("occupied original".to_string()) },
        |_:&u8| -> (out:Result<(),String>) requires false { Ok(()) });
    assert(occupied matches Err(e) && e@ == "occupied original"@);
    let written = write_then_finish(Ok(23u8),&record,
        |h:u8,value:&u8| -> (out:Result<u8,String>)
            requires h == 23, *value == 13
            ensures out == Ok(h)
        { Ok(h) },
        |h:u8| -> (out:Result<u8,String>) requires h == 23 ensures out == Ok(h) { Ok(h) });
    assert(written == Ok(23));
    let failed = write_then_finish(Ok(23u8),&record,
        |h:u8,value:&u8| -> (out:Result<u8,String>)
            requires h == 23, *value == 13
            ensures out matches Err(e) && e@ == "partial write"@
        { Err("partial write".to_string()) },
        |_:u8| -> (out:Result<u8,String>) requires false { Ok(0) });
    assert(failed matches Err(e) && e@ == "partial write"@);
    let flush_error = policy::recipe::preview::publish_plan(23u8,"plan.json",
        |handle:u8| -> (out:Result<u8,String>)
            requires handle == 23
            ensures out matches Err(e) && e@ == "flush failed"@
        { Err("flush failed".to_string()) },
        |_:u8,_:&str| -> (out:Result<(),String>) requires false { Ok(()) });
    assert(flush_error matches Err(e) && e@ == "flush failed"@);
    let occupied_target = policy::recipe::preview::publish_plan(23u8,"plan.json",
        |handle:u8| -> (out:Result<u8,String>) requires handle == 23 ensures out == Ok(29)
        { Ok(29) },
        |handle:u8,path:&str| -> (out:Result<(),String>)
            requires handle == 29, path@ == "plan.json"@
            ensures out matches Err(e) && e@ == "destination occupied"@
        { Err("destination occupied".to_string()) });
    assert(occupied_target matches Err(e) && e@ == "destination occupied"@);
    let mut originals = FrontendTestOwners(Vec::new());
    assert(originals.keys() =~= Set::empty());
    let missing = package_for_plan(None::<u8>,Some(3u8),&originals);
    assert(missing matches Err(e) && e@ == "previous package requires a previous release"@);
    let rebuild = package_for_plan(Some(2u8),Some(3u8),&originals);
    assert(rebuild == Ok(None));
    originals.include("compile");
    assert(originals.keys().contains("compile"@));
    let reuse = package_for_plan(Some(2u8),Some(3u8),&originals);
    assert(reuse == Ok(Some((2u8,3u8))));
}

fn preview_reuse_uses_later_platforms_actual_jobs_and_requires_a_prior() {
    use policy::recipe::preview::{Names,Plan,prepare_platform_reuse,any_platform_needs_original,platform_needs_original};
    let mut later = FrontendTestOwners(Vec::new());
    later.include("compile");
    let plans = [
        ("first",Plan { required:FrontendTestOwners(Vec::new()), needs_original:FrontendTestOwners(Vec::new()) }),
        ("second",Plan { required:FrontendTestOwners(Vec::new()), needs_original:later }),
    ];
    assert(!platform_needs_original(&plans[0].1));
    assert(platform_needs_original(&plans[1].1));
    assert(any_platform_needs_original(plans@));
    let recovered = prepare_platform_reuse(&plans,Some(29u64),
        |prior:u64| -> (out:Result<Option<u64>,String>)
            requires prior == 29
            ensures out == Ok(Some(prior))
        { Ok(Some(prior)) });
    assert(recovered == Ok(Some(29)));
    let no_prior = prepare_platform_reuse(&plans,None,
        |_:u64| -> (out:Result<Option<u64>,String>) requires false { Ok(None) });
    assert(no_prior == Ok(None));
    let empty = [
        ("first",Plan { required:FrontendTestOwners(Vec::new()), needs_original:FrontendTestOwners(Vec::new()) }),
        ("second",Plan { required:FrontendTestOwners(Vec::new()), needs_original:FrontendTestOwners(Vec::new()) }),
    ];
    assert forall|i:int| 0 <= i < empty.len() implies !platform_needs_original(&(#[trigger] empty@[i]).1) by {
        assert(i == 0 || i == 1);
    }
    let no_jobs = prepare_platform_reuse(&empty,Some(29u64),
        |_:u64| -> (out:Result<Option<u64>,String>) requires false { Ok(None) });
    assert(no_jobs == Ok(None));
}

fn preview_package_records_bind_paths_and_stop_after_the_first_error() {
    use policy::recipe::preview::write_package_records;
    let written = write_package_records(("run",&1u8),("release",&2u8),("artifact",&3u8),
        |name:&str,record:&u8| -> (out:Result<u8,String>)
            requires (*record == 1 && name@ == "run"@)
                || (*record == 2 && name@ == "release"@) || (*record == 3 && name@ == "artifact"@)
            ensures out == Ok(*record)
        { Ok(*record) });
    assert(written == Ok((1,2,3)));
    let failed = write_package_records(("run",&1u8),("release",&2u8),("artifact",&3u8),
        |name:&str,record:&u8| -> (out:Result<u8,String>)
            requires (*record == 1 && name@ == "run"@) || (*record == 2 && name@ == "release"@)
            ensures if *record == 1 { out == Ok(1) }
                else { out matches Err(e) && e@ == "release record occupied"@ }
        {
            if *record == 1 { Ok(1) } else { Err("release record occupied".to_string()) }
        });
    assert(failed matches Err(e) && e@ == "release record occupied"@);
}

fn preview_bridge_binds_the_one_completed_run_and_ignores_unselected_rows() {
    use policy::recipe::preview::{bridge_run,BridgeRun};
    let rows = [7u8,9u8];
    let ambiguous = bridge_run(Some(1),Some(&rows),
        |_:&u8| -> (out:BridgeRun) requires false { (None,None,None,None) });
    assert(ambiguous == Ok(None));
    let one = [7u8];
    let missing = bridge_run(Some(1),Some(&one),
        |row:&u8| -> (out:BridgeRun) requires *row == 7
            ensures out == (Some("completed"),Some("success"),Some(22),None)
        { (Some("completed"),Some("success"),Some(22),None) });
    assert(missing matches Err(e) && e@ == "missing landing attempt"@);
    let running = bridge_run(Some(1),Some(&one),
        |row:&u8| -> (out:BridgeRun) requires *row == 7
            ensures out == (Some("in_progress"),None,None,None)
        { (Some("in_progress"),None,None,None) });
    assert(running == Ok(None));
    let ready = bridge_run(Some(1),Some(&one),
        |row:&u8| -> (out:BridgeRun) requires *row == 7
            ensures out == (Some("completed"),Some("success"),Some(22),Some(3))
        { (Some("completed"),Some("success"),Some(22),Some(3)) });
    assert(ready == Ok(Some((&one[0],22,3))));
}

fn preview_selection_uses_the_observed_checkout_and_requires_all_front_inputs() {
    use policy::native_delivery::{delivery_environment,select_from_source};
    proof {
        reveal_strlit("");
        reveal_strlit("configured");
        reveal_strlit("E_RELEASE_DELIVERY: missing ");
        reveal_strlit("PATH");
        reveal_strlit("E_RELEASE_DELIVERY: missing PATH");
        assert("E_RELEASE_DELIVERY: missing "@ + "PATH"@ =~= "E_RELEASE_DELIVERY: missing PATH"@);
    }
    let empty = delivery_environment(Some(""),"PATH");
    assert(empty matches Err(e) && e@ == "E_RELEASE_DELIVERY: missing PATH"@);
    let path = delivery_environment(Some("configured"),"PATH");
    assert(path == Ok("configured"));
    let bad:Result<Option<()>,String> = select_from_source(11u8,"collection",
        |_:u8| -> (out:Result<(u8,String,String),String>)
            ensures out matches Err(e) && e@ == "dirty"@ { Err("dirty".to_string()) },
        |_:String,_:String| -> (out:Result<u8,String>) requires false { Ok(0) },
        |_:u8,_:&str,_:u8| -> (out:Result<(),String>) requires false { Ok(()) });
    assert(bad matches Err(e) && e@ == "dirty"@);
    let selected:Result<Option<()>,String> = select_from_source(11u8,"collection",
        |session:u8| -> (out:Result<(u8,String,String),String>) requires session == 11
            ensures out matches Ok((13,c,t)) && c@ == "commit"@ && t@ == "tree"@
        { Ok((13,"commit".to_string(),"tree".to_string())) },
        |c:String,t:String| -> (out:Result<u8,String>) requires c@ == "commit"@ && t@ == "tree"@
            ensures out == Ok(17) { Ok(17) },
        |session:u8,collection:&str,identity:u8| -> (out:Result<(),String>)
            requires session == 13 && collection@ == "collection"@ && identity == 17
            ensures out == Ok(()) { Ok(()) });
    assert(selected == Ok(None));
}

#[cfg(verus_keep_ghost)]
fn delivery_body_keeps_the_slot_and_first_failure(fault:u8) {
    use policy::native_delivery::write_request;
    let mut next = 7usize;
    let result = write_request(&mut next,93u8,
        |index:usize| -> (path:u8) requires index == 7 ensures path == 31 { 31 },
        |value:u8| -> (r:Result<u8,String>) requires value == 93
            ensures if fault == 0 { r matches Err(e) && e@ == "encode"@ } else { r == Ok(73u8) }
        { if fault == 0 { Err("encode".to_string()) } else { Ok(73) } },
        |path:&u8,bytes:u8| -> (r:Result<(),String>) requires *path == 31, bytes == 73, fault != 0
            ensures if fault == 1 { r matches Err(e) && e@ == "write"@ } else { r == Ok(()) }
        { if fault == 1 { Err("write".to_string()) } else { Ok(()) } },
        |path:u8| -> (r:Result<String,String>) requires path == 31, fault > 1
            ensures if fault == 2 { r matches Err(e) && e@ == "path text"@ }
                else { r matches Ok(text) && text@ == "request-7.json"@ }
        { if fault == 2 { Err("path text".to_string()) } else { Ok("request-7.json".to_string()) } });
    assert(next == 8);
    if fault == 0 { assert(result matches Err(e) && e@ == "encode"@); }
    else if fault == 1 { assert(result matches Err(e) && e@ == "write"@); }
    else if fault == 2 { assert(result matches Err(e) && e@ == "path text"@); }
    else { assert(result matches Ok(text) && text@ == "request-7.json"@); }
}

#[cfg(verus_keep_ghost)]
fn workflow_receipt_binds_identity_or_failure_and_propagates_write_error(blocked:bool) {
    use policy::native_delivery::record_workflow;
    let accepted = record_workflow(Ok(73u8),
        |status:&'static str,identity:Option<&u8>,error:Option<&String>| -> (r:Result<(),String>)
            requires status@ == "passed"@, identity matches Some(value) && *value == 73, error is None
            ensures r == Ok(()) { Ok(()) });
    assert(accepted == Ok(73u8));
    let failed = record_workflow(Err::<u8,String>("workflow".to_string()),
        |status:&'static str,identity:Option<&u8>,error:Option<&String>| -> (r:Result<(),String>)
            requires status@ == "failed"@, identity is None, error matches Some(e) && e@ == "workflow"@
            ensures if blocked { r matches Err(e) && e@ == "receipt write"@ } else { r == Ok(()) }
        { if blocked { Err("receipt write".to_string()) } else { Ok(()) } });
    if blocked { assert(failed matches Err(e) && e@ == "receipt write"@); }
    else { assert(failed matches Err(e) && e@ == "workflow"@); }
}

#[cfg(verus_keep_ghost)]
fn delivery_reads_one_lineage_before_delivering_and_finishing(fault:u8) {
    use policy::native_delivery::run_delivery;
    let result = run_delivery(
        |key:&'static str| -> (r:Result<&'static str,String>)
            requires key == "CHRONO_RELEASE_RUN" || (fault > 0 && key == "CHRONO_RELEASE_ATTEMPT")
                || (fault > 1 && key == "CHRONO_RELEASE_JOB"),
            ensures if key == "CHRONO_RELEASE_RUN" {
                if fault == 0 { r matches Err(e) && e@ == "run"@ } else { r == Ok("42") }
            } else if key == "CHRONO_RELEASE_ATTEMPT" {
                if fault == 1 { r matches Err(e) && e@ == "attempt"@ } else { r == Ok("3") }
            } else {
                if fault == 2 { r matches Err(e) && e@ == "job"@ } else { r == Ok("deliver") }
            },
        {
            if str::eq(key,"CHRONO_RELEASE_RUN") {
                if fault == 0 { Err("run".to_string()) } else { Ok("42") }
            } else if str::eq(key,"CHRONO_RELEASE_ATTEMPT") {
                if fault == 1 { Err("attempt".to_string()) } else { Ok("3") }
            } else if fault == 2 { Err("job".to_string()) } else { Ok("deliver") }
        },
        |lineage:[&'static str;3]| -> (r:(u8,Result<u8,String>))
            requires fault > 2, lineage[0] == "42", lineage[1] == "3", lineage[2] == "deliver"
            ensures r.0 == 51 && (if fault == 3 { r.1 matches Err(e) && e@ == "deliver"@ } else { r.1 == Ok(62u8) })
        { (51,if fault == 3 { Err("deliver".to_string()) } else { Ok(62) }) },
        |session:u8,receipt:Result<Option<u8>,String>| -> (r:Result<i32,String>)
            requires session == 51, fault > 2,
                if fault == 3 { receipt matches Err(e) && e@ == "deliver"@ } else { receipt == Ok(Some(62u8)) }
            ensures if fault == 3 { r matches Err(e) && e@ == "deliver"@ } else { r == Ok(0i32) }
        { match receipt { Err(e) => Err(e), Ok(_) => Ok(0) } });
    if fault == 0 { assert(result matches Err(e) && e@ == "run"@); }
    else if fault == 1 { assert(result matches Err(e) && e@ == "attempt"@); }
    else if fault == 2 { assert(result matches Err(e) && e@ == "job"@); }
    else if fault == 3 { assert(result matches Err(e) && e@ == "deliver"@); }
    else { assert(result == Ok(0i32)); }
}

#[cfg(verus_keep_ghost)]
fn promotion_reads_the_declared_workflow_and_binds_the_selected_input(fault:u8) {
    use policy::native_delivery::{prepare_promotion,promotion_environment};
    use policy::workflow_identity::Channel;
    let empty = promotion_environment(Some(""),"CHRONO_RELEASE_PREVIEW_RUN");
    assert(empty == Ok(""));
    let absent = promotion_environment(None,"CHRONO_RELEASE_PREVIEW_RUN");
    proof {
        reveal_strlit("E_RELEASE_PROMOTION: missing ");
        reveal_strlit("CHRONO_RELEASE_PREVIEW_RUN");
        reveal_strlit("E_RELEASE_PROMOTION: missing CHRONO_RELEASE_PREVIEW_RUN");
        assert("E_RELEASE_PROMOTION: missing "@ + "CHRONO_RELEASE_PREVIEW_RUN"@
            =~= "E_RELEASE_PROMOTION: missing CHRONO_RELEASE_PREVIEW_RUN"@);
    }
    assert(absent matches Err(e) && e@ == "E_RELEASE_PROMOTION: missing CHRONO_RELEASE_PREVIEW_RUN"@);
    let result = prepare_promotion(&Channel::Stable,Some((8,"workflow.json")),["version","commit","tree"],
        |path:&'static str| -> (r:Result<u8,String>) requires path == "workflow.json"
            ensures if fault == 0 { r matches Err(e) && e@ == "workflow"@ } else { r == Ok(15u8) }
        { if fault == 0 { Err("workflow".to_string()) } else { Ok(15) } },
        |key:&'static str| -> (r:Result<&'static str,String>)
            requires fault > 0, key == "CHRONO_RELEASE_PREVIEW_RUN"
                || (fault > 1 && key == "CHRONO_RELEASE_PREVIEW_ATTEMPT") || (fault > 2 && key == "CHRONO_RELEASE_RUN"),
            ensures if key == "CHRONO_RELEASE_PREVIEW_RUN" {
                if fault == 1 { r matches Err(e) && e@ == "run"@ } else { r == Ok("29") }
            } else if key == "CHRONO_RELEASE_PREVIEW_ATTEMPT" {
                if fault == 2 { r matches Err(e) && e@ == "attempt"@ } else { r == Ok("2") }
            } else if fault == 3 { r == Ok("29") } else { r == Ok("30") },
        {
            if str::eq(key,"CHRONO_RELEASE_PREVIEW_RUN") {
                if fault == 1 { Err("run".to_string()) } else { Ok("29") }
            } else if str::eq(key,"CHRONO_RELEASE_PREVIEW_ATTEMPT") {
                if fault == 2 { Err("attempt".to_string()) } else { Ok("2") }
            } else if fault == 3 { Ok("29") } else { Ok("30") }
        },
        |source:[&'static str;3]| -> (r:Result<u8,String>)
            requires fault > 3, source[0] == "version", source[1] == "commit", source[2] == "tree"
            ensures r == Ok(21u8) { Ok(21) },
        |workflow:u8,preview:u8,run:&'static str,attempt:&'static str| -> (r:Result<Option<u8>,String>)
            requires fault > 3, workflow == 15, preview == 21, run == "29", attempt == "2"
            ensures if fault == 4 { r == Ok(None) } else { r == Ok(Some(27u8)) }
        { if fault == 4 { Ok(None) } else { Ok(Some(27)) } });
    if fault == 0 { assert(result matches Err(e) && e@ == "workflow"@); }
    else if fault == 1 { assert(result matches Err(e) && e@ == "run"@); }
    else if fault == 2 { assert(result matches Err(e) && e@ == "attempt"@); }
    else if fault == 3 { assert(result matches Err(e) && e@ == "E_RELEASE_PROMOTION: preview must be a completed earlier run"@); }
    else if fault == 4 { assert(result matches Err(e) && e@ == "E_RELEASE_PROMOTION: required original preview run or artifact is unavailable"@); }
    else { assert(result == Ok(27u8)); }
}

fn template_binding_and_build_read_disjoint_inputs() {
    use policy::template_build::{TemplateFailure,run_template};
    let bind = run_template("bind-template-source",
        |key:&'static str| -> (r:Result<String,TemplateFailure>) requires key == "SOURCE_SHA"
            ensures r matches Ok(sha) && sha@ == "pinned"@ { Ok("pinned".to_string()) },
        || -> (r:Option<String>) requires false { None },
        |sha:String| -> (r:i32) requires sha@ == "pinned"@ ensures r == 37 { 37 },
        |_:String,_:String,_:Option<String>| -> (r:Result<i32,TemplateFailure>) requires false { Ok(0) },
        |_:String,_:String,_:(String,String,String),_:(String,String,String)| -> (r:Result<(),TemplateFailure>)
            requires false { Ok(()) });
    assert(bind == Ok(37i32));
    let build = run_template("build-template-binary",
        |key:&'static str| -> (r:Result<String,TemplateFailure>) requires key == "RUNNER_TEMP" || key == "PLATFORM"
            ensures r matches Ok(value) && value@ == if key == "RUNNER_TEMP" { "runner"@ } else { "platform"@ }
        { if str::eq(key,"RUNNER_TEMP") { Ok("runner".to_string()) } else { Ok("platform".to_string()) } },
        || -> (r:Option<String>) ensures r matches Some(path) && path@ == "target"@ { Some("target".to_string()) },
        |_:String| -> (r:i32) requires false { 0 },
        |temp:String,platform:String,path:Option<String>| -> (r:Result<i32,TemplateFailure>)
            requires temp@ == "runner"@, platform@ == "platform"@, path matches Some(p) && p@ == "target"@
            ensures r == Ok(17i32) { Ok(17) },
        |_:String,_:String,_:(String,String,String),_:(String,String,String)| -> (r:Result<(),TemplateFailure>)
            requires false { Ok(()) });
    assert(build == Ok(17i32));
}

fn template_receipt_reads_the_output_and_original_lineage_in_order(missing:bool) {
    use policy::template_build::{TemplateFailure,run_template};
    let recorded = run_template("record-template-artifact",
        |key:&'static str| -> (r:Result<String,TemplateFailure>)
            requires key == "RUNNER_TEMP" || key == "PLATFORM" || key == "GITHUB_OUTPUT" || key == "OUTPUT_KEY"
                || key == "ARTIFACT_ID" || key == "ARCHIVE_SHA" || (!missing && (key == "GITHUB_RUN_ID" || key == "GITHUB_RUN_ATTEMPT")),
            ensures if missing && key == "ARCHIVE_SHA" { r matches Err((1,e)) && e@ == "archive missing"@ }
                else { r matches Ok(value) && value@ == key@ },
        { if missing && str::eq(key,"ARCHIVE_SHA") { Err((1,"archive missing".to_string())) } else { Ok(key.to_string()) } },
        || -> (r:Option<String>) requires false { None },
        |_:String| -> (r:i32) requires false { 0 },
        |_:String,_:String,_:Option<String>| -> (r:Result<i32,TemplateFailure>) requires false { Ok(0) },
        |temp:String,platform:String,d:(String,String,String),a:(String,String,String)| -> (r:Result<(),TemplateFailure>)
            requires !missing, temp@ == "RUNNER_TEMP"@, platform@ == "PLATFORM"@,
                d.0@ == "GITHUB_OUTPUT"@, d.1@ == "OUTPUT_KEY"@, d.2@ == "ARTIFACT_ID"@,
                a.0@ == "ARCHIVE_SHA"@, a.1@ == "GITHUB_RUN_ID"@, a.2@ == "GITHUB_RUN_ATTEMPT"@
            ensures r == Ok(()) { Ok(()) });
    if missing { assert(recorded matches Err((1,e)) && e@ == "archive missing"@); }
    else { assert(recorded == Ok(0i32)); }
}

fn template_receipt_fails_before_open_and_appends_the_measured_file(fault:u8) {
    use policy::template_build::{TemplateFailure,record_artifact};
    let receipt = record_artifact(13u8,"linux",["key","id","archive","run","try"],
        || -> (r:Result<String,TemplateFailure>) ensures r matches Ok(binary) && binary@ == "tool"@ { Ok("tool".to_string()) },
        |name:String| -> (r:Result<String,TemplateFailure>) requires name@ == "tool"@ + "-"@ + "linux"@
            ensures if fault == 0 { r matches Err((1,e)) && e@ == "digest"@ } else { r matches Ok(digest) && digest@ == "file"@ }
        { if fault == 0 { Err((1,"digest".to_string())) } else { Ok("file".to_string()) } },
        |id:&str,archive:&str,digest:&String,run:&str,attempt:&str| -> (r:Result<String,TemplateFailure>)
            requires fault != 0, id@ == "id"@, archive@ == "archive"@, digest@ == "file"@, run@ == "run"@, attempt@ == "try"@
            ensures if fault == 1 { r matches Err((1,e)) && e@ == "encoding"@ } else { r matches Ok(json) && json@ == "json"@ }
        { if fault == 1 { Err((1,"encoding".to_string())) } else { Ok("json".to_string()) } },
        |output:u8| -> (r:Result<u8,TemplateFailure>) requires fault > 1, output == 13
            ensures if fault == 2 { r matches Err((1,e)) && e@ == "open"@ } else { r == Ok(31u8) }
        { if fault == 2 { Err((1,"open".to_string())) } else { Ok(31) } },
        |handle:u8,key:&str,json:String| -> (r:Result<(),TemplateFailure>)
            requires fault > 2, handle == 31, key@ == "key"@, json@ == "json"@
            ensures r == Ok(()) { Ok(()) });
    if fault == 0 { assert(receipt matches Err((1,e)) && e@ == "digest"@); }
    else if fault == 1 { assert(receipt matches Err((1,e)) && e@ == "encoding"@); }
    else if fault == 2 { assert(receipt matches Err((1,e)) && e@ == "open"@); }
    else { assert(receipt == Ok(())); }
}

fn cargo_script_keeps_the_first_child_status_and_exercises_before_copy(fault:u8) {
    use policy::template_build::{TemplateFailure,cargo_steps};
    let binary = if fault == 1 { None } else { Some("binary") };
    let result = cargo_steps(10u8,"manifest",binary,"asset",
        |session:u8,manifest:&str| -> (r:Result<(u8,i32),TemplateFailure>)
            requires session == 10, manifest == "manifest" ensures r == Ok((11u8,if fault == 0 { 47i32 } else { 0i32 }))
        { Ok((11,if fault == 0 { 47 } else { 0 })) },
        |session:u8,program:&str| -> (r:Result<(u8,i32),TemplateFailure>)
            requires fault > 1, session == 11, program == "binary"
            ensures r == Ok((19u8,if fault == 2 { 53i32 } else { 0i32 }))
        { Ok((19,if fault == 2 { 53 } else { 0 })) },
        |session:u8,program:&str,asset:&str| -> (r:Result<i32,TemplateFailure>)
            requires fault > 2, session == 19, program == "binary", asset == "asset"
            ensures r == Ok(59i32) { Ok(59) });
    if fault == 0 { assert(result == Ok(47i32)); }
    else if fault == 1 { assert(result matches Err((1,e)) && e@ == "CARGO_TARGET_DIR: unbound variable"@); }
    else if fault == 2 { assert(result == Ok(53i32)); }
    else { assert(result == Ok(59i32)); }
}

fn script_dispatch_and_template_completion_keep_the_original_status() {
    use policy::template_build::{CargoStep,ScriptReason,script_invocation,script_launch_failure,template_completion};
    let short = script_invocation(&[1u8,2],false,
        || -> (r:Option<u8>) requires false { None },
        |_: (&u8,&u8,&u8,&u8,&u8),_:Option<u8>,_:bool| -> (r:i32) requires false { 0 });
    assert(short is Err);
    let valid = script_invocation(&[2u8,3,4,5,6],true,
        || -> (r:Option<u8>) ensures r == Some(7u8) { Some(7) },
        |values:(&u8,&u8,&u8,&u8,&u8),target:Option<u8>,bash3:bool| -> (r:i32)
            requires *values.0 == 2, *values.1 == 3, *values.2 == 4, *values.3 == 5, *values.4 == 6,
                target == Some(7u8), bash3,
            ensures r == 17 { 17 });
    assert(valid == Ok(17i32));
    let compile = script_launch_failure(CargoStep::Compile,true,false,|| -> (r:bool) requires false { false });
    let exercise = script_launch_failure(CargoStep::Exercise,false,true,|| -> (r:bool) ensures r { true });
    assert(compile == (5u8,127i32,ScriptReason::MissingCommand));
    assert(exercise == (6u8,126i32,ScriptReason::Bash3Directory));
    let silent = template_completion(Err((5,String::new())));
    proof { reveal_strlit("original"); }
    let diagnosed = template_completion(Err((1,"original".to_string())));
    assert(silent == (5i32,None));
    assert(diagnosed.0 == 1 && (diagnosed.1 matches Some(e) && e@ == "original"@));
}
}

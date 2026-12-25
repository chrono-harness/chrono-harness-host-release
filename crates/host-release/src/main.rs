#[cfg(verus_keep_ghost)]
use super::same_text;
#[cfg(not(verus_keep_ghost))]
use chrono_host_release::verified_recipe::same_text;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn roadmap_english(lang: Option<&str>) -> (english: bool)
    ensures english == !(lang.is_some() && lang.unwrap()@ == "zh-CN"@),
{
    match lang { Some(code) => !same_text(code, "zh-CN"), None => true }
}

pub fn template_run_command(args: &[String]) -> (selected: bool)
    ensures selected == (args.len() == 1 && args@[0]@ == "template-run-v1"@),
{
    args.len() == 1 && same_text(args[0].as_str(), "template-run-v1")
}

/// Only a separate validator delimiter selects content. Pass the entire
/// request, including the delimiter, to exactly the selected adapter.
pub fn dispatch_assets<'a, T, C, V>(args: &'a [String], component: C, content: V)
    -> (out: Option<T>)
    where C: FnOnce(&'a [String]) -> T, V: FnOnce(&'a [String]) -> T,
    requires
        forall|tail: &'a [String]| args.len() > 0 && args@[0]@ == "publish-assets"@
            && tail@ == args@.skip(1) && !has_separator(tail@)
            ==> #[trigger] component.requires((tail,)),
        forall|tail: &'a [String]| args.len() > 0 && args@[0]@ == "publish-assets"@
            && tail@ == args@.skip(1) && has_separator(tail@)
            ==> #[trigger] content.requires((tail,)),
    ensures
        out.is_some() == (args.len() > 0 && args@[0]@ == "publish-assets"@),
        out.is_some() ==> exists|tail: &'a [String]| #[trigger] tail@ == args@.skip(1)
            && if has_separator(tail@) { content.ensures((tail,), out.unwrap()) }
               else { component.ensures((tail,), out.unwrap()) },
{
    if args.is_empty() || !same_text(args[0].as_str(), "publish-assets") { return None; }
    let request = &args[1..];
    if contains_separator(request) { Some(content(request)) }
    else { Some(component(request)) }
}

fn contains_separator(request: &[String]) -> (found: bool)
    ensures found == has_separator(request@),
{
    for i in 0..request.len()
        invariant
            forall|j: int| 0 <= j < i ==> (#[trigger] request@[j])@ != "--"@,
    {
        if same_text(request[i].as_str(), "--") {
            assert(has_separator(request@));
            return true;
        }
    }
    false
}

pub open spec fn has_separator(request: Seq<String>) -> bool {
    exists|i: int| 0 <= i < request.len() && (#[trigger] request[i])@ == "--"@
}

pub fn pushed_tag_command(args: &[String]) -> (requested: Option<bool>)
    ensures
        (requested == Some(false)) == (args.len() == 2 && args@[0]@ == "check-pushed-tag"@),
        (requested == Some(true)) == (args.len() == 3 && args@[0]@ == "check-pushed-tag"@
            && args@[2]@ == "--prerelease"@),
{
    if args.len() < 2 || !same_text(args[0].as_str(), "check-pushed-tag") {
        None
    } else if args.len() == 2 {
        Some(false)
    } else if args.len() == 3 && same_text(args[2].as_str(), "--prerelease") {
        Some(true)
    } else {
        None
    }
}

/// Only the exact installer's paging command selects a response-header file.
pub fn release_page_headers(args: &[String]) -> (headers: Option<&str>)
    ensures
        headers.is_some() == (args.len() == 3 && args@[0]@ == "resolve-install-v1"@
            && args@[1]@ == "--page-state"@),
        headers.is_some() ==> headers.unwrap()@ == args@[2]@,
{
    if args.len() == 3 && same_text(args[0].as_str(), "resolve-install-v1")
        && same_text(args[1].as_str(), "--page-state") {
        Some(args[2].as_str())
    } else {
        None
    }
}

/// The generated installer consumes these two complete tokens or the original parser error.
pub fn release_page_output(observed: Result<bool, String>) -> (out: Result<&'static str, String>)
    ensures match observed {
        Ok(true) => out is Ok && out.unwrap()@ == "next"@,
        Ok(false) => out is Ok && out.unwrap()@ == "done"@,
        Err(error) => out is Err && out.unwrap_err()@ == error@,
    },
{
    match observed {
        Ok(true) => Ok("next"),
        Ok(false) => Ok("done"),
        Err(error) => Err(error),
    }
}

pub open spec fn install_command(args: Seq<String>) -> bool {
    args.len() > 0 && args[0]@ == "resolve-install-v1"@
}

pub open spec fn install_tool_request(args: Seq<String>) -> bool {
    install_command(args) && args.len() >= 7
        && (args[1]@ == "--mise-tool"@ || args[1]@ == "--fresh-mise-tool"@)
}

pub open spec fn fresh_install(mode: String) -> bool {
    mode@ == "--fresh-mise-tool"@
}

/// Keep the original handler result, including nonzero curl statuses. A
/// seven-word mise request still reaches the renderer's missing-page error.
/// Other shapes must remain available to the positional recipe commands.
pub fn dispatch_install<'a, T, S, H, D, M>(args: &'a [String], stdin: S, headers: H,
    download: D, render: M) -> (out: Option<T>)
    where S: FnOnce() -> T,
          H: FnOnce(&'a str) -> T,
          D: FnOnce(&'a String, &'a String) -> T,
          M: FnOnce(&'a String, &'a String, &'a String, &'a String, &'a String, &'a [String], bool) -> T,
    requires
        install_command(args@) && args.len() == 1 ==> stdin.requires(()),
        forall|path:&'a str| install_command(args@) && args.len() == 3
            && args@[1]@ == "--page-state"@ && path@ == args@[2]@
            ==> #[trigger] headers.requires((path,)),
        install_command(args@) && args.len() == 4 && args@[1]@ == "--download-pages"@
            ==> download.requires((&args[2], &args[3])),
        forall|pages:&'a [String]| install_tool_request(args@) && pages@ == args@.skip(7)
            ==> #[trigger] render.requires((&args[2], &args[3], &args[4], &args[5], &args[6],
                pages, fresh_install(args@[1]))),
    ensures
        if !install_command(args@) { out is None }
        else if args.len() == 1 { out is Some && stdin.ensures((), out.unwrap()) }
        else if args.len() == 3 && args@[1]@ == "--page-state"@ {
            out is Some && exists|path:&'a str| #[trigger] path@ == args@[2]@
                && headers.ensures((path,), out.unwrap())
        } else if args.len() == 4 && args@[1]@ == "--download-pages"@ {
            out is Some && download.ensures((&args[2], &args[3]), out.unwrap())
        } else if install_tool_request(args@) {
            out is Some && exists|pages:&'a [String]| #[trigger] pages@ == args@.skip(7)
                && render.ensures((&args[2], &args[3], &args[4], &args[5], &args[6],
                    pages, args@[1]@ == "--fresh-mise-tool"@), out.unwrap())
        } else { out is None },
{
    if args.is_empty() || !same_text(args[0].as_str(), "resolve-install-v1") { return None; }
    if args.len() == 1 { return Some(stdin()); }
    if let Some(path) = release_page_headers(args) { return Some(headers(path)); }
    let mode = args[1].as_str();
    if args.len() == 4 && same_text(mode, "--download-pages") {
        return Some(download(&args[2], &args[3]));
    }
    let fresh = same_text(mode, "--fresh-mise-tool");
    if args.len() >= 7 && (fresh || same_text(mode, "--mise-tool")) {
        let pages = &args[7..];
        assert(render.requires((&args[2], &args[3], &args[4], &args[5], &args[6],
            pages, fresh_install(args@[1]))));
        return Some(render(&args[2], &args[3], &args[4], &args[5], &args[6], pages, fresh));
    }
    None
}

#[verifier::prophetic]
pub open spec fn delivered<T, W: FnOnce(T) -> Result<(), String>>(
    resolved: Result<T, String>, write: W, out: Result<i32, String>,
) -> bool {
    match resolved {
        Err(e) => out == Err(e),
        Ok(value) => match out {
            Ok(code) => code == 0 && write.ensures((value,), Ok(())),
            Err(e) => write.ensures((value,), Err(e)),
        },
    }
}

/// A parser failure must not emit a partial record. Propagate the writer's
/// original error when the selected output cannot be delivered.
pub fn write_resolved<T, W>(resolved: Result<T, String>, write: W) -> (out: Result<i32, String>)
    where W: FnOnce(T) -> Result<(), String>,
    requires resolved is Ok ==> write.requires((resolved->Ok_0,)),
    ensures delivered(resolved, write, out),
{
    let value = resolved?;
    let written = write(value);
    assert(write.ensures((value,), written));
    written?;
    Ok(0)
}

/// A process exit is a byte. Do not truncate an invalid code to success.
pub fn cli_completion(result: Result<i32, String>) -> (out: (u8, Option<String>))
    ensures match result {
        Ok(code) => out.1 is None && out.0 == if 0 <= code <= 255 { code as u8 } else { 2u8 },
        Err(message) => out == (2u8, Some(message)),
    },
{
    match result {
        Ok(code) if code >= 0 && code <= 255 => (code as u8, None),
        Ok(_) => (2, None),
        Err(message) => (2, Some(message)),
    }
}

pub fn select_preview_command(flag: &str) -> (selected: bool)
    ensures selected == (flag@ == "--select-preview"@),
{
    same_text(flag, "--select-preview")
}
/// A validator succeeds silently. A query always supplies one JSON value,
/// including null (no stable release). Preserve the selected handler's error.
pub enum Validation { Run, Acceptance, Release }
pub enum Query { Promotion, Origins, Latest, Next, Pin, Publication }

pub open spec fn validation(args: Seq<String>) -> Option<Validation> {
    if args.len() != 1 { None }
    else if args[0]@ == "template-run-v1"@ { Some(Validation::Run) }
    else if args[0]@ == "template-acceptance-v1"@ { Some(Validation::Acceptance) }
    else if args[0]@ == "template-release-v1"@ { Some(Validation::Release) }
    else { None }
}

pub open spec fn query(args: Seq<String>) -> Option<Query> {
    if args.len() != 1 { None }
    else if args[0]@ == "template-promotion-v1"@ { Some(Query::Promotion) }
    else if args[0]@ == "template-binary-origins-v1"@ { Some(Query::Origins) }
    else if args[0]@ == "template-latest-stable-v1"@ { Some(Query::Latest) }
    else if args[0]@ == "template-next-version-v1"@ { Some(Query::Next) }
    else if args[0]@ == "template-consumer-pin-v1"@ { Some(Query::Pin) }
    else if args[0]@ == "template-publication-v1"@ { Some(Query::Publication) }
    else { None }
}

pub fn dispatch_template<T, V, Q, W>(args: &[String], validate: V, read: Q, write: W)
    -> (out: Option<Result<i32, String>>)
    where V: FnOnce(Validation) -> Result<(), String>, Q: FnOnce(Query) -> Result<T, String>,
          W: FnOnce(T) -> Result<(), String>,
    requires
        validation(args@) is Some ==> validate.requires((validation(args@).unwrap(),)),
        query(args@) is Some ==> read.requires((query(args@).unwrap(),)),
        forall|value: T| query(args@) is Some && read.ensures((query(args@).unwrap(),), Ok(value))
            ==> #[trigger] write.requires((value,)),
    ensures
        if validation(args@) is Some {
            exists|checked: Result<(), String>|
                #[trigger] validate.ensures((validation(args@).unwrap(),), checked)
                && out == Some(match checked { Ok(()) => Ok(0i32), Err(e) => Err(e) })
        } else if query(args@) is Some {
            out is Some && exists|reply: Result<T, String>|
                #[trigger] read.ensures((query(args@).unwrap(),), reply)
                && delivered(reply, write, out.unwrap())
        } else { out is None },
{
    if args.len() != 1 { return None; }
    let cmd = args[0].as_str();
    let check = if template_run_command(args) { Validation::Run }
    else if same_text(cmd, "template-acceptance-v1") { Validation::Acceptance }
    else if same_text(cmd, "template-release-v1") { Validation::Release }
    else {
        let request = if same_text(cmd, "template-promotion-v1") { Query::Promotion }
        else if same_text(cmd, "template-binary-origins-v1") { Query::Origins }
        else if same_text(cmd, "template-latest-stable-v1") { Query::Latest }
        else if same_text(cmd, "template-next-version-v1") { Query::Next }
        else if same_text(cmd, "template-consumer-pin-v1") { Query::Pin }
        else if same_text(cmd, "template-publication-v1") { Query::Publication }
        else { return None; };
        assert(query(args@) == Some(request));
        let reply = read(request);
        assert(read.ensures((request,), reply));
        let written = write_resolved(reply, write);
        assert(exists|r: Result<T, String>| #[trigger] read.ensures((request,), r)
            && delivered(r, write, written));
        return Some(written);
    };
    assert(validation(args@) == Some(check));
    let checked = validate(check);
    assert(validate.ensures((check,), checked));
    Some(match checked {
        Ok(()) => Ok(0),
        Err(e) => Err(e),
    })
}

/// Positional recipe modes own their operands. Only the exact arity for a
/// mode can reach its handler. A two-word request is always a local recipe
/// here, even when the root happens to spell a one-word template command.
pub enum RecipeMode<'a> {
    Local,
    Unit(&'a String),
    Collect,
    Export,
    Deliver(&'a String),
    Install(&'a String, &'a String),
    Plan(&'a String, &'a String),
    Select(&'a String, &'a String),
}

pub open spec fn recipe_mode<'a>(args: &'a [String]) -> Option<RecipeMode<'a>> {
    if args.len() == 2 { Some(RecipeMode::Local) }
    else if args.len() == 3 && args@[2]@ == "--collect"@ { Some(RecipeMode::Collect) }
    else if args.len() == 3 && args@[2]@ == "--export-frontend"@ { Some(RecipeMode::Export) }
    else if args.len() == 4 && args@[2]@ == "--unit"@ { Some(RecipeMode::Unit(&args[3])) }
    else if args.len() == 4 && args@[2]@ == "--deliver"@ { Some(RecipeMode::Deliver(&args[3])) }
    else if args.len() == 5 && args@[2]@ == "--install"@ {
        Some(RecipeMode::Install(&args[3], &args[4]))
    } else if args.len() == 5 && args@[2]@ == "--plan-preview"@ {
        Some(RecipeMode::Plan(&args[3], &args[4]))
    } else if args.len() == 5 && args@[2]@ == "--select-preview"@ {
        Some(RecipeMode::Select(&args[3], &args[4]))
    } else { None }
}

pub fn dispatch_recipe<'a, T, F>(args: &'a [String], execute: F) -> (out: Option<T>)
    where F: FnOnce(&'a String, &'a String, RecipeMode<'a>) -> T,
    requires
        recipe_mode(args) is Some ==>
            execute.requires((&args[0], &args[1], recipe_mode(args).unwrap())),
    ensures
        out.is_some() == recipe_mode(args).is_some(),
        out is Some ==> args.len() >= 2 &&
            execute.ensures((&args[0], &args[1], recipe_mode(args).unwrap()), out.unwrap()),
{
    if args.len() < 2 { return None; }
    let mode = if args.len() == 2 { RecipeMode::Local }
    else {
        let flag = args[2].as_str();
        if args.len() == 3 {
            if same_text(flag, "--collect") { RecipeMode::Collect }
            else if same_text(flag, "--export-frontend") { RecipeMode::Export }
            else { return None; }
        } else if args.len() == 4 {
            if same_text(flag, "--unit") { RecipeMode::Unit(&args[3]) }
            else if same_text(flag, "--deliver") { RecipeMode::Deliver(&args[3]) }
            else { return None; }
        } else if args.len() == 5 {
            if same_text(flag, "--install") { RecipeMode::Install(&args[3], &args[4]) }
            else if same_text(flag, "--plan-preview") { RecipeMode::Plan(&args[3], &args[4]) }
            else if select_preview_command(flag) { RecipeMode::Select(&args[3], &args[4]) }
            else { return None; }
        } else { return None; }
    };
    Some(execute(&args[0], &args[1], mode))
}

/// Decode only the two discriminator words. Script operands remain native OS strings.
pub fn script_prefix(command: Option<&str>, flag: Option<&str>) -> (yes: bool)
    ensures yes == (command is Some && command.unwrap()@ == "build-template-binary"@
        && flag is Some && flag.unwrap()@ == "--script"@),
{
    match (command, flag) {
        (Some(c), Some(f)) => same_text(c, "build-template-binary") && same_text(f, "--script"),
        _ => false,
    }
}

pub enum Adapter<'a> { Native, Copier, Diagnostic(&'a String) }

/// Requests borrow the original operands, including empty strings and paths with spaces.
pub enum Route<'a> {
    Recover(&'a [String]),
    Checkout(Option<&'a String>),
    Workflow(&'a [String]),
    Pin(&'a [String]),
    Copier(&'a String, &'a String, &'a [String]),
    Selector(&'a [String]),
    Assets(&'a [String]),
    Content(&'a [String]),
    SelfRelease(&'a String),
    Build(&'a String),
    Plan(Adapter<'a>),
    Publish(Adapter<'a>),
    Qualify(&'a String),
    Document(&'a [String]),
    History(&'a [String]),
    Stage(&'a [String]),
    Readback(&'a [String]),
    Cleanup(&'a [String]),
    Update(&'a [String]),
    Match,
    Tag(&'a String, bool, bool),
    Client,
    Sync(&'a String, &'a String, &'a String),
    Issue(&'a String, &'a String),
    Roadmap,
    Invalid(&'static str),
    Other,
}

/// Tag output is requested only for the two explicit flags. GitHub output
/// also carries the field name, while --prerelease prints just the value.
fn tag_or_roadmap(args: &[String]) -> (out: Route<'_>)
    ensures trailing(args, out),
{
    if let Some(print) = pushed_tag_command(args) {
        return Route::Tag(&args[1], print, false);
    }
    if args.is_empty() { return Route::Other; }
    let name = args[0].as_str();
    if args.len() == 3 && same_text(name, "check-pushed-tag")
        && same_text(args[2].as_str(), "--github-output") {
        Route::Tag(&args[1], true, true)
    } else if args.len() == 1 && same_text(name, "roadmap-client-v1") {
        Route::Client
    } else if args.len() == 4 && same_text(name, "sync-roadmap") {
        Route::Sync(&args[1], &args[2], &args[3])
    } else if args.len() == 3 && same_text(name, "sync-release-issue") {
        Route::Issue(&args[1], &args[2])
    } else if args.len() == 1 && same_text(name, "roadmap-v1") {
        Route::Roadmap
    } else { Route::Other }
}

pub open spec fn trailing<'a>(args: &'a [String], out: Route<'a>) -> bool {
    if args.len() == 0 { out == Route::Other }
    else if args@[0]@ == "check-pushed-tag"@ && args.len() == 2 {
        out == Route::Tag(&args[1], false, false)
    } else if args@[0]@ == "check-pushed-tag"@ && args.len() == 3
        && (args@[2]@ == "--github-output"@ || args@[2]@ == "--prerelease"@) {
        out == Route::Tag(&args[1], true, args@[2]@ == "--github-output"@)
    } else if args.len() == 1 && args@[0]@ == "roadmap-client-v1"@ { out == Route::Client }
    else if args.len() == 4 && args@[0]@ == "sync-roadmap"@ {
        out == Route::Sync(&args[1], &args[2], &args[3])
    } else if args.len() == 3 && args@[0]@ == "sync-release-issue"@ {
        out == Route::Issue(&args[1], &args[2])
    } else if args.len() == 1 && args@[0]@ == "roadmap-v1"@ { out == Route::Roadmap }
    else { out == Route::Other }
}

/// Publication commands take precedence over positional recipes. Only the
/// inventory matcher consumes stdin without accepting a tail.
pub open spec fn publication_route<'a>(args: &'a [String], out: Route<'a>) -> bool {
    let name = args@[0]@;
    if args.len() == 2 && name == "qualify-publication"@ { out == Route::Qualify(&args[1]) }
    else if name == "release-document"@ { out is Document && (out->Document_0)@ == args@.skip(1) }
    else if name == "source-tag-history"@ { out is History && (out->History_0)@ == args@.skip(1) }
    else if name == "stage-release-asset"@ { out is Stage && (out->Stage_0)@ == args@.skip(1) }
    else if name == "verify-release-readback"@ { out is Readback && (out->Readback_0)@ == args@.skip(1) }
    else if name == "cleanup-created-assets"@ { out is Cleanup && (out->Cleanup_0)@ == args@.skip(1) }
    else if name == "update-release-page"@ { out is Update && (out->Update_0)@ == args@.skip(1) }
    else if name == "match-release-assets"@ {
        if args.len() == 1 { out == Route::Match }
        else { out == Route::Invalid("usage: chrono-host-release match-release-assets < inventory.json") }
    } else { trailing(args, out) }
}

fn publication_command(args: &[String]) -> (out: Route<'_>)
    requires args.len() > 0,
    ensures publication_route(args, out),
{
    let name = args[0].as_str();
    let rest = &args[1..];
    if args.len() == 2 && same_text(name, "qualify-publication") { Route::Qualify(&args[1]) }
    else if same_text(name, "release-document") { Route::Document(rest) }
    else if same_text(name, "source-tag-history") { Route::History(rest) }
    else if same_text(name, "stage-release-asset") { Route::Stage(rest) }
    else if same_text(name, "verify-release-readback") { Route::Readback(rest) }
    else if same_text(name, "cleanup-created-assets") { Route::Cleanup(rest) }
    else if same_text(name, "update-release-page") { Route::Update(rest) }
    else if same_text(name, "match-release-assets") {
        if args.len() == 1 { Route::Match }
        else { Route::Invalid("usage: chrono-host-release match-release-assets < inventory.json") }
    } else { tag_or_roadmap(args) }
}

/// A three-word diagnostic request reserves the flag even for unknown
/// commands. An unknown two-word Copier request can still be a local recipe.
pub open spec fn template_route<'a>(args: &'a [String], out: Route<'a>) -> bool {
    let name = args@[0]@;
    let diagnostic = args.len() == 3 && args@[1]@ == "--copier-diagnostic"@;
    let copier = args.len() == 2 && args@[1]@ == "--copier-cli"@;
    let adapter = if diagnostic { Adapter::Diagnostic(&args[2]) }
        else if copier { Adapter::Copier } else { Adapter::Native };
    if args.len() == 1 && (name == "stage-self-release"@ || name == "publish-self-release"@) {
        out == Route::SelfRelease(&args[0])
    } else if args.len() == 1 && (name == "bind-template-source"@
        || name == "build-template-binary"@ || name == "record-template-artifact"@) {
        out == Route::Build(&args[0])
    } else if (args.len() == 1 || diagnostic || copier) && name == "plan-template-release"@ {
        out == Route::Plan(adapter)
    } else if (args.len() == 1 || diagnostic || copier) && name == "publish-template-release"@ {
        out == Route::Publish(adapter)
    } else if diagnostic { out == Route::Invalid("unknown Copier release command") }
    else { publication_route(args, out) }
}

fn template_command(args: &[String]) -> (out: Route<'_>)
    requires args.len() > 0,
    ensures template_route(args, out),
{
    let name = args[0].as_str();
    if args.len() == 1 {
        if same_text(name, "stage-self-release") || same_text(name, "publish-self-release") {
            return Route::SelfRelease(&args[0]);
        }
        if same_text(name, "bind-template-source") || same_text(name, "build-template-binary")
            || same_text(name, "record-template-artifact") {
            return Route::Build(&args[0]);
        }
    }
    let adapter = if args.len() == 1 { Adapter::Native }
    else if args.len() == 2 && same_text(args[1].as_str(), "--copier-cli") { Adapter::Copier }
    else if args.len() == 3 && same_text(args[1].as_str(), "--copier-diagnostic") {
        Adapter::Diagnostic(&args[2])
    } else { return publication_command(args); };
    if same_text(name, "plan-template-release") { Route::Plan(adapter) }
    else if same_text(name, "publish-template-release") { Route::Publish(adapter) }
    else if args.len() == 3 { Route::Invalid("unknown Copier release command") }
    else { publication_command(args) }
}

/// Landing flags hand the entire original request to the workflow parser.
/// Do not fall through to positional recipes when a required operand is missing.
pub open spec fn named_route<'a>(args: &'a [String], out: Route<'a>) -> bool {
    if args.len() == 0 { out == Route::Other } else {
        let cmd = args@[0]@;
        if cmd == "recover-dependency-landing"@ {
            out is Recover && (out->Recover_0)@ == args@.skip(1)
        } else if cmd == "checkout-dependency-landing"@ && args.len() == 1 {
            out == Route::Checkout(None)
        } else if cmd == "checkout-dependency-landing"@ && args.len() == 3 && args@[1]@ == "--python-entry"@ {
            out == Route::Checkout(Some(&args[2]))
        } else if cmd == "checkout-dependency-landing"@ && args.len() >= 2 && (
            args@[1]@ == "--prepare"@ || args@[1]@ == "--bind"@ ||
            args@[1]@ == "--pin"@ || args@[1]@ == "--head"@) {
            out is Workflow && (out->Workflow_0)@ == args@.skip(1)
        } else if cmd == "publish-component-action"@ {
            if args.len() < 2 || args@[1]@ != "--copier-cli"@ {
                out is Pin && (out->Pin_0)@ == args@.skip(1)
            } else if args.len() == 2 { out == Route::Invalid("missing Copier launcher path") }
            else if args.len() == 3 { out == Route::Invalid("missing Copier terminal columns") }
            else { out is Copier && out->Copier_0 == &args[2] && out->Copier_1 == &args[3]
                && (out->Copier_2)@ == args@.skip(4) }
        } else if cmd == "select-dependency-landing"@ {
            out is Selector && (out->Selector_0)@ == args@.skip(1)
        } else if cmd == "publish-assets"@ {
            if has_separator(args@.skip(1)) { out is Content && (out->Content_0)@ == args@.skip(1) }
            else { out is Assets && (out->Assets_0)@ == args@.skip(1) }
        } else { template_route(args, out) }
    }
}

pub fn named_command<'a>(args: &'a [String]) -> (out: Route<'a>)
    ensures named_route(args, out),
{
    if args.is_empty() { return Route::Other; }
    let cmd = args[0].as_str();
    let rest = &args[1..];
    if same_text(cmd, "recover-dependency-landing") { return Route::Recover(rest); }
    if same_text(cmd, "checkout-dependency-landing") {
        if args.len() == 1 { return Route::Checkout(None); }
        let flag = args[1].as_str();
        if args.len() == 3 && same_text(flag, "--python-entry") {
            return Route::Checkout(Some(&args[2]));
        }
        if same_text(flag, "--prepare") || same_text(flag, "--bind")
            || same_text(flag, "--pin") || same_text(flag, "--head") {
            return Route::Workflow(rest);
        }
    }
    if same_text(cmd, "publish-component-action") {
        if args.len() == 1 || !same_text(args[1].as_str(), "--copier-cli") {
            return Route::Pin(rest);
        }
        if args.len() < 3 { return Route::Invalid("missing Copier launcher path"); }
        if args.len() < 4 { return Route::Invalid("missing Copier terminal columns"); }
        return Route::Copier(&args[2], &args[3], &args[4..]);
    }
    if same_text(cmd, "select-dependency-landing") { return Route::Selector(rest); }
    if let Some(route) = dispatch_assets(args,
        |tail: &'a [String]| -> (r: Route<'a>) ensures r == Route::Assets(tail) { Route::Assets(tail) },
        |tail: &'a [String]| -> (r: Route<'a>) ensures r == Route::Content(tail) { Route::Content(tail) },
    ) { return route; }
    template_command(args)
}

/// Report workflow errors on stderr with status 1. Keep explicit exit
/// codes from the selected operation, including usage errors and signals.
pub fn workflow_completion(observed: Result<i32, String>) -> (out: (i32, Option<String>))
    ensures match observed {
        Ok(code) => out == (code, None::<String>),
        Err(reason) => out == (1i32, Some(reason)),
    },
{
    match observed {
        Ok(code) => (code, None),
        Err(error) => (1, Some(error)),
    }
}

/// Preserve the original writer failure and never redirect a missing or
/// unwritable workflow output to stdout.
pub fn emit_tag<'a, E, S, G>(line: &'a str, github: bool, stdout: S, append: G)
    -> (out: Result<(), E>)
    where S: FnOnce(&'a str) -> Result<(), E>,
          G: FnOnce(&'static str, &'a str) -> Result<(), E>,
    requires
        !github ==> stdout.requires((line,)),
        github ==> append.requires(("prerelease=", line)),
    ensures
        if github { append.ensures(("prerelease=", line), out) }
        else { stdout.ensures((line,), out) },
{
    if github { append("prerelease=", line) } else { stdout(line) }
}

}
#[cfg(not(verus_keep_ghost))]
use chrono_host_release::{delivery, execution, frontend, local, recipe::Scope};
#[cfg(not(verus_keep_ghost))]
use std::{path::Path, process::ExitCode};

#[cfg(not(verus_keep_ghost))]
// verus-boundary e369d84024357def648d2256682d3c7f3c6e7ad7eb531410983cac64bc89d166 Supply OS strings, paths, parsers, streams and native handlers to script_prefix, named_command, workflow_completion, emit_tag and the template, install and recipe dispatchers.
fn run() -> Result<i32, String> {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    if let [command, mode, rest @ ..] = arguments.as_slice() {
        if script_prefix(command.to_str(), mode.to_str()) {
            return chrono_host_release::verified_recipe::template_build::host::run_script(rest);
        }
    }
    let args = arguments
        .into_iter()
        .map(|s| {
            s.into_string()
                .map_err(|_| "non UTF-8 release argument".to_owned())
        })
        .collect::<Result<Vec<_>, _>>()?;
    use chrono_host_release::verified_recipe::compatible_update;
    if compatible_update::invoked(&args) {
        let (code, diagnostic) = compatible_update::command_result(compatible_update::host::run());
        if let Some(error) = diagnostic {
            eprintln!("{error}");
        }
        return Ok(code);
    }
    use chrono_host_release::publication::content;
    use chrono_host_release::verified_recipe::{
        component_cli, component_pin, roadmap, template_build, template_plan, template_publish,
    };
    let report = |result| {
        let (code, diagnostic) = workflow_completion(result);
        if let Some(error) = diagnostic {
            eprintln!("{error}");
        }
        Ok(code)
    };
    let finish = |adapter: Adapter<'_>, result| match adapter {
        Adapter::Native => {
            result?;
            Ok(0)
        }
        Adapter::Copier => Ok(component_cli::host::finish(result)),
        Adapter::Diagnostic(file) => {
            component_cli::host::finish_diagnostic(result, Path::new(file))
        }
    };
    let language = || roadmap_english(std::env::var("CHRONO_ROADMAP_LANGUAGE").ok().as_deref());
    match named_command(&args) {
        Route::Recover(rest) => return report(template_plan::host::run_recovery(rest)),
        Route::Checkout(script) => {
            return report(template_plan::host::run_checkout(
                script.map(String::as_str),
            ));
        }
        Route::Workflow(rest) => return report(template_plan::host::run_workflow_git(rest)),
        Route::Selector(rest) => {
            return report(template_plan::host::run_selector(rest).map(|()| 0));
        }
        Route::Copier(launcher, columns, rest) => {
            let columns = columns
                .parse::<usize>()
                .map_err(|_| "missing Copier terminal columns")?;
            return Ok(component_cli::host::run(Path::new(launcher), columns, rest));
        }
        Route::Pin(rest) => {
            println!("{}", component_pin::host::run(rest)?);
            return Ok(0);
        }
        Route::Assets(request) => return report(template_build::host::run_publish_assets(request)),
        Route::Content(request) => {
            println!("{}", content::run(request)?);
            return Ok(0);
        }
        Route::SelfRelease(cmd) => return report(template_build::host::run_self_release(cmd)),
        Route::Build(cmd) => return Ok(template_build::host::run(cmd)),
        Route::Plan(adapter) => return finish(adapter, template_plan::host::run()),
        Route::Publish(adapter) => {
            let result = match adapter {
                Adapter::Native => template_publish::host::run(),
                _ => template_publish::host::run_mode(true),
            };
            return finish(adapter, result);
        }
        Route::Qualify(step) => return report(content::run_qualification(step)),
        Route::Document(rest) => {
            chrono_host_release::verified_recipe::release_document::run(
                rest,
                std::io::stdout().lock(),
            )?;
            return Ok(0);
        }
        Route::History(rest) => {
            chrono_host_release::verified_recipe::source_history::run(
                rest,
                &mut std::io::stdout().lock(),
            )?;
            return Ok(0);
        }
        Route::Stage(rest) => {
            println!("{}", content::run_stage_asset(rest)?);
            return Ok(0);
        }
        Route::Readback(rest) => {
            let digest = chrono_host_release::publication::verify_release_readback(
                rest,
                std::io::stdin().lock(),
            )?;
            println!("{digest}");
            return Ok(0);
        }
        Route::Cleanup(rest) => {
            content::run_cleanup(rest)?;
            return Ok(0);
        }
        Route::Update(rest) => return report(content::run_update_page(rest)),
        Route::Match => {
            let names =
                chrono_host_release::publication::match_release_assets(std::io::stdin().lock())?;
            serde_json::to_writer(std::io::stdout().lock(), &names)
                .map_err(|err| err.to_string())?;
            println!();
            return Ok(0);
        }
        Route::Tag(tag, requested, github_output) => {
            use chrono_host_release::identity::{admitted_tag_branch, pushed_tag_output};
            use std::io::Write;
            let branch = admitted_tag_branch(tag, |args| {
                let output = std::process::Command::new("git")
                    .args(args)
                    .stderr(std::process::Stdio::inherit())
                    .output()
                    .map_err(|e| e.to_string())?;
                Ok((
                    output.status.code().unwrap_or(-1),
                    String::from_utf8(output.stdout).map_err(|e| e.to_string())?,
                ))
            })?;
            let line = pushed_tag_output(&branch, requested);
            emit_tag(
                line,
                github_output,
                |line| {
                    std::io::stdout()
                        .lock()
                        .write_all(line.as_bytes())
                        .map_err(|e| e.to_string())
                },
                |key, line| {
                    let path = std::env::var_os("GITHUB_OUTPUT").ok_or("missing GITHUB_OUTPUT")?;
                    let mut file = std::fs::OpenOptions::new()
                        .append(true)
                        .open(path)
                        .map_err(|e| e.to_string())?;
                    write!(file, "{key}{line}").map_err(|e| e.to_string())
                },
            )?;
            return Ok(0);
        }
        Route::Client => {
            return roadmap::client::run(
                std::io::stdin().lock(),
                std::io::stdout().lock(),
                language(),
            );
        }
        Route::Sync(repo, plan, tag) => {
            roadmap::run_reconcile(repo, Path::new(plan), Some(tag), language())?;
            return Ok(0);
        }
        Route::Issue(repo, run) => {
            let commands = &mut content::roadmap_commands()?;
            roadmap::sync_release_issue(
                commands,
                repo,
                run.parse().map_err(|_| "invalid workflow run ID")?,
                language(),
            )?;
            return Ok(0);
        }
        Route::Roadmap => return roadmap::run(std::io::stdin().lock(), std::io::stdout().lock()),
        Route::Invalid(reason) => return Err(reason.into()),
        Route::Other => {}
    }
    use chrono_host_release::template_run;
    if let Some(result) = dispatch_template(
        &args,
        |check| {
            let input = std::io::stdin().lock();
            match check {
                Validation::Run => template_run::check(input),
                Validation::Acceptance => template_run::acceptance(input),
                Validation::Release => template_run::release(input),
            }
        },
        |query| {
            let input = std::io::stdin().lock();
            match query {
                Query::Promotion => template_run::promotion(input),
                Query::Origins => template_run::binary_origins(input),
                Query::Latest => template_run::latest_stable(input).map(serde_json::Value::from),
                Query::Next => template_run::next_version(input).map(serde_json::Value::String),
                Query::Pin => template_run::consumer_pin(input),
                Query::Publication => template_run::publication(input),
            }
        },
        |value| {
            println!("{value}");
            Ok(())
        },
    ) {
        return result;
    }
    if let Some(result) = dispatch_install(
        &args,
        || {
            write_resolved(
                template_run::resolve_install(std::io::stdin().lock()),
                |release| {
                    println!("{release}");
                    Ok(())
                },
            )
        },
        |headers| {
            use std::io::Write;
            let raw = std::fs::read_to_string(headers).map_err(|e| format!("{headers}: {e}"))?;
            write_resolved(
                release_page_output(template_run::release_page_state(&raw)),
                |output| {
                    writeln!(std::io::stdout().lock(), "{output}")
                        .map_err(|error| format!("failed printing to stdout: {error}"))
                },
            )
        },
        |repo, directory| {
            template_run::download_install_pages(
                repo,
                Path::new(directory),
                || {
                    template_run::install_page_token(
                        |key| std::env::var_os(key),
                        |mut cmd| cmd.output(),
                    )
                },
                template_run::run_page_curl,
            )
        },
        |binary, repo, selector, linux, macos, pages, fresh| {
            let tool = template_run::render_install_tool(
                binary, repo, selector, linux, macos, pages, fresh,
            );
            write_resolved(tool, |text| {
                print!("{text}");
                Ok(())
            })
        },
    ) {
        return result;
    }
    dispatch_recipe(&args, |root, output, mode| {
            let root = Path::new(root);
            let output = Path::new(output);
            let env = std::env::vars_os().collect();
            match mode {
                RecipeMode::Local => local::run(root, output, env),
                RecipeMode::Unit(id) => execution::scoped(root, output, Scope::Unit(id), env),
                RecipeMode::Collect => execution::scoped(root, output, Scope::Collect, env),
                RecipeMode::Export => frontend::export(root, output, &env).map(|()| 0),
                RecipeMode::Deliver(config) => delivery::run(root, output, config, &env),
                RecipeMode::Install(config, native) => {
                    delivery::install(root, output, config, native, &env)
                }
                RecipeMode::Plan(config, request) => {
                    chrono_host_release::recipe::preview::write_plan(
                        root, output, config, request, &env,
                    )
                    .map(|()| 0)
                }
                RecipeMode::Select(config, collection) => {
                    delivery::select_preview(root, output, config, collection, &env)
                }
            }
        })
        .unwrap_or_else(|| Err("usage: chrono-host-release ROOT ABSENT_OUTPUT [--unit ID | --collect | --export-frontend | --deliver CONFIG | --install CONFIG NATIVE | --plan-preview CONFIG REQUEST | --select-preview CONFIG COLLECTION]\n       chrono-host-release check-pushed-tag TAG [--prerelease] | roadmap-v1 | template-run-v1 | template-acceptance-v1 | template-next-version-v1 | template-promotion-v1 | template-release-v1 | template-consumer-pin-v1\nSee README.md (English) or README.zh-CN.md (简体中文) for commands and recovery.".into()))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f0a3303021c5e073b1a55823ac559b6ee7265db0d3945f1fd96eaf55c08f8785 Write the diagnostic and return the process status selected by cli_completion.
fn main() -> ExitCode {
    let (code, diagnostic) = cli_completion(run());
    if let Some(error) = diagnostic {
        eprintln!("{error}");
    }
    ExitCode::from(code)
}

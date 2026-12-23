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
}
#[cfg(not(verus_keep_ghost))]
use chrono_host_release::{delivery, execution, frontend, local, recipe::Scope};
#[cfg(not(verus_keep_ghost))]
use std::{path::Path, process::ExitCode};

#[cfg(not(verus_keep_ghost))]
// verus-boundary af704f52a983081399fe26822e288b0761e29d79486a091e5354928788d74b2f Connect typed template and recipe modes to native handlers and streams, and retain process argument routing for other commands.
fn run() -> Result<i32, String> {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    if let [command, mode, rest @ ..] = arguments.as_slice() {
        if command == "build-template-binary" && mode == "--script" {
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
    use chrono_host_release::verified_recipe::template_plan::host::{run_checkout, run_recovery};
    let landing = match args.as_slice() {
        [cmd, rest @ ..] if cmd == "recover-dependency-landing" => Some(run_recovery(rest)),
        [cmd] if cmd == "checkout-dependency-landing" => Some(run_checkout(None)),
        [cmd, flag, script] if cmd == "checkout-dependency-landing" && flag == "--python-entry" => {
            Some(run_checkout(Some(script)))
        }
        [cmd, flag, ..]
            if cmd == "checkout-dependency-landing"
                && matches!(flag.as_str(), "--prepare" | "--bind" | "--pin" | "--head") =>
        {
            Some(
                chrono_host_release::verified_recipe::template_plan::host::run_workflow_git(
                    &args[1..],
                ),
            )
        }
        _ => None,
    };
    if let Some(result) = landing {
        return Ok(result.unwrap_or_else(|error| {
            eprintln!("{error}");
            1
        }));
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "publish-component-action")
    {
        if args.get(1).is_some_and(|mode| mode == "--copier-cli") {
            let launcher = args.get(2).ok_or("missing Copier launcher path")?;
            let columns = args
                .get(3)
                .and_then(|value| value.parse::<usize>().ok())
                .ok_or("missing Copier terminal columns")?;
            return Ok(
                chrono_host_release::verified_recipe::component_cli::host::run(
                    Path::new(launcher),
                    columns,
                    &args[4..],
                ),
            );
        }
        let commit = chrono_host_release::verified_recipe::component_pin::host::run(&args[1..])?;
        println!("{commit}");
        return Ok(0);
    }
    if args
        .first()
        .is_some_and(|name| name == "select-dependency-landing")
    {
        return match chrono_host_release::verified_recipe::template_plan::host::run_selector(
            &args[1..],
        ) {
            Ok(()) => Ok(0),
            Err(error) => {
                eprintln!("{error}");
                Ok(1)
            }
        };
    }
    if let Some(result) = dispatch_assets(
        &args,
        |request| {
            Ok(
                chrono_host_release::verified_recipe::template_build::host::run_publish_assets(
                    request,
                )
                .unwrap_or_else(|message| {
                    eprintln!("{message}");
                    1
                }),
            )
        },
        |request| {
            println!(
                "{}",
                chrono_host_release::publication::content::run(request)?
            );
            Ok(0)
        },
    ) {
        return result;
    }
    if let [command] = args.as_slice() {
        if matches!(
            command.as_str(),
            "stage-self-release" | "publish-self-release"
        ) {
            return Ok(
                chrono_host_release::verified_recipe::template_build::host::run_self_release(
                    command,
                )
                .unwrap_or_else(|message| {
                    eprintln!("{message}");
                    1
                }),
            );
        }
        if matches!(
            command.as_str(),
            "bind-template-source" | "build-template-binary" | "record-template-artifact"
        ) {
            return Ok(chrono_host_release::verified_recipe::template_build::host::run(command));
        }
    }
    if args.len() == 3 && args[1] == "--copier-diagnostic" {
        use chrono_host_release::verified_recipe::{
            component_cli, template_plan, template_publish,
        };
        let result = match args[0].as_str() {
            "plan-template-release" => template_plan::host::run(),
            "publish-template-release" => template_publish::host::run_mode(true),
            _ => return Err("unknown Copier release command".into()),
        };
        return component_cli::host::finish_diagnostic(result, Path::new(&args[2]));
    }
    if let [command, adapter] = args.as_slice() {
        if adapter == "--copier-cli" {
            use chrono_host_release::verified_recipe::{
                component_cli, template_plan, template_publish,
            };
            match command.as_str() {
                "plan-template-release" => {
                    return Ok(component_cli::host::finish(template_plan::host::run()));
                }
                "publish-template-release" => {
                    return Ok(component_cli::host::finish(
                        template_publish::host::run_mode(true),
                    ));
                }
                _ => {}
            }
        }
    }
    if args.as_slice() == ["plan-template-release"] {
        chrono_host_release::verified_recipe::template_plan::host::run()?;
        return Ok(0);
    }
    if let [command, step] = args.as_slice() {
        if command == "qualify-publication" {
            return Ok(
                chrono_host_release::publication::content::run_qualification(step).unwrap_or_else(
                    |error| {
                        eprintln!("{error}");
                        1
                    },
                ),
            );
        }
    }
    if args.first().is_some_and(|cmd| cmd == "release-document") {
        chrono_host_release::verified_recipe::release_document::run(
            &args[1..],
            std::io::stdout().lock(),
        )?;
        return Ok(0);
    }
    if args.first().is_some_and(|cmd| cmd == "source-tag-history") {
        chrono_host_release::verified_recipe::source_history::run(
            &args[1..],
            &mut std::io::stdout().lock(),
        )?;
        return Ok(0);
    }
    if matches!(
        args.first().map(String::as_str),
        Some("stage-release-asset")
    ) {
        let row = chrono_host_release::publication::content::run_stage_asset(&args[1..])?;
        println!("{row}");
        return Ok(0);
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "verify-release-readback")
    {
        let digest = chrono_host_release::publication::verify_release_readback(
            &args[1..],
            std::io::stdin().lock(),
        )?;
        println!("{digest}");
        return Ok(0);
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "cleanup-created-assets")
    {
        chrono_host_release::publication::content::run_cleanup(&args[1..])?;
        return Ok(0);
    }
    if args.first().is_some_and(|cmd| cmd == "update-release-page") {
        let code = chrono_host_release::publication::content::run_update_page(&args[1..])
            .unwrap_or_else(|error| {
                eprintln!("{error}");
                1
            });
        return Ok(code);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "match-release-assets")
    {
        if args.len() != 1 {
            return Err("usage: chrono-host-release match-release-assets < inventory.json".into());
        }
        let names =
            chrono_host_release::publication::match_release_assets(std::io::stdin().lock())?;
        serde_json::to_writer(std::io::stdout().lock(), &names).map_err(|err| err.to_string())?;
        println!();
        return Ok(0);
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
    let github_output = matches!(args.as_slice(), [cmd, _, flag] if cmd == "check-pushed-tag" && flag == "--github-output");
    if let Some(requested) = pushed_tag_command(&args).or(github_output.then_some(true)) {
        use chrono_host_release::identity::{admitted_tag_branch, pushed_tag_output};
        use std::io::Write;
        let branch = admitted_tag_branch(&args[1], |args| {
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
        if github_output {
            let path = std::env::var_os("GITHUB_OUTPUT").ok_or("missing GITHUB_OUTPUT")?;
            let mut file = std::fs::OpenOptions::new()
                .append(true)
                .open(path)
                .map_err(|e| e.to_string())?;
            write!(file, "prerelease={line}").map_err(|e| e.to_string())?;
        } else {
            std::io::stdout()
                .lock()
                .write_all(line.as_bytes())
                .map_err(|e| e.to_string())?;
        }
        return Ok(0);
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
    match args.as_slice() {
        [cmd] if cmd == "roadmap-client-v1" => {
            chrono_host_release::verified_recipe::roadmap::client::run(std::io::stdin().lock(),std::io::stdout().lock(),roadmap_english(std::env::var("CHRONO_ROADMAP_LANGUAGE").ok().as_deref()))
        }
        [cmd, repo, plan, tag] if cmd == "sync-roadmap" => {
            let english = roadmap_english(std::env::var("CHRONO_ROADMAP_LANGUAGE").ok().as_deref());
            chrono_host_release::verified_recipe::roadmap::run_reconcile(
                repo, Path::new(plan), Some(tag), english,
            )?;
            Ok(0)
        }
        [cmd, repo, run] if cmd == "sync-release-issue" => {
            let commands = &mut chrono_host_release::publication::content::roadmap_commands()?;
            chrono_host_release::verified_recipe::roadmap::sync_release_issue(
                commands, repo, run.parse().map_err(|_| "invalid workflow run ID")?,
                roadmap_english(std::env::var("CHRONO_ROADMAP_LANGUAGE").ok().as_deref()),
            )?;
            Ok(0)
        }
        [command] if command == "publish-template-release" => {
            chrono_host_release::verified_recipe::template_publish::host::run()?;
            Ok(0)
        },
        [command] if command == "roadmap-v1" => chrono_host_release::verified_recipe::roadmap::run(std::io::stdin().lock(), std::io::stdout().lock()),
        _ => dispatch_recipe(&args, |root, output, mode| {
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
        .unwrap_or_else(|| Err("usage: chrono-host-release ROOT ABSENT_OUTPUT [--unit ID | --collect | --export-frontend | --deliver CONFIG | --install CONFIG NATIVE | --plan-preview CONFIG REQUEST | --select-preview CONFIG COLLECTION]\n       chrono-host-release check-pushed-tag TAG [--prerelease] | roadmap-v1 | template-run-v1 | template-acceptance-v1 | template-next-version-v1 | template-promotion-v1 | template-release-v1 | template-consumer-pin-v1\nSee README.md (English) or README.zh-CN.md (简体中文) for commands and recovery.".into())),
    }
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

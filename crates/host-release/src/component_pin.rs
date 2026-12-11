//! Select and publish the fixed recipe and installation Action as one Git tree.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn source_commit(bytes: &[u8]) -> (accepted: bool)
    ensures accepted == (bytes.len() == 40 && super::delivery::lower_hex(bytes@)),
{
    bytes.len() == 40 && super::delivery::hex_content(bytes).is_some()
}

pub fn workflow_source(push: bool, same_revision: bool) -> (accepted: bool)
    ensures accepted == (!push || same_revision),
{ !push || same_revision }

#[derive(PartialEq, Eq, Debug)]
pub enum Update { Retain, ChangedComponentSet, CompareAction, Publish }

pub fn select_update(same_version: bool, refresh: bool, same_commands: bool, same_assets: bool)
    -> (decision: Update)
    ensures
        (decision is Retain) == (same_version && !refresh),
        (decision is ChangedComponentSet) == (same_version && refresh && !same_commands),
        (decision is CompareAction) == (same_version && refresh && same_commands && same_assets),
        (decision is Publish) == (!same_version || (refresh && same_commands && !same_assets)),
{
    if !same_version { Update::Publish }
    else if !refresh { Update::Retain }
    else if !same_commands { Update::ChangedComponentSet }
    else if same_assets { Update::CompareAction }
    else { Update::Publish }
}

#[derive(PartialEq, Eq, Debug)]
pub enum PlatformStatus { Missing, Changed, Accept }

pub fn platform_status(available: bool, same_version: bool, same_release_bytes: bool) -> (s: PlatformStatus)
    ensures
        (s is Missing) == !available,
        (s is Changed) == (available && same_version && !same_release_bytes),
        (s is Accept) == (available && (!same_version || same_release_bytes)),
{
    if !available { PlatformStatus::Missing }
    else if same_version && !same_release_bytes { PlatformStatus::Changed }
    else { PlatformStatus::Accept }
}
}

#[cfg(not(verus_keep_ghost))]
pub mod host {
    use super::{PlatformStatus, Update, platform_status, select_update};
    use crate::publication::{Commands, api, read_api};
    use crate::verified_recipe::{delivery, version_order};
    use base64::{Engine, engine::general_purpose::STANDARD};
    use serde_json::{Value, json};
    use std::{collections::BTreeMap, path::PathBuf};

    const BRANCH: &str = "component-actions/stable";
    const PLATFORMS: [(&str, &str); 3] = [
        ("linux-x64", "linux-x86_64"),
        ("macos-arm64", "macos-aarch64"),
        ("linux-arm64", "linux-aarch64"),
    ];

    pub struct Request {
        pub repository: String,
        pub source: String,
        pub tag: String,
        pub binary: Option<String>,
        pub companion: Option<String>,
        pub action_template: PathBuf,
        pub refresh: bool,
    }

    fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str, String> {
        row[key].as_str().ok_or_else(|| format!("missing {key}"))
    }

    fn version(value: &str) -> Result<[&[u8]; 3], String> {
        let parts: Vec<_> = value.split('.').collect();
        if !delivery::version_numbers(&parts) {
            return Err("expected an exact stable release version".into());
        }
        Ok([
            parts[0].as_bytes(),
            parts[1].as_bytes(),
            parts[2].as_bytes(),
        ])
    }

    fn component(name: &str) -> bool {
        name.strip_prefix("chrono-").is_some_and(|rest| {
            rest.split('-').all(|part| {
                !part.is_empty()
                    && part
                        .bytes()
                        .all(|ch| ch.is_ascii_lowercase() || ch.is_ascii_digit())
            })
        })
    }

    fn contents(
        commands: &mut impl Commands,
        base: &str,
        path: &str,
        at: &str,
    ) -> Result<String, String> {
        let doc = read_api(commands, format!("{base}contents/{path}?ref={at}"))?;
        decode_contents(&doc)
    }

    pub(crate) fn decode_contents(doc: &Value) -> Result<String, String> {
        let content: String = field(doc, "content")?
            .chars()
            .filter(|c| !c.is_ascii_whitespace())
            .collect();
        String::from_utf8(STANDARD.decode(content).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())
    }

    fn resolved(
        repo: &str,
        name: &str,
        tag: &str,
        release: &Value,
        arm: bool,
    ) -> Result<Value, String> {
        if release["prerelease"] != false
            || release["html_url"] != format!("https://github.com/{repo}/releases/tag/{tag}")
        {
            return Err("expected the public stable release from the component repository".into());
        }
        let select = |linux: &str| {
            let request = json!({"repository":repo,"selector":tag,"assets":{"linux-x64":format!("{name}-{linux}"),"macos-arm64":format!("{name}-macos-aarch64")},"releases":[release]});
            crate::template_run::resolve_install(request.to_string().as_bytes())
        };
        let mut chosen = select("linux-x86_64")?;
        if arm {
            chosen["platforms"]["linux-arm64"] =
                select("linux-aarch64")?["platforms"]["linux-x64"].take();
        }
        Ok(json!({"version":chosen["version"],"bin":name,"platforms":chosen["platforms"]}))
    }

    fn installed<'a>(config: &'a Value, repo: &str, name: &str) -> Result<&'a Value, String> {
        let tool = &config["tools"][format!("http:{name}")];
        if tool["bin"] != name {
            return Err("invalid component recipe".into());
        }
        let value = field(tool, "version")?;
        version(value)?;
        let rows = tool["platforms"]
            .as_object()
            .ok_or("missing component platforms")?;
        if !rows.contains_key("linux-x64") || !rows.contains_key("macos-arm64") {
            return Err("missing or unsupported platform in component recipe".into());
        }
        for (platform, row) in rows {
            let (_, suffix) = PLATFORMS
                .iter()
                .find(|(key, _)| *key == platform)
                .ok_or("missing or unsupported platform in component recipe")?;
            let url =
                format!("https://github.com/{repo}/releases/download/v{value}/{name}-{suffix}");
            if row["url"] != url
                || !field(row, "checksum")?
                    .strip_prefix("sha256:")
                    .is_some_and(delivery::valid_digest)
            {
                return Err(format!("invalid release asset or digest for {platform}"));
            }
        }
        Ok(tool)
    }

    fn render(name: &str, tool: &Value) -> Result<String, String> {
        let key = format!("tools.\"http:{name}\"");
        let mut out = format!(
            "[{key}]\nversion = \"{}\"\nbin = \"{name}\"\n[{key}.platforms]\n",
            field(tool, "version")?
        );
        for (platform, _) in PLATFORMS {
            if let Some(row) = tool["platforms"].get(platform) {
                out.push_str(&format!(
                    "{platform} = {{ url = \"{}\", checksum = \"{}\" }}\n",
                    field(row, "url")?,
                    field(row, "checksum")?
                ));
            }
        }
        Ok(out)
    }
    fn previous_recipe(
        commands: &mut impl Commands,
        request: &Request,
        parent: &str,
        base: &str,
        names: &[&str],
        target: &BTreeMap<&str, Value>,
        action: &str,
        recipe: &mut String,
    ) -> Result<bool, String> {
        let previous = contents(commands, base, "mise.toml", parent)?;
        let config: Value =
            toml::from_str(&previous).map_err(|e| format!("invalid component TOML: {e}"))?;
        let old: BTreeMap<_, _> = names
            .iter()
            .map(|&cmd| Ok((cmd, installed(&config, &request.repository, cmd)?)))
            .collect::<Result<_, String>>()?;
        let old_version = field(old[names[0]], "version")?;
        let wanted = &request.tag[1..];
        if version_order::above(version(old_version)?, version(wanted)?) {
            return Ok(true);
        }
        let same_version = old_version == wanted;
        let mut same_assets = true;
        for (&cmd, &prior) in &old {
            let new = &target[cmd];
            same_assets &= prior == new;
            let rows = prior["platforms"]
                .as_object()
                .ok_or("missing component platforms")?;
            let mut comparable = new.clone();
            comparable["platforms"]
                .as_object_mut()
                .unwrap()
                .retain(|p, _| rows.contains_key(p));
            let missing: Vec<_> = rows
                .keys()
                .filter(|p| new["platforms"].get(p).is_none())
                .cloned()
                .collect();
            match platform_status(missing.is_empty(), same_version, prior == &comparable) {
                PlatformStatus::Missing => {
                    return Err(format!(
                        "{cmd}: release is missing published platform {}",
                        missing.join(", ")
                    ));
                }
                PlatformStatus::Changed => {
                    return Err(format!(
                        "{cmd}: published digests changed for an existing version"
                    ));
                }
                PlatformStatus::Accept => {}
            }
        }
        let same_commands = config["tools"]
            .as_object()
            .is_some_and(|tools| tools.len() == names.len());
        match select_update(same_version, request.refresh, same_commands, same_assets) {
            Update::Retain => Ok(true),
            Update::ChangedComponentSet => {
                Err("published component set changed for an existing version".into())
            }
            Update::CompareAction => {
                if contents(commands, base, "action.yml", parent)? == action {
                    return Ok(true);
                }
                *recipe = previous;
                Ok(false)
            }
            Update::Publish => Ok(false),
        }
    }

    pub fn publish(commands: &mut impl Commands, request: &Request) -> Result<String, String> {
        let repo = request.repository.as_str();
        let tag = request.tag.as_str();
        let sha = request.source.as_str();
        if !repo.split_once('/').is_some_and(|(a, b)| {
            [a, b].into_iter().all(|p| {
                !p.is_empty()
                    && p.chars()
                        .all(|c| c.is_alphanumeric() || matches!(c, '.' | '-' | '_'))
            })
        }) || !super::source_commit(sha.as_bytes())
        {
            return Err("expected a fixed repository and source commit".into());
        }
        version(
            tag.strip_prefix('v')
                .ok_or("expected an exact stable release tag")?,
        )?;
        let base = format!("repos/{repo}/");
        let tagged = read_api(commands, format!("{base}git/ref/tags/{tag}"))?;
        if tagged["object"]["sha"] != sha || tagged["object"]["type"] != "commit" {
            return Err("release tag does not point to the requested source".into());
        }
        let name = match &request.binary {
            Some(name) => name.clone(),
            None => {
                let text = contents(commands, &base, ".chrono-harness/release.json", sha)?;
                let plan = crate::codec::json(text.as_bytes())?;
                if plan["kind"] != "binary" {
                    return Err("expected a binary release configuration".into());
                }
                field(&plan, "binary")?.to_owned()
            }
        };
        let mut names = vec![name.as_str()];
        if let Some(other) = request.companion.as_deref() {
            names.push(other);
        }
        if names.iter().any(|s| !component(s)) || request.companion.as_ref() == Some(&name) {
            return Err("invalid registered component command".into());
        }
        let release = read_api(commands, format!("{base}releases/tags/{tag}"))?;
        if release["draft"] != false || release["tag_name"] != tag {
            return Err("expected the public release for the exact tag".into());
        }
        let assets = release["assets"]
            .as_array()
            .ok_or("missing release assets array")?;
        let arm = names.iter().all(|n| {
            assets
                .iter()
                .any(|a| a["name"] == format!("{n}-linux-aarch64"))
        });
        let mut target = BTreeMap::new();
        let mut rendered = Vec::new();
        for &cmd in &names {
            let tool = resolved(repo, cmd, tag, &release, arm)?;
            rendered.push(render(cmd, &tool)?);
            target.insert(cmd, tool);
        }
        let mut recipe = rendered.join("\n");
        let action = std::fs::read_to_string(&request.action_template)
            .map_err(|e| e.to_string())?
            .replace("COMPONENT_NAME", &name);
        let current = api(
            commands,
            "GET",
            format!("{base}git/ref/heads/{BRANCH}"),
            None,
            true,
        )?;
        let parent = current
            .as_ref()
            .map(|c| field(&c["object"], "sha"))
            .transpose()?;
        if let Some(parent) = parent {
            if previous_recipe(
                commands,
                request,
                parent,
                &base,
                &names,
                &target,
                &action,
                &mut recipe,
            )? {
                return Ok(parent.to_owned());
            }
        }
        let send = |commands: &mut _, method: &str, path: &str, data: Value| {
            api(commands, method, format!("{base}{path}"), Some(data), false)?
                .ok_or_else(|| "missing GitHub result".to_string())
        };
        let tree = send(
            commands,
            "POST",
            "git/trees",
            json!({"tree":[
            {"path":"mise.toml","mode":"100644","type":"blob","content":recipe},
            {"path":"action.yml","mode":"100644","type":"blob","content":action}]}),
        )?;
        let parents: Vec<_> = parent.into_iter().collect();
        let commit = send(
            commands,
            "POST",
            "git/commits",
            json!({"message":format!("Pin {name} {tag}"),"tree":field(&tree,"sha")?,"parents":parents}),
        )?;
        let oid = field(&commit, "sha")?;
        if parent.is_some() {
            send(
                commands,
                "PATCH",
                &format!("git/refs/heads/{BRANCH}"),
                json!({"sha":oid,"force":false}),
            )?;
        } else {
            send(
                commands,
                "POST",
                "git/refs",
                json!({"sha":oid,"ref":format!("refs/heads/{BRANCH}")}),
            )?;
        }
        Ok(oid.to_owned())
    }

    /// The reusable workflow resolves a stable ref and, for tag pushes, binds it to
    /// the triggering commit before publication. The publisher re-reads the ref.
    pub fn workflow_request(
        commands: &mut impl Commands,
        env: &BTreeMap<String, String>,
        action_template: PathBuf,
        refresh_on_dispatch: bool,
    ) -> Result<Request, String> {
        let read = |key: &str| {
            env.get(key)
                .map(String::as_str)
                .ok_or_else(|| format!("missing {key}"))
        };
        let repository = read("GITHUB_REPOSITORY")?;
        let tag = read("TAG")?;
        version(
            tag.strip_prefix('v')
                .ok_or("expected an exact stable release tag")?,
        )?;
        let event = read("GITHUB_EVENT_NAME")?;
        let tagged = read_api(commands, format!("repos/{repository}/git/ref/tags/{tag}"))?;
        let source = field(&tagged["object"], "sha")?;
        if !super::workflow_source(
            event == "push",
            env.get("GITHUB_SHA").is_some_and(|s| s == source),
        ) {
            return Err("release tag differs from the push source".into());
        }
        let binary = read("BINARY")?;
        Ok(Request {
            repository: repository.into(),
            source: source.into(),
            tag: tag.into(),
            binary: Some(binary.into()),
            companion: env.get("COMPANION").filter(|s| !s.is_empty()).cloned(),
            action_template,
            refresh: refresh_on_dispatch && event == "workflow_dispatch",
        })
    }

    pub fn run(args: &[String]) -> Result<String, String> {
        if args.first().map(String::as_str) == Some("--workflow") {
            let (path, refresh) = match args {
                [_, path] => (path, false),
                [_, path, option] if option == "--refresh-on-dispatch" => (path, true),
                _ => {
                    return Err(
                        "expected --workflow ACTION_TEMPLATE [--refresh-on-dispatch]".into(),
                    );
                }
            };
            let mut commands = crate::publication::content::component_commands()?;
            let env = [
                "GITHUB_REPOSITORY",
                "GITHUB_SHA",
                "GITHUB_EVENT_NAME",
                "TAG",
                "BINARY",
                "COMPANION",
            ]
            .into_iter()
            .filter_map(|key| std::env::var(key).ok().map(|v| (key.to_string(), v)))
            .collect();
            let request = workflow_request(&mut commands, &env, PathBuf::from(path), refresh)?;
            return publish(&mut commands, &request);
        }
        let mut options = BTreeMap::new();
        let mut refresh = false;
        let mut tokens = args.iter();
        while let Some(flag) = tokens.next() {
            if flag == "--refresh-action" && !refresh {
                refresh = true;
                continue;
            }
            if !matches!(
                flag.as_str(),
                "--repository"
                    | "--source-sha"
                    | "--tag"
                    | "--binary"
                    | "--companion"
                    | "--action-template"
            ) {
                return Err(format!("unexpected component publisher argument: {flag}"));
            }
            let value = tokens
                .next()
                .ok_or_else(|| format!("expected value for {flag}"))?;
            if options.insert(flag.as_str(), value.as_str()).is_some() {
                return Err(format!("duplicate option: {flag}"));
            }
        }
        let required = |key| {
            options
                .get(key)
                .copied()
                .ok_or_else(|| format!("missing {key}"))
        };
        let request = Request {
            repository: required("--repository")?.into(),
            source: required("--source-sha")?.into(),
            tag: required("--tag")?.into(),
            binary: options.get("--binary").map(|s| s.to_string()),
            companion: options.get("--companion").map(|s| s.to_string()),
            action_template: PathBuf::from(required("--action-template")?),
            refresh,
        };
        publish(
            &mut crate::publication::content::component_commands()?,
            &request,
        )
    }
}

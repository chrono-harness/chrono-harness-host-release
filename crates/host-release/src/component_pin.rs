//! Select and publish the fixed recipe and installation Action as one Git tree.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn component_commands(valid_names: bool, duplicate: bool) -> (ok: bool)
    ensures ok == (valid_names && !duplicate),
{ valid_names && !duplicate }

pub fn required_platforms(linux: bool, macos: bool) -> (ok: bool)
    ensures ok == (linux && macos),
{ linux && macos }

pub fn asset_binding(url: bool, checksum: bool) -> (ok: bool)
    ensures ok == (url && checksum),
{ url && checksum }

pub fn component_release(draft: bool, tagged: bool) -> (ok: bool)
    ensures ok == (!draft && tagged),
{ !draft && tagged }

pub(crate) open spec fn part_byte(bytes: Seq<u8>, i:int) -> bool
    recommends 7 <= i < bytes.len(),
{
    let b = bytes[i];
    97 <= b <= 122 || 48 <= b <= 57 || (b == 45 && i > 7 && i + 1 < bytes.len() && bytes[i-1] != 45)
}

pub(crate) fn component(bytes: &[u8]) -> (ok: bool)
    ensures ok == (bytes@.len() > 7 && bytes@.take(7) == seq![99u8,104,114,111,110,111,45]
        && forall|i:int| 7 <= i < bytes@.len() ==> part_byte(bytes@, i)),
{
    let prefix = [99u8,104,114,111,110,111,45];
    if bytes.len() <= 7 { return false; }
    if &bytes[..7] != prefix.as_slice() { return false; }
    let mut i = 7;
    while i < bytes.len()
        invariant
            7 <= i <= bytes.len(),
            bytes.len() > 7, bytes@.take(7) == seq![99u8,104,114,111,110,111,45],
            forall|j:int| 7 <= j < i ==> part_byte(bytes@, j),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if !((b >= 97 && b <= 122) || (b >= 48 && b <= 57)
            || (b == 45 && i > 7 && i+1 < bytes.len() && bytes[i-1] != 45)) {
            assert(!part_byte(bytes@, i as int));
            return false;
        }
        i+=1;
    }
    true
}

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
    use crate::publication::{Commands, api, peel_tag, read_api};
    use crate::verified_recipe::component_cli::host::{Failure, json_input, utf8};
    use crate::verified_recipe::{delivery, version_order};
    use base64::{
        Engine, alphabet,
        engine::general_purpose::{GeneralPurpose, NO_PAD},
    };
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

    /// Keep the native workflow and the public Copier command on the same publication decisions.
    pub trait ComponentApi {
        fn request(
            &mut self,
            method: &str,
            endpoint: String,
            body: Option<Value>,
            optional: bool,
        ) -> Result<Option<Value>, Failure>;

        // verus-boundary defe27125590dce2ff850d53246e5d92a9a848f40d8fb0e4f2b3423f3edbbeba Extract a required pin field from the decoded request.
        fn required(
            &mut self,
            method: &str,
            endpoint: String,
            body: Option<Value>,
        ) -> Result<Value, Failure> {
            self.request(method, endpoint, body, false)?
                .ok_or_else(|| Failure::runtime("missing GitHub result"))
        }
    }

    struct NativeApi<'a, C>(&'a mut C);
    impl<C: Commands> ComponentApi for NativeApi<'_, C> {
        // verus-boundary ed41cb3ff0a6336e3cfc49e90630854d6a9cdd32f30c881c3d97a44ab909501e Read GitHub contents and decode the source document.
        fn request(
            &mut self,
            method: &str,
            endpoint: String,
            body: Option<Value>,
            optional: bool,
        ) -> Result<Option<Value>, Failure> {
            api(self.0, method, endpoint, body, optional).map_err(Failure::runtime)
        }
    }

    // verus-boundary c80b70e2e88f90e34d68fef925901e4401439df795a21b42350fd46f39163893 Extract a required pin field from the decoded request.
    fn item<'a>(row: &'a Value, key: &str) -> Result<&'a Value, Failure> {
        row.get(key).ok_or_else(|| Failure::key(key))
    }

    // verus-boundary b716884e9a0afb162445cba9560f98a315b18b451e20e2d2dc99f6ee6319e130 Extract a required pin field from the decoded request.
    fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str, Failure> {
        item(row, key)?
            .as_str()
            .ok_or_else(|| Failure::typed("TypeError", format!("{key} must be a string")))
    }

    // verus-boundary 39b7fc783d60d0965d3d18fbe0197ded29a75a6ee06892192df501153108561d Decode the component version and rendered action reference.
    fn version(value: &str) -> Result<[&[u8]; 3], Failure> {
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

    use super::component;

    // verus-boundary d8e9cb69302a1880d260afa745679d83b1f2ea49ede292dc35daaf7e0ee15019 Read GitHub contents and decode the source document.
    fn contents(
        commands: &mut impl ComponentApi,
        base: &str,
        path: &str,
        at: &str,
    ) -> Result<String, Failure> {
        let doc = commands.required("GET", format!("{base}contents/{path}?ref={at}"), None)?;
        decode(&doc)
    }

    // verus-boundary 7b614f3575dd99b500b767c951b800564c213f49f0e53d6e0a0383fb90650942 Read GitHub contents and decode the source document.
    pub(crate) fn decode_contents(doc: &Value) -> Result<String, String> {
        decode(doc).map_err(|err| err.native())
    }

    // verus-boundary 70340923d38cce57da074aa4491e2817e262e9662e44ad0315ff8b5ae103474a Read GitHub contents and decode the source document.
    pub(crate) fn decode(doc: &Value) -> Result<String, Failure> {
        let content = field(doc, "content")?;
        if !content.is_ascii() {
            return Err("string argument should contain only ASCII characters".into());
        }
        // Non-strict b64decode ignores unrelated ASCII and stops at a complete padded quartet.
        let mut digits = Vec::new();
        let mut padding = 0;
        for byte in content.bytes() {
            if byte.is_ascii_alphanumeric() || matches!(byte, b'+' | b'/') {
                padding = 0;
                digits.push(byte);
            } else if byte == b'=' && digits.len() % 4 >= 2 {
                padding += 1;
                if digits.len() % 4 + padding == 4 {
                    break;
                }
            }
        }
        let len = digits.len();
        match len % 4 {
            1 => {
                return Err(Failure::typed(
                    "binascii.Error",
                    format!(
                        "Invalid base64-encoded string: number of data characters ({len}) cannot be 1 more than a multiple of 4"
                    ),
                ));
            }
            2 | 3 if padding + len % 4 < 4 => {
                return Err(Failure::typed("binascii.Error", "Incorrect padding"));
            }
            _ => {}
        }
        let decoder = GeneralPurpose::new(
            &alphabet::STANDARD,
            NO_PAD.with_decode_allow_trailing_bits(true),
        );
        let bytes = decoder
            .decode(&digits)
            .map_err(|e| Failure::typed("binascii.Error", e.to_string()))?;
        Ok(utf8(&bytes)?.to_owned())
    }

    // verus-boundary 666dbb9cea407b687fc4ee7e26139239ae9bb9c20ff00fb72cca291b1a236e4f Decode the component version and rendered action reference.
    fn resolved(
        repo: &str,
        name: &str,
        tag: &str,
        release: &Value,
        arm: bool,
    ) -> Result<Value, Failure> {
        if item(release, "prerelease")? != false
            || item(release, "html_url")?
                != &format!("https://github.com/{repo}/releases/tag/{tag}")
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

    // verus-boundary e15c726688cc32f2ee13fe1d6f12bb01eecb168cb27aff1e44596dc0c364b628 Read the mise tool table and pass mandatory keys, URLs and checksums to required_platforms and asset_binding.
    fn installed<'a>(config: &'a Value, repo: &str, name: &str) -> Result<&'a Value, Failure> {
        let tool = &config["tools"][format!("http:{name}")];
        if tool["bin"] != name {
            return Err("invalid component recipe".into());
        }
        let value = field(tool, "version")?;
        version(value)?;
        let rows = item(tool, "platforms")?
            .as_object()
            .ok_or("missing component platforms")?;
        if !super::required_platforms(
            rows.contains_key("linux-x64"),
            rows.contains_key("macos-arm64"),
        ) {
            return Err("missing or unsupported platform in component recipe".into());
        }
        for (platform, row) in rows {
            let (_, suffix) = PLATFORMS
                .iter()
                .find(|(key, _)| *key == platform)
                .ok_or("missing or unsupported platform in component recipe")?;
            let url =
                format!("https://github.com/{repo}/releases/download/v{value}/{name}-{suffix}");
            if !super::asset_binding(
                row["url"] == url,
                row["checksum"]
                    .as_str()
                    .unwrap_or("")
                    .strip_prefix("sha256:")
                    .is_some_and(delivery::valid_digest),
            ) {
                return Err(format!("invalid release asset or digest for {platform}").into());
            }
        }
        Ok(tool)
    }

    // verus-boundary c79633efeb48135bb91832b12b9989d86d94c4fae2f565b2b5a45ec534a4752d Serialize the component pin into its workflow or recipe representation.
    fn render(name: &str, tool: &Value) -> Result<String, Failure> {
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
    // verus-boundary 2a5211b787b1981842e1794b7a850690d2465feb364cf3c694597873d342335c Fetch the installed recipe and original action for version_order, platform_status and select_update.
    fn previous_recipe(
        commands: &mut impl ComponentApi,
        request: &Request,
        parent: &str,
        base: &str,
        names: &[&str],
        target: &BTreeMap<&str, Value>,
        action: &str,
        recipe: &mut String,
    ) -> Result<bool, Failure> {
        let previous = contents(commands, base, "mise.toml", parent)?;
        let config: Value = toml::from_str(&previous)
            .map_err(|e| Failure::typed("tomllib.TOMLDecodeError", e.to_string()))?;
        let old: BTreeMap<_, _> = names
            .iter()
            .map(|&cmd| Ok((cmd, installed(&config, &request.repository, cmd)?)))
            .collect::<Result<_, Failure>>()?;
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
                    )
                    .into());
                }
                PlatformStatus::Changed => {
                    return Err(format!(
                        "{cmd}: published digests changed for an existing version"
                    )
                    .into());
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

    // verus-boundary 0cd8bdbd77c8da4651f24982da3616aef401134dfd9ddd7a2d067659661fdba8 Adapt the CLI publication arguments to the component client.
    pub fn publish(commands: &mut impl Commands, request: &Request) -> Result<String, String> {
        publish_component(&mut NativeApi(commands), request).map_err(|error| error.native())
    }

    // verus-boundary 0e642e0274dfeb697843f8042d3362d55e09521be82f8e2dea27e8f8f5c36175 Fetch GitHub refs, release rows and recipe bytes for source_commit, component_commands, component_release and select_update and submit the selected changes.
    pub fn publish_component(
        commands: &mut impl ComponentApi,
        request: &Request,
    ) -> Result<String, Failure> {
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
        let tagged = commands.required("GET", format!("{base}git/ref/tags/{tag}"), None)?;
        let reference = item(&tagged, "object")?;
        let source = peel_tag(reference, |oid| {
            commands.required("GET", format!("{base}git/tags/{oid}"), None)
        })?;
        if source != sha {
            return Err("release tag does not point to the requested source".into());
        }
        let name = match &request.binary {
            Some(name) => name.clone(),
            None => {
                let text = contents(commands, &base, ".chrono-harness/release.json", sha)?;
                let plan = json_input(&text)?;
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
        if !super::component_commands(
            names.iter().all(|s| component(s.as_bytes())),
            request.companion.as_ref() == Some(&name),
        ) {
            return Err("invalid registered component command".into());
        }
        let release = commands.required("GET", format!("{base}releases/tags/{tag}"), None)?;
        if !super::component_release(
            item(&release, "draft")? != false,
            item(&release, "tag_name")? == tag,
        ) {
            return Err("expected the public release for the exact tag".into());
        }
        let assets = release
            .get("assets")
            .map(|value| {
                value
                    .as_array()
                    .ok_or_else(|| Failure::typed("TypeError", "release assets must be iterable"))
            })
            .transpose()?;
        let asset_names = assets
            .into_iter()
            .flatten()
            .map(|row| field(row, "name"))
            .collect::<Result<std::collections::BTreeSet<_>, _>>()?;
        let arm = names
            .iter()
            .all(|n| asset_names.contains(format!("{n}-linux-aarch64").as_str()));
        let mut target = BTreeMap::new();
        let mut rendered = Vec::new();
        for &cmd in &names {
            let tool = resolved(repo, cmd, tag, &release, arm)?;
            rendered.push(render(cmd, &tool)?);
            target.insert(cmd, tool);
        }
        let mut recipe = rendered.join("\n");
        let action_bytes = std::fs::read(&request.action_template)
            .map_err(|e| Failure::io(e, &request.action_template))?;
        let action = utf8(&action_bytes)?
            .replace("\r\n", "\n")
            .replace('\r', "\n")
            .replace("COMPONENT_NAME", &name);
        let current =
            commands.request("GET", format!("{base}git/ref/heads/{BRANCH}"), None, true)?;
        let parent = current
            .as_ref()
            .filter(|c| c.as_object().is_none_or(|o| !o.is_empty()))
            .map(|c| field(item(c, "object")?, "sha"))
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
        let tree = commands.required(
            "POST",
            format!("{base}git/trees"),
            Some(json!({"tree":[
            {"path":"mise.toml","mode":"100644","type":"blob","content":recipe},
            {"path":"action.yml","mode":"100644","type":"blob","content":action}]})),
        )?;
        let parents: Vec<_> = parent.into_iter().collect();
        let commit = commands.required(
            "POST",
            format!("{base}git/commits"),
            Some(json!({"message":format!("Pin {name} {tag}"),"tree":field(&tree,"sha")?,"parents":parents})),
        )?;
        let oid = field(&commit, "sha")?;
        if parent.is_some() {
            commands.required(
                "PATCH",
                format!("{base}git/refs/heads/{BRANCH}"),
                Some(json!({"sha":oid,"force":false})),
            )?;
        } else {
            commands.required(
                "POST",
                format!("{base}git/refs"),
                Some(json!({"sha":oid,"ref":format!("refs/heads/{BRANCH}")})),
            )?;
        }
        Ok(oid.to_owned())
    }

    /// The reusable workflow resolves a stable ref and, for tag pushes, binds it to
    /// the triggering commit before publication. The publisher re-reads the ref.
    // verus-boundary ef26231b8813d52e8cfb890f2fc25501124dd6fda11385004bad518f411786af Serialize the component pin into its workflow or recipe representation.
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
        )
        .map_err(Failure::native)?;
        let event = read("GITHUB_EVENT_NAME")?;
        let tagged = read_api(commands, format!("repos/{repository}/git/ref/tags/{tag}"))?;
        let source = peel_tag(&tagged["object"], |oid| {
            read_api(commands, format!("repos/{repository}/git/tags/{oid}"))
        })?;
        if !super::workflow_source(event == "push", env.get("GITHUB_SHA") == Some(&source)) {
            return Err("release tag differs from the push source".into());
        }
        let binary = read("BINARY")?;
        Ok(Request {
            repository: repository.into(),
            source,
            tag: tag.into(),
            binary: Some(binary.into()),
            companion: env.get("COMPANION").filter(|s| !s.is_empty()).cloned(),
            action_template,
            refresh: refresh_on_dispatch && event == "workflow_dispatch",
        })
    }

    // verus-boundary e6277dc96376499bf19c47cd854a9b69c03d897de8535d8a786606e9b658ea3c Translate the component CLI environment and signed event into the publication request.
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

//! Adapter for the public Copier publish_pin.py command.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[derive(Debug, PartialEq, Eq)]
pub enum OptionValue { TakeInline, TakeNext, Flag, Missing, Unexpected }

/// The legacy CLI treats a separate option as a boundary, even when a value is required.
pub fn option_value(takes_value: bool, inline: bool, following_operand: bool) -> (result: OptionValue)
    ensures
        (result is TakeInline) == (takes_value && inline),
        (result is TakeNext) == (takes_value && !inline && following_operand),
        (result is Missing) == (takes_value && !inline && !following_operand),
        (result is Flag) == (!takes_value && !inline),
        (result is Unexpected) == (!takes_value && inline),
{
    if !takes_value {
        if inline { OptionValue::Unexpected } else { OptionValue::Flag }
    } else if inline {
        OptionValue::TakeInline
    } else if following_operand {
        OptionValue::TakeNext
    } else {
        OptionValue::Missing
    }
}

}

#[cfg(not(verus_keep_ghost))]
pub mod host {
    use super::super::component_pin::host::Request;
    use super::{OptionValue, option_value};
    use std::path::Path;

    const FLAGS: [&str; 7] = [
        "--repository",
        "--source-sha",
        "--tag",
        "--binary",
        "--companion",
        "--refresh-action",
        "--help",
    ];
    const USAGE: &str = "usage: publish_pin.py [-h] --repository REPOSITORY --source-sha SOURCE_SHA\n                      --tag TAG [--binary BINARY] [--companion COMPANION]\n                      [--refresh-action]";
    const OPTIONS: &str = "Publish a fixed mise recipe in the component's own repository.\n\noptions:\n  -h, --help            show this help message and exit\n  --repository REPOSITORY\n  --source-sha SOURCE_SHA\n  --tag TAG\n  --binary BINARY       command registered by a publisher that does not use a\n                        Copier release plan\n  --companion COMPANION\n                        second command published as part of the same release\n  --refresh-action      refresh the current version's installation Action";

    enum Token<'a> {
        Operand,
        End,
        Unknown,
        Ambiguous(Vec<&'static str>),
        Option(usize, Option<&'a str>),
    }

    fn token(arg: &str) -> Token<'_> {
        if arg == "--" {
            return Token::End;
        }
        if let Some(tail) = arg.strip_prefix("-h") {
            return Token::Option(6, tail.strip_prefix('='));
        }
        if !arg.starts_with("--") {
            let negative_number = arg.strip_prefix('-').is_some_and(|number| {
                let digits = |s: &str| s.bytes().all(|b| b.is_ascii_digit());
                match number.split_once('.') {
                    Some((whole, decimal)) => {
                        digits(whole) && !decimal.is_empty() && digits(decimal)
                    }
                    None => !number.is_empty() && digits(number),
                }
            });
            return if !arg.starts_with('-') || arg == "-" || arg.contains(' ') || negative_number {
                Token::Operand
            } else {
                Token::Unknown
            };
        }
        let (name, value) = arg
            .split_once('=')
            .map_or((arg, None), |(k, v)| (k, Some(v)));
        let matches: Vec<_> = FLAGS
            .iter()
            .enumerate()
            .filter(|(_, flag)| flag.starts_with(name))
            .collect();
        match matches.as_slice() {
            [] if arg.contains(' ') => Token::Operand,
            [] => Token::Unknown,
            [(index, _)] => Token::Option(*index, value),
            _ => Token::Ambiguous(matches.iter().map(|(_, flag)| **flag).collect()),
        }
    }

    pub fn parse(path: &Path, args: &[String]) -> Result<Option<Request>, String> {
        let mut values: [Option<String>; 5] = Default::default();
        let mut refresh = false;
        let mut unexpected = Vec::new();
        let mut input = args.iter().peekable();
        while let Some(arg) = input.next() {
            let (index, inline) = match token(arg) {
                Token::End => {
                    unexpected.push(arg.as_str());
                    unexpected.extend(input.map(String::as_str));
                    break;
                }
                Token::Ambiguous(flags) => {
                    return Err(format!(
                        "ambiguous option: {arg} could match {}",
                        flags.join(", ")
                    ));
                }
                Token::Operand | Token::Unknown => {
                    unexpected.push(arg.as_str());
                    continue;
                }
                Token::Option(index, inline) => (index, inline),
            };
            let name = if index == 6 {
                "-h/--help"
            } else {
                FLAGS[index]
            };
            let operand = input
                .peek()
                .is_some_and(|next| matches!(token(next), Token::Operand));
            match option_value(index < values.len(), inline.is_some(), operand) {
                OptionValue::TakeInline => values[index] = inline.map(str::to_string),
                OptionValue::TakeNext => values[index] = input.next().cloned(),
                OptionValue::Missing => {
                    return Err(format!("argument {name}: expected one argument"));
                }
                OptionValue::Unexpected => {
                    return Err(format!(
                        "argument {name}: ignored explicit argument '{}'",
                        inline.unwrap_or_default()
                    ));
                }
                OptionValue::Flag if index == 6 => return Ok(None),
                OptionValue::Flag => refresh = true,
            }
        }
        let missing: Vec<_> = FLAGS[..3]
            .iter()
            .zip(&values)
            .filter_map(|(flag, v)| v.is_none().then_some(*flag))
            .collect();
        if !missing.is_empty() {
            return Err(format!(
                "the following arguments are required: {}",
                missing.join(", ")
            ));
        }
        if !unexpected.is_empty() {
            return Err(format!("unrecognized arguments: {}", unexpected.join(" ")));
        }
        let [repository, source, tag, binary, companion] = values;
        Ok(Some(Request {
            repository: repository.unwrap(),
            source: source.unwrap(),
            tag: tag.unwrap(),
            binary,
            companion,
            refresh,
            action_template: path.with_file_name("setup-component.yml"),
        }))
    }

    pub fn run(path: &Path, args: &[String]) -> i32 {
        match parse(path, args) {
            Ok(None) => {
                println!("{USAGE}\n\n{OPTIONS}");
                0
            }
            Err(reason) => {
                eprintln!("{USAGE}\npublish_pin.py: error: {reason}");
                2
            }
            Ok(Some(request)) => {
                let result =
                    crate::publication::content::component_commands().and_then(|mut commands| {
                        super::super::component_pin::host::publish(&mut commands, &request)
                    });
                match result {
                    Ok(commit) => {
                        println!("{commit}");
                        0
                    }
                    Err(error) => {
                        eprintln!("{error}");
                        1
                    }
                }
            }
        }
    }
}

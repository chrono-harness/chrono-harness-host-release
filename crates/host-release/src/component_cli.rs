//! Adapter for the public Copier publish_pin.py command.
use super::roadmap;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {
pub open spec fn digits(s: Seq<u8>) -> bool {
    forall|i:int| 0 <= i < s.len() ==> 48 <= #[trigger] s[i] <= 57
}

fn all_digits(s: &[u8]) -> (ok: bool)
    ensures ok == digits(s@),
{
    let mut i = 0;
    while i < s.len()
        invariant i <= s.len(), forall|j:int| 0 <= j < i ==> 48 <= #[trigger] s@[j] <= 57,
        decreases s.len() - i,
    {
        if s[i] < 48 || s[i] > 57 { return false; }
        i += 1;
    }
    true
}

/// The caller split the part after the leading minus at the first decimal point.
pub fn negative_value(whole: &[u8], fraction: Option<&[u8]>) -> (valid: bool)
    ensures valid == (digits(whole@) && match fraction {
        None => whole.len() != 0,
        Some(f) => f.len() != 0 && digits(f@),
    }),
{
    all_digits(whole) && match fraction {
        None => !whole.is_empty(),
        Some(f) => !f.is_empty() && all_digits(f),
    }
}

pub open spec fn flag_prefix(flag: Seq<u8>, name: Seq<u8>) -> bool {
    name.len() <= flag.len() && forall|i:int| 0 <= i < name.len() ==>
        #[trigger] name[i] == flag[i]
}

fn begins_with(flag: &[u8], name: &[u8]) -> (ok: bool)
    ensures ok == flag_prefix(flag@, name@),
{
    if flag.len() < name.len() { return false; }
    let mut i = 0;
    while i < name.len()
        invariant i <= name.len() <= flag.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] name@[j] == flag@[j],
        decreases name.len() - i,
    {
        if flag[i] != name[i] { return false; }
        i += 1;
    }
    true
}

pub open spec fn abbreviations(flags: Seq<&[u8]>, name: Seq<u8>, n: nat) -> Seq<usize>
    decreases n
{
    if n == 0 { Seq::empty() }
    else {
        let prior = abbreviations(flags, name, (n-1) as nat);
        if flag_prefix(flags[n-1]@, name) { prior.push((n-1) as usize) } else { prior }
    }
}

/// Ambiguity diagnostics preserve every matching option in declaration order.
pub fn matching_flags(flags: &[&[u8]], name: &[u8]) -> (indices: Vec<usize>)
    ensures indices@ == abbreviations(flags@, name@, flags.len() as nat),
        forall|j:int| 0 <= j < indices.len() ==> #[trigger] indices@[j] < flags.len(),
{
    let mut indices = Vec::new();
    let mut i = 0;
    while i < flags.len()
        invariant i <= flags.len(), indices@ == abbreviations(flags@, name@, i as nat),
            forall|j:int| 0 <= j < indices.len() ==> #[trigger] indices@[j] < flags.len(),
        decreases flags.len() - i,
    {
        if begins_with(flags[i], name) { indices.push(i); }
        i += 1;
    }
    indices
}

#[derive(Debug, PartialEq, Eq)]
pub enum FlagKind { Operand, Unknown, Unique(usize), Ambiguous }

pub fn flag_kind(matches: &[usize], spaced: bool) -> (kind: FlagKind)
    ensures
        (kind is Operand) == (matches.len() == 0 && spaced),
        (kind is Unknown) == (matches.len() == 0 && !spaced),
        (kind is Unique) == (matches.len() == 1),
        kind matches FlagKind::Unique(i) ==> i == matches@[0],
        (kind is Ambiguous) == (matches.len() > 1),
{
    if matches.len() > 1 { FlagKind::Ambiguous }
    else if matches.len() == 1 { FlagKind::Unique(matches[0]) }
    else if spaced { FlagKind::Operand }
    else { FlagKind::Unknown }
}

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

#[derive(Debug, PartialEq, Eq)]
pub enum ApiOutcome { Json, Patched, Absent, Rejected }

pub fn api_outcome(success: bool, patch: bool, optional: bool, http_404: bool) -> (out: ApiOutcome)
    ensures
        (out is Json) == (success && !patch),
        (out is Patched) == (success && patch),
        (out is Absent) == (!success && !patch && optional && http_404),
        (out is Rejected) == (!success && (patch || !optional || !http_404)),
{
    if success {
        if patch { ApiOutcome::Patched } else { ApiOutcome::Json }
    } else if !patch && optional && http_404 { ApiOutcome::Absent } else { ApiOutcome::Rejected }
}

/// Python consumes repeated short help flags; a following dash starts an explicit
/// value and is rejected before any of the queued flags can print help.
pub fn short_help_value(tail: &[u8]) -> (at: Option<usize>)
    ensures
        at == Some(1usize) || at is None || at.unwrap() < tail.len(),
        tail.len() > 0 && tail@[0] == 61u8 ==> at == Some(1usize),
        forall|i:int| 0 <= i < tail.len() && tail@[i] == 45u8
            && (forall|j:int| 0 <= j < i ==> tail@[j] == 104u8) ==> at == Some(i as usize),
        at is Some ==> (tail.len() > 0 && tail@[0] == 61u8) ||
            (at.unwrap() < tail.len() && tail@[at.unwrap() as int] == 45u8 &&
             forall|j:int| 0 <= j < at.unwrap() ==> tail@[j] == 104u8),
{
    if tail.len() > 0 && tail[0] == 61u8 { return Some(1); }
    let mut i = 0;
    while i < tail.len() && tail[i] == 104u8
        invariant i <= tail.len(), forall|j:int| 0 <= j < i ==> tail@[j] == 104u8,
        decreases tail.len() - i,
    { i += 1; }
    if i < tail.len() && tail[i] == 45u8 { Some(i) } else { None }
}

/// Index of the first delimiter, or the byte length when none is present.
pub(crate) open spec fn first(raw: Seq<u8>, delimiter: u8, i: int) -> bool {
    0 <= i <= raw.len() && (i < raw.len() ==> raw[i] == delimiter)
        && forall|j:int| 0 <= j < i ==> #[trigger] raw[j] != delimiter
}

pub(crate) open spec fn position(raw: Seq<u8>, delimiter: u8) -> int {
    choose|i:int| first(raw, delimiter, i)
}

fn locate(raw: &[u8], delimiter: u8) -> (at: usize)
    ensures at == position(raw@, delimiter), first(raw@, delimiter, at as int),
{
    let marker = [delimiter];
    let index = roadmap::first_marker(raw, &marker);
    let at = match index { Some(i) => i, None => raw.len() };
    proof {
        if index.is_some() {
            assert(roadmap::first_at(raw@, marker@, at as int));
            assert(raw@.subrange(at as int, at+1)[0] == raw@[at as int]);
        }
        assert forall|j:int| 0 <= j < at implies #[trigger] raw@[j] != delimiter by {
            if raw@[j] == delimiter {
                assert(raw@.subrange(j,j+1) =~= marker@);
                assert(roadmap::marker_at(raw@,marker@,j));
            }
        }
        assert(first(raw@,delimiter,at as int));
        let i = position(raw@,delimiter);
        assert(first(raw@,delimiter,i));
        if i < at { assert(raw@[i] == delimiter); }
        if at < i { assert(raw@[at as int] == delimiter); }
    }
    at
}

pub(crate) open spec fn negative(raw: Seq<u8>) -> bool {
    let dot = position(raw, 46);
    digits(raw.take(dot)) && (if dot == raw.len() { dot > 0 }
        else { dot + 1 < raw.len() && digits(raw.skip(dot + 1)) })
}

fn number(raw: &[u8]) -> (ok: bool)
    ensures ok == negative(raw@),
{
    let dot = locate(raw, 46);
    if dot == raw.len() {
        assert(raw@.take(dot as int) =~= raw@);
        negative_value(raw, None)
    } else {
        let before = slice_subrange(raw, 0, dot);
        let after = slice_subrange(raw, dot + 1, raw.len());
        negative_value(before, Some(after))
    }
}

pub(crate) enum Token {
    Operand,
    End,
    Unknown,
    Ambiguous(Vec<usize>),
    Option(usize, Option<usize>),
}

pub(crate) open spec fn short_value(tail: Seq<u8>, offset: Option<usize>) -> bool {
    if tail.len() != 0 && tail[0] == 61 {
        offset == Some(3usize)
    } else {
        (forall|i:int| 0 <= i < tail.len() && #[trigger] tail[i] == 45
            && (forall|j:int| 0 <= j < i ==> #[trigger] tail[j] == 104)
            ==> offset.is_some() && offset.unwrap() == i + 2)
        && (offset matches Some(start) ==> 0 <= start - 2 < tail.len()
            && tail[start - 2] == 45 && forall|j:int| 0 <= j < start - 2 ==> #[trigger] tail[j] == 104)
    }
}

pub(crate) open spec fn classified(raw: Seq<u8>, flags: Seq<&[u8]>, token: Token) -> bool {
    let spaced = raw.contains(32u8);
    if raw.len() == 2 && raw[0] == 45 && raw[1] == 45 {
        token is End
    } else if raw.len() >= 2 && raw[0] == 45 && raw[1] == 104 {
        token matches Token::Option(i,offset) && i == 6 && short_value(raw.skip(2),offset)
    } else if raw.len() < 2 || raw[0] != 45 || raw[1] != 45 {
        if raw.len() < 2 || raw[0] != 45 || spaced || negative(raw.skip(1)) {
            token is Operand
        } else { token is Unknown }
    } else {
        let end = position(raw, 61);
        let indices = abbreviations(flags,raw.take(end),flags.len());
        match token {
            Token::Operand => indices.len() == 0 && spaced,
            Token::Unknown => indices.len() == 0 && !spaced,
            Token::Ambiguous(found) => indices.len() > 1 && found@ == indices,
            Token::Option(i,value) => indices.len() == 1 && i == indices[0] &&
                (if end == raw.len() { value.is_none() }
                 else { value.is_some() && value.unwrap() == end + 1 }),
            Token::End => false,
        }
    }
}

/// A value starts at byte zero, after ASCII '=', or at a short-help '-' suffix.
pub(crate) open spec fn suffix(raw: Seq<u8>, at: usize) -> bool {
    at <= raw.len() && (at == 0 || raw[at - 1] == 61 || (at < raw.len() && raw[at as int] == 45))
}

/// Keep offsets into argv, including the empty suffix after a trailing '='.
pub(crate) fn token(raw: &[u8], flags: &[&[u8]]) -> (out: Token)
    requires flags.len() == 7,
    ensures
        classified(raw@, flags@, out),
        (out is Operand) == classified(raw@,flags@,Token::Operand),
        out matches Token::Option(i, offset) ==> i < 7 && (offset.is_some() ==> suffix(raw@,offset.unwrap())),
        out matches Token::Ambiguous(v) ==> forall|j:int| 0 <= j < v.len() ==> #[trigger] v@[j] < 7,
{
    if raw.len() < 2 || raw[0] != 45 { return Token::Operand; }
    if raw[1] == 45 && raw.len() == 2 { return Token::End; }
    if raw[1] == 104 {
        let tail = slice_subrange(raw, 2, raw.len());
        let offset = match short_help_value(tail) {
            None => None,
            Some(i) => {
                assert(i <= tail.len());
                Some(i + 2)
            },
        };
        return Token::Option(6, offset);
    }
    let space = locate(raw, 32);
    let spaced = space < raw.len();
    assert(spaced == raw@.contains(32u8));
    if raw[1] != 45 {
        return if spaced || number(slice_subrange(raw, 1, raw.len())) {
            Token::Operand
        } else { Token::Unknown };
    }
    let end = locate(raw, 61);
    let inline = if end < raw.len() { Some(end + 1) } else { None };
    let matches = matching_flags(flags, slice_subrange(raw, 0, end));
    match flag_kind(&matches, spaced) {
        FlagKind::Operand => Token::Operand,
        FlagKind::Unknown => Token::Unknown,
        FlagKind::Unique(index) => Token::Option(index, inline),
        FlagKind::Ambiguous => Token::Ambiguous(matches),
    }
}

/// Locations refer to the original argv, so repeated options can replace a value
/// without copying it. A zero offset denotes a separate operand.
pub(crate) struct Parsed {
    pub at: usize,
    pub values: [Option<(usize,usize)>; 5],
    pub refresh: bool,
    pub extra: Vec<usize>,
}

pub(crate) enum Stop {
    Request,
    Help,
    Required,
    Extra,
    Missing(usize),
    Unexpected(usize,usize),
    Ambiguous(Vec<usize>),
}

pub(crate) open spec fn word(args: Seq<String>, flags: Seq<&[u8]>, at: int, t: Token) -> bool {
    0 <= at < args.len() && classified(vstd::utf8::encode_utf8(args[at]@), flags, t)
}

pub(crate) open spec fn moved(args: Seq<String>, flags: Seq<&[u8]>, a: Parsed, b: Parsed) -> bool {
    let i = a.at as int;
    (b.at == i + 1 && b.values@ == a.values@ &&
        ((b.refresh == a.refresh && b.extra@ == a.extra@.push(a.at)
            && (word(args,flags,i,Token::Operand) || word(args,flags,i,Token::Unknown)))
        || (b.extra@ == a.extra@ && b.refresh && word(args,flags,i,Token::Option(5,None)))))
    || (b.refresh == a.refresh && b.extra@ == a.extra@ &&
        exists|k:usize,j:usize,offset:usize| k < 5
            && b.values@ == #[trigger] a.values@.update(k as int,Some((j,offset)))
            && b.at == j + 1 && ((j == i && word(args,flags,i,Token::Option(k,Some(offset))))
                || (j == i + 1 && offset == 0 && word(args,flags,i,Token::Option(k,None))
                    && word(args,flags,j as int,Token::Operand))))
}

pub(crate) open spec fn path(args: Seq<String>, flags: Seq<&[u8]>, states: Seq<Parsed>) -> bool {
    states.len() > 0 && states[0].at == 0 && states[0].extra@.len() == 0 && !states[0].refresh
        && states[0].values@ == seq![None,None,None,None,None]
        && forall|i:int| 0 <= i < states.len()-1 ==>
            moved(args,flags,#[trigger] states[i],states[i+1])
}

pub(crate) open spec fn terminal(a: Parsed, count: int, stop: Stop) -> bool {
    if a.values@[0].is_none() || a.values@[1].is_none() || a.values@[2].is_none() {
        stop is Required
    } else if a.extra@.len() > 0 || a.at < count { stop is Extra }
    else { stop is Request }
}

fn finish_args(a: &Parsed, count: usize) -> (stop: Stop)
    ensures terminal(*a, count as int, stop),
{
    if a.values[0].is_none() || a.values[1].is_none() || a.values[2].is_none() {
        Stop::Required
    } else if !a.extra.is_empty() || a.at < count { Stop::Extra }
    else { Stop::Request }
}

pub(crate) open spec fn complete(args: Seq<String>, flags: Seq<&[u8]>, a: Parsed, stop: Stop) -> bool {
    let i = a.at as int;
    match stop {
        Stop::Missing(k) => k < 5 && word(args, flags, i, Token::Option(k,None))
            && !word(args,flags,i+1,Token::Operand),
        Stop::Unexpected(k,start) => 5 <= k < 7 && word(args, flags, i, Token::Option(k,Some(start))),
        Stop::Help => word(args,flags,i,Token::Option(6,None)),
        Stop::Ambiguous(ids) => word(args,flags,i,Token::Ambiguous(ids)),
        _ => (i == args.len() || word(args,flags,i,Token::End))
            && terminal(a, args.len() as int, stop),
    }
}

pub(crate) open spec fn consumed(args: Seq<String>, flags: Seq<&[u8]>, a: Parsed) -> bool {
    exists|states:Seq<Parsed>| #[trigger] path(args,flags,states) && states.last() == a
}

pub(crate) open spec fn in_range(args: Seq<String>, a: Parsed) -> bool {
    a.at <= args.len() && (forall|i:int| 0 <= i < a.extra.len() ==> #[trigger] a.extra@[i] < a.at)
        && (forall|k:int| 0 <= k < 5 && (#[trigger] a.values@[k]).is_some() ==> {
            let (j, start) = a.values@[k].unwrap();
            j < a.at && suffix(vstd::utf8::encode_utf8(args[j as int]@),start)
        })
}

proof fn extend_path(args: Seq<String>, flags: Seq<&[u8]>, before: Parsed, after: Parsed)
    requires consumed(args,flags,before), moved(args,flags,before,after),
    ensures consumed(args,flags,after),
{
    hide(moved);
    let states = choose|s:Seq<Parsed>| #[trigger] path(args,flags,s) && s.last() == before;
    let next = states.push(after);
    assert forall|j:int| 0 <= j < next.len()-1 implies
        moved(args,flags,#[trigger] next[j],next[j+1]) by {
        if j < states.len()-1 { assert(moved(args,flags,states[j],states[j+1])); }
    }
    assert(path(args,flags,next));
}

/// A repeated option replaces its previous location, including an empty inline value.
fn set_value(a: &mut Parsed, k: usize, j: usize, start: usize)
    requires k < 5, j < usize::MAX,
    ensures final(a).values@ == old(a).values@.update(k as int,Some((j,start))),
        final(a).at == j + 1, final(a).refresh == old(a).refresh, final(a).extra@ == old(a).extra@,
{
    a.values[k] = Some((j, start));
    a.at = j + 1;
}

pub(crate) fn parse_words(args: &[String], flags: &[&[u8]]) -> (out: (Parsed, Stop))
    requires flags.len() == 7,
    ensures consumed(args@, flags@, out.0), complete(args@, flags@, out.0, out.1),
        in_range(args@,out.0),
        out.1 matches Stop::Unexpected(_,start) ==> out.0.at < args.len()
            && suffix(vstd::utf8::encode_utf8(args@[out.0.at as int]@),start),
        out.1 matches Stop::Ambiguous(ids) ==> out.0.at < args.len()
            && forall|i:int| 0 <= i < ids.len() ==> #[trigger] ids@[i] < 7,
{
    hide(classified);
    let mut a = Parsed { at: 0, values: [None;5], refresh: false, extra: Vec::new() };
    assert(a.values@ =~= seq![None,None,None,None,None]);
    assert(path(args@,flags@,seq![a]));
    loop
        invariant
            in_range(args@,a), flags.len() == 7,
            consumed(args@,flags@,a),
        decreases args.len() - a.at,
    {
        let i = a.at;
        let ghost before = a;
        let current = if i < args.len() { token(args[i].as_str().as_bytes(),flags) } else { Token::End };
        match current {
            Token::End => {
                let stop = finish_args(&a, args.len());
                return (a, stop);
            },
            Token::Ambiguous(ids) => return (a, Stop::Ambiguous(ids)),
            Token::Unknown | Token::Operand => {
                a.extra.push(i);
                a.at += 1;
            },
            Token::Option(k, offset) => {
                let separate = k < 5 && offset.is_none() && i + 1 < args.len()
                    && matches!(token(args[i+1].as_str().as_bytes(),flags),Token::Operand);
                match option_value(k < 5, offset.is_some(), separate) {
                    OptionValue::TakeInline | OptionValue::TakeNext => {
                        let (j, start) = match offset {
                            Some(start) => (i, start),
                            None => (i+1, 0),
                        };
                        set_value(&mut a, k, j, start);
                    },
                    OptionValue::Missing => return (a, Stop::Missing(k)),
                    OptionValue::Unexpected => return (a, Stop::Unexpected(k,offset.unwrap())),
                    OptionValue::Flag if k == 6 => return (a, Stop::Help),
                    OptionValue::Flag => { a.refresh = true; a.at += 1; },
                }
            },
        }
        proof {
            extend_path(args@,flags@,before,a);
        }
    }
}

pub fn public_result(success: bool) -> (code: i32)
    ensures code == if success { 0i32 } else { 1i32 },
{ if success { 0 } else { 1 } }

pub fn help_indent(width: usize) -> (indent: usize)
    ensures 4 <= indent <= 24,
        indent == if width <= 24 { 4usize } else if width >= 44 { 24usize } else { (width - 20) as usize },
{
    if width <= 24 { 4 } else if width >= 44 { 24 } else { width - 20 }
}

pub(crate) fn wrap_usage(first: bool, separate: bool, line: usize, item: usize, width: usize)
    -> (wrap: bool)
    ensures wrap == ((first && separate) || line as int + 1 + item as int > width),
{
    (first && separate) || line >= width || item > width - line - 1
}

pub(crate) fn wrap_prose(line: usize, word: usize, width: usize) -> (wrap: bool)
    ensures wrap == (line != 0 && word <= width && line as int + 1 + word as int > width),
{
    line != 0 && word <= width && wrap_usage(false, false, line, word, width)
}

/// Serde supplies a byte column. At EOF the error points past all input.
pub(crate) fn json_byte_offset(start: usize, column: usize, len: usize, eof: bool)
    -> (offset: usize)
    ensures offset <= len,
        offset as int == if eof || start as int + (if column == 0 { 0 } else { column as int - 1 }) >= len {
            len as int
        } else { start as int + (if column == 0 { 0 } else { column as int - 1 }) },
{
    let after_start = if column == 0 { 0 } else { column - 1 };
    if eof || start >= len || after_start >= len - start { len } else { start + after_start }
}

pub(crate) fn read_json_input<B, T, E, U, J>(read: Result<B, E>, utf8: U, json: J)
    -> (out: Result<T, E>)
    where U: FnOnce(B) -> Result<String, E>, J: FnOnce(String) -> Result<T, E>,
    requires
        read matches Ok(bytes) ==> utf8.requires((bytes,)),
        forall|text:String| #![trigger json.requires((text,))]
            read matches Ok(bytes) && utf8.ensures((bytes,), Ok(text)) ==> json.requires((text,)),
    ensures match read {
        Err(error) => out == Err(error),
        Ok(bytes) => (out matches Err(error) && utf8.ensures((bytes,), Err(error)))
            || exists|text:String| #[trigger] utf8.ensures((bytes,), Ok(text)) && json.ensures((text,), out),
    },
{
    let bytes = read?;
    let decoded = utf8(bytes);
    assert(utf8.ensures((bytes,), decoded));
    let text = decoded?;
    assert(utf8.ensures((bytes,), Ok(text)));
    json(text)
}

pub(crate) fn quote_delimiter(single_quote: bool, double_quote: bool) -> (quote: char)
    ensures quote == if single_quote && !double_quote { '"' } else { '\'' },
{
    if single_quote && !double_quote { '"' } else { '\'' }
}

pub(crate) fn quote_escape(ch: char, quote: char) -> (out: Option<&'static str>)
    requires quote == '\'' || quote == '"',
    ensures out == match ch {
        '\\' => Some("\\\\"),
        '\n' => Some("\\n"),
        '\r' => Some("\\r"),
        '\t' => Some("\\t"),
        c if c == quote => if quote == '\'' { Some("\\'") } else { Some("\\\"") },
        _ => None,
    },
{
    match ch {
        '\\' => Some("\\\\"),
        '\n' => Some("\\n"),
        '\r' => Some("\\r"),
        '\t' => Some("\\t"),
        '\'' if quote == '\'' => Some("\\'"),
        '"' if quote == '"' => Some("\\\""),
        _ => None,
    }
}

pub(crate) enum IoFailureKind { Missing, Denied, Directory, NotDirectory, Other }

pub(crate) fn io_class(kind: IoFailureKind) -> (class: &'static str)
    ensures class == match kind {
        IoFailureKind::Missing => "FileNotFoundError",
        IoFailureKind::Denied => "PermissionError",
        IoFailureKind::Directory => "IsADirectoryError",
        IoFailureKind::NotDirectory => "NotADirectoryError",
        IoFailureKind::Other => "OSError",
    },
{
    match kind {
        IoFailureKind::Missing => "FileNotFoundError",
        IoFailureKind::Denied => "PermissionError",
        IoFailureKind::Directory => "IsADirectoryError",
        IoFailureKind::NotDirectory => "NotADirectoryError",
        IoFailureKind::Other => "OSError",
    }
}

pub(crate) enum ChildInput<T> { Json(T), Inherit, Null }

pub(crate) fn child_streams<T>(body: Option<T>, patch: bool) -> (out: (ChildInput<T>, bool))
    ensures out.1 == patch,
        match body {
            Some(value) => out.0 matches ChildInput::Json(v) && v == value,
            None => if patch { out.0 is Inherit } else { out.0 is Null },
        },
{
    let stdin = match body {
        Some(value) => ChildInput::Json(value),
        None if patch => ChildInput::Inherit,
        None => ChildInput::Null,
    };
    (stdin, patch)
}

pub(crate) enum RunResult<T, E> { Help, Usage(String), Published(T), Rejected(E) }

/// Help and invalid argv terminate before the publication closure is needed.
pub(crate) fn run_command<R, T, E, F>(request: Result<Option<R>, String>, publish: F)
    -> (out: (RunResult<T, E>, i32))
    where F: FnOnce(R) -> Result<T, E>,
    requires request matches Ok(Some(req)) ==> publish.requires((req,)),
    ensures match request {
        Ok(None) => out.0 is Help && out.1 == 0,
        Err(reason) => out.0 matches RunResult::Usage(message) && message == reason && out.1 == 2,
        Ok(Some(req)) => match out.0 {
            RunResult::Published(value) => publish.ensures((req,), Ok(value)) && out.1 == 0,
            RunResult::Rejected(error) => publish.ensures((req,), Err(error)) && out.1 == 1,
            _ => false,
        },
    },
{
    match request {
        Ok(None) => (RunResult::Help, 0),
        Err(reason) => (RunResult::Usage(reason), 2),
        Ok(Some(req)) => match publish(req) {
            Ok(value) => (RunResult::Published(value), 0),
            Err(error) => (RunResult::Rejected(error), 1),
        },
    }
}

/// The UTF-8 decoder supplies the valid prefix and the invalid span.
/// A truncated sequence consumes the rest even if its lead byte looks valid.
pub(crate) fn utf8_error(lead: u8, length: Option<usize>, remaining: usize)
    -> (out: (usize, &'static str))
    ensures out.0 == match length { None => remaining, Some(n) => n },
        out.1 == if length is None { "unexpected end of data" }
            else if 0xc2 <= lead <= 0xf4 { "invalid continuation byte" }
            else { "invalid start byte" },
{
    match length {
        None => (remaining, "unexpected end of data"),
        Some(n) if 0xc2 <= lead && lead <= 0xf4 => (n, "invalid continuation byte"),
        Some(n) => (n, "invalid start byte"),
    }
}
}

pub(crate) mod diagnostic {
    use super::*;

    verus! {
    /// Preserve the native error, the adapter message and any original input
    /// together while callers append context from the failing site outwards.
    #[derive(Debug)]
    pub struct Failure {
        pub(crate) class: &'static str,
        pub(crate) reason: String,
        pub(crate) http_reason: Option<String>,
        pub(crate) native: Option<String>,
        pub(crate) frames: Vec<&'static str>,
        pub(crate) json_source: Option<String>,
        pub(crate) child: Option<(i32, Vec<String>)>,
        pub(crate) undecodable: Option<Vec<u8>>,
    }

    impl Failure {
        pub(crate) fn plain(class: &'static str, reason: String) -> (out: Self)
            ensures out.class == class, out.reason == reason, out.frames@ == Seq::<&str>::empty(),
                out.native is None, out.http_reason is None, out.json_source is None,
                out.child is None, out.undecodable is None,
        {
            Self { class, reason, frames: Vec::new(), native: None, http_reason: None,
                json_source: None, child: None, undecodable: None }
        }

        pub(crate) fn key(key: &str) -> (out: Self)
            ensures out.class == "KeyError", out.reason@ == "'"@ + key@ + "'"@,
                out.native matches Some(s) && s@ == "missing "@ + key@,
                out.frames.len() == 0, out.child is None, out.http_reason is None,
                out.json_source is None, out.undecodable is None,
        {
            let mut reason = "'".to_string();
            reason.push_str(key);
            reason.push_str("'");
            let mut native = "missing ".to_string();
            native.push_str(key);
            let mut out = Self::plain("KeyError", reason);
            out.native = Some(native);
            out
        }

        pub(crate) fn child(args: Vec<String>, exit: i32, native: Option<String>, reason: String)
            -> (out: Self)
            ensures out.class == "subprocess.CalledProcessError", out.native == native,
                out.reason == reason, out.frames.len() == 0, out.http_reason is None,
                out.json_source is None, out.undecodable is None,
                out.child matches Some((code, argv)) && code == exit && argv.len() == args.len() + 1
                    && argv@[0]@ == "gh"@ && argv@.skip(1) == args@,
        {
            let mut argv = args;
            argv.insert(0, "gh".to_string());
            assert(argv@.skip(1) =~= args@);
            let mut out = Self::plain("subprocess.CalledProcessError", reason);
            out.native = native;
            out.child = Some((exit, argv));
            out
        }

        pub(crate) open spec fn framed(self, frame: &'static str, out: Self) -> bool {
            out.frames@ == self.frames@.push(frame) && out.class == self.class
                && out.reason == self.reason && out.native == self.native
                && out.http_reason == self.http_reason && out.json_source == self.json_source
                && out.child == self.child && out.undecodable == self.undecodable
        }

        pub(crate) fn at(self, frame: &'static str) -> (out: Self)
            ensures self.framed(frame, out),
        {
            let mut out = self;
            out.frames.push(frame);
            out
        }

        pub(crate) fn event_input(self) -> (out: Self)
            ensures self.framed(if self.json_source is Some { "plan.decode_event" }
                else { "plan.read_event" }, out),
        {
            if self.json_source.is_some() { self.at("plan.decode_event") }
            else { self.at("plan.read_event") }
        }

        /// Keep the transport's native diagnostic and the source-facing message.
        pub(crate) fn http_error(
            summary: String, request: &str, detail: &str, native: String,
        ) -> (out: Self)
            ensures out.class == "urllib.error.HTTPError",
                out.reason@ == summary@ + request@ + detail@,
                out.http_reason == Some(summary), out.native == Some(native),
                out.frames@ == Seq::<&str>::empty(),
                out.json_source is None, out.child is None, out.undecodable is None,
        {
            let mut message = summary.clone();
            message.push_str(request);
            message.push_str(detail);
            let mut out = Self::plain("urllib.error.HTTPError", message);
            out.http_reason = Some(summary);
            out.native = Some(native);
            out
        }

        pub(crate) fn native(self) -> (message: String)
            ensures message == match self.native { Some(s) => s, None => self.reason },
        {
            match self.native { Some(s) => s, None => self.reason }
        }

        pub(crate) fn outer_first(&self) -> (frames: Vec<&'static str>)
            ensures frames.len() == self.frames.len(),
                forall|i:int| 0 <= i < frames.len() ==>
                    #[trigger] frames@[i] == self.frames@[self.frames.len() - 1 - i],
        {
            let mut frames = Vec::with_capacity(self.frames.len());
            let mut n = self.frames.len();
            while n > 0
                invariant n + frames.len() == self.frames.len(),
                    forall|i:int| 0 <= i < frames.len() ==>
                        #[trigger] frames@[i] == self.frames@[self.frames.len() - 1 - i],
                decreases n,
            {
                n -= 1;
                frames.push(self.frames[n]);
            }
            frames
        }
    }
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod host {
    use super::super::component_pin::host::{ComponentApi, Request, publish_component};
    use super::{ApiOutcome, api_outcome};
    use super::{Stop, help_indent};
    use serde_json::Value;
    use std::path::Path;
    use std::{
        io::{self, Read, Seek, Write},
        process::{Command, Stdio},
        time::Duration,
    };

    pub use super::diagnostic::Failure;

    impl Failure {
        // verus-boundary 7f8b1713ef8cac53c754da01cb8d24b9a7febb171515a90ef921d2d70d49cf04 Represent native process, HTTP and input failures in the CLI error format.
        pub(crate) fn typed(class: &'static str, reason: impl Into<String>) -> Self {
            Self::plain(class, reason.into())
        }

        // verus-boundary d1392076202c360d1ce4f11be6216e22b862aa5ab0314119f51e1586411a5918 Represent native process, HTTP and input failures in the CLI error format.
        pub(crate) fn http(
            status: u16,
            reason: &str,
            method: &str,
            path: &str,
            detail: &str,
            native: String,
        ) -> Self {
            Self::http_error(
                format!("HTTP Error {status}: {reason}"),
                &format!(" ({method} {path}): "),
                &quoted(detail),
                native,
            )
        }

        // verus-boundary 4bf8272e355fb826e310d7d2cef3041113a8be32e18c3a44a430c17e66a4a343 Represent native process, HTTP and input failures in the CLI error format.
        pub(crate) fn gh_exit(args: Vec<String>, exit: i32, native: Option<String>) -> Self {
            let reason = format!(
                "Command '{}' returned non-zero exit status {exit}.",
                command_text(&args)
            );
            Self::child(args, exit, native, reason)
        }

        // verus-boundary 7f0e72c4761023d667c8bfca8e2eaecaed781b66af0ffb2f7c6ca44c0294e8fc Represent native process, HTTP and input failures in the CLI error format.
        pub(crate) fn runtime(reason: impl Into<String>) -> Self {
            Self::typed("RuntimeError", reason)
        }

        // verus-boundary dd7245827cb611564362b179a21d7ef9369d5978e0dd4c692e4641fc0c6e9532 Represent native process, HTTP and input failures in the CLI error format.
        pub(crate) fn io(error: io::Error, path: &Path) -> Self {
            use super::IoFailureKind;
            let class = super::io_class(match error.kind() {
                io::ErrorKind::NotFound => IoFailureKind::Missing,
                io::ErrorKind::PermissionDenied => IoFailureKind::Denied,
                io::ErrorKind::IsADirectory => IoFailureKind::Directory,
                io::ErrorKind::NotADirectory => IoFailureKind::NotDirectory,
                _ => IoFailureKind::Other,
            });
            let native = error.to_string();
            let reason = match error.raw_os_error() {
                Some(code) => {
                    let suffix = format!(" (os error {code})");
                    let message = native.strip_suffix(&suffix).unwrap_or(&native);
                    format!(
                        "[Errno {code}] {message}: {}",
                        quoted(&path.to_string_lossy())
                    )
                }
                None => native.clone(),
            };
            Self {
                native: Some(native),
                ..Self::plain(class, reason)
            }
        }

        // verus-boundary 2debf4af18f365daee5bb8b5cd2e100948554145cf344cab78d14e4731d1ebcc Obtain the caller's environment or serialized event input.
        pub(crate) fn source_request(mut self) -> Self {
            if let Some(reason) = self.http_reason.take() {
                self.reason = reason;
            }
            self
        }

        /// Structured receipt shared by the process CLI and in-process command adapters.
        // verus-boundary 04ea26e4e2cb5a71504585fc34d4c1e16742142a9718a30656b1c0fc69762b4a Emit the CLI diagnostic and translate process completion.
        pub fn diagnostic(&self) -> serde_json::Value {
            let mut report = serde_json::json!({"class": self.class, "message": self.reason,
                "frames": self.outer_first()});
            if let Some(text) = &self.json_source {
                report["json_source"] = serde_json::Value::String(text.clone());
            }
            if let Some(bytes) = &self.undecodable {
                report["undecodable"] = serde_json::json!(bytes);
            }
            if let Some(child) = &self.child {
                report["child"] = serde_json::json!(child);
            }
            report
        }
    }
    impl From<Failure> for String {
        // verus-boundary 0a6010521bf72f73fec3f8c6d60310989d25a0624f3885ea619149072f5d1715 Represent native process, HTTP and input failures in the CLI error format.
        fn from(reason: Failure) -> Self {
            reason.native()
        }
    }

    // verus-boundary 12a8cb2e859232e2e6ccce119c0dc2bd4dd715e7cb66e28817cb02696479d0fe Obtain the caller's environment or serialized event input.
    pub(crate) fn env(key: &str) -> Result<String, Failure> {
        std::env::var(key).map_err(|_| Failure::key(key))
    }

    // verus-boundary 3cff0b5b0590c36ae7b8e0069c13205d9ed8b5315cfea242eadff9f8132cb103 Obtain the caller's environment or serialized event input.
    pub(crate) fn read_json(path: &Path) -> Result<Value, Failure> {
        super::read_json_input(
            std::fs::read(path).map_err(|e| Failure::io(e, path)),
            |bytes| match String::from_utf8(bytes) {
                Ok(text) => Ok(text),
                Err(error) => {
                    let mut failure = utf8_failure(error.as_bytes(), error.utf8_error());
                    failure.undecodable = Some(error.into_bytes());
                    Err(failure)
                }
            },
            |text| json_input(&text),
        )
    }

    /// The caller owns the private output file. Business stdout and subprocess diagnostics
    /// keep their original streams and each publication operation executes exactly once.
    // verus-boundary ccabcad90c37c249692362d4150e2bbdec52e3813b0bd3917d286bdfe4f1c18f Emit the CLI diagnostic and translate process completion.
    pub fn finish_diagnostic(result: Result<(), Failure>, output: &Path) -> Result<i32, String> {
        let status = super::public_result(result.is_ok());
        if let Err(error) = result {
            let file = std::fs::OpenOptions::new()
                .write(true)
                .truncate(true)
                .open(output)
                .map_err(|e| e.to_string())?;
            serde_json::to_writer(file, &error.diagnostic()).map_err(|e| e.to_string())?;
        }
        Ok(status)
    }

    // verus-boundary 906cfbfeea96249807f2e1caef9c361daaa66800c3c07f6b6593c0669941f4a1 Emit the CLI diagnostic and translate process completion.
    pub fn finish(result: Result<(), Failure>) -> i32 {
        let status = super::public_result(result.is_ok());
        if let Err(error) = result {
            eprintln!("{error}");
        }
        status
    }

    impl From<String> for Failure {
        // verus-boundary 7c7752ac3886c44283ebd7f5e690575bc050115796bc2f1b60240e238527ee8c Represent native process, HTTP and input failures in the CLI error format.
        fn from(reason: String) -> Self {
            Self::typed("ValueError", reason)
        }
    }
    impl From<&str> for Failure {
        // verus-boundary cadbfb301fdf9bed4252b336955125bc8a7735a4473c7e84bb2ede8e9229f3f3 Represent native process, HTTP and input failures in the CLI error format.
        fn from(reason: &str) -> Self {
            Self::from(reason.to_owned())
        }
    }
    impl std::fmt::Display for Failure {
        // verus-boundary afbbbf2dda67dac9bb2ca542513c4874fa7614d2a653aedb2d0740ec74130913 Represent native process, HTTP and input failures in the CLI error format.
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(f, "{}: {}", self.class, self.reason)
        }
    }

    // verus-boundary 136834e60132ff06863b3f5d5f685af23b243aed7c91e9c9306c37d9010effc8 Decode CLI bytes and preserve quoting and JSON error locations.
    pub(crate) fn utf8(bytes: &[u8]) -> Result<&str, Failure> {
        std::str::from_utf8(bytes).map_err(|error| utf8_failure(bytes, error))
    }

    // verus-boundary 1ad3c87e3bfb92b99acf80627156588750d1672c3853045bc2a69b62e57e6aa8 Translate the original std UTF-8 error and byte range into the CLI diagnostic.
    fn utf8_failure(bytes: &[u8], error: std::str::Utf8Error) -> Failure {
        let start = error.valid_up_to();
        let (len, reason) = super::utf8_error(bytes[start], error.error_len(), bytes.len() - start);
        let range = if len == 1 {
            format!("byte 0x{:02x} in position {start}", bytes[start])
        } else {
            format!("bytes in position {start}-{}", start + len - 1)
        };
        Failure::typed(
            "UnicodeDecodeError",
            format!("'utf-8' codec can't decode {range}: {reason}"),
        )
    }

    // verus-boundary 5330848a400add29615d2f551bff4bb2dd298cc9fd2a1d415f51b8229e3a4d63 Decode CLI bytes and preserve quoting and JSON error locations.
    pub(crate) fn json_input(text: &str) -> Result<Value, Failure> {
        serde_json::from_str(text).map_err(|error| {
            // serde_json columns count bytes. Python reports a character column and offset.
            let native = error.to_string();
            let diagnostic = native
                .rsplit_once(" at line ")
                .map_or(native.as_str(), |(desc, _)| desc);
            let start = text
                .split_inclusive('\n')
                .take(error.line().saturating_sub(1))
                .map(str::len)
                .sum::<usize>();
            let offset = super::json_byte_offset(start, error.column(), text.len(), error.is_eof());
            let prefix = &text[..text.floor_char_boundary(offset)];
            let line = prefix.bytes().filter(|c| *c == b'\n').count() + 1;
            let col = prefix.rsplit('\n').next().unwrap_or("").chars().count() + 1;
            let reason = match diagnostic {
                "expected value" | "EOF while parsing a value" => "Expecting value",
                "key must be a string" => "Expecting property name enclosed in double quotes",
                "EOF while parsing an object" if prefix.trim_end().ends_with(['{', ',']) => {
                    "Expecting property name enclosed in double quotes"
                }
                "expected `:`" => "Expecting ':' delimiter",
                "expected `,` or `}`"
                | "expected `,` or `]`"
                | "EOF while parsing a list"
                | "EOF while parsing an object" => "Expecting ',' delimiter",
                "trailing characters" => "Extra data",
                _ => diagnostic,
            };
            let reason = format!(
                "{reason}: line {line} column {col} (char {})",
                prefix.chars().count()
            );
            Failure {
                native: Some(native),
                json_source: Some(text.to_owned()),
                ..Failure::plain("json.decoder.JSONDecodeError", reason)
            }
        })
    }

    // verus-boundary 3981ff8ed6c2ac8089388bf3bc5f8b4ae34c7dde508976a70e510d22ec2ba74e Decode CLI bytes and preserve quoting and JSON error locations.
    fn quoted(value: &str) -> String {
        let quote = super::quote_delimiter(value.contains('\''), value.contains('"'));
        let mut result = String::from(quote);
        for ch in value.chars() {
            match super::quote_escape(ch, quote) {
                Some(escaped) => result.push_str(escaped),
                None => result.push(ch),
            }
        }
        result.push(quote);
        result
    }

    // verus-boundary d4af0f5c332884c748df58ad0818f6f7a0f53e6eeb5fa0dcf7ae8bc7ed88b2d5 Decode CLI bytes and preserve quoting and JSON error locations.
    fn command_text(args: &[String]) -> String {
        let words = std::iter::once("gh")
            .chain(args.iter().map(String::as_str))
            .map(quoted)
            .collect::<Vec<_>>();
        format!("[{}]", words.join(", "))
    }

    pub struct CopierApi<F>(pub F);

    pub struct Output {
        pub exit: i32,
        pub stdout: Vec<u8>,
        pub stderr: Vec<u8>,
    }

    impl<F> ComponentApi for CopierApi<F>
    where
        F: FnMut(&[String], Option<&Value>, bool) -> Result<Output, Failure>,
    {
        // verus-boundary 44894102268f9cbce8b812d436d6280a754e3fc04df1cdc85ffdaa5ea2a2dda6 Exchange serialized requests and exit details with the requested component.
        fn request(
            &mut self,
            method: &str,
            endpoint: String,
            body: Option<Value>,
            optional: bool,
        ) -> Result<Option<Value>, Failure> {
            let patch = method == "PATCH";
            let mut args = vec!["api".to_owned()];
            let stdin = if patch {
                let sha = body
                    .as_ref()
                    .and_then(|b| b["sha"].as_str())
                    .ok_or_else(|| Failure::key("sha"))?;
                args.extend([
                    "--method".into(),
                    "PATCH".into(),
                    endpoint.clone(),
                    "-f".into(),
                    format!("sha={sha}"),
                    "-F".into(),
                    "force=false".into(),
                ]);
                None
            } else {
                args.push(endpoint.clone());
                if body.is_some() {
                    args.extend([
                        "--method".into(),
                        "POST".into(),
                        "--input".into(),
                        "-".into(),
                    ]);
                }
                body.as_ref()
            };
            let out = (self.0)(&args, stdin, patch)?;
            let stdout = utf8(&out.stdout)?;
            let stderr = utf8(&out.stderr)?;
            match api_outcome(
                out.exit == 0,
                patch,
                optional,
                stderr.contains("(HTTP 404)"),
            ) {
                ApiOutcome::Json => json_input(stdout).map(Some),
                ApiOutcome::Patched => Ok(Some(Value::Null)),
                ApiOutcome::Absent => Ok(None),
                ApiOutcome::Rejected if patch => Err(Failure::gh_exit(args, out.exit, None)),
                ApiOutcome::Rejected => Err(Failure::runtime(format!(
                    "GitHub rejected {endpoint}: {}",
                    stderr.trim()
                ))),
            }
        }
    }

    // verus-boundary dc370f2e3bde69c3fde12ec388266af1eab62077ef8153a80d0b8c1dd55e348e Exchange serialized requests and exit details with the requested component.
    fn execute(args: &[String], body: Option<&Value>, patch: bool) -> Result<Output, Failure> {
        // File-backed pipes keep the 60-second deadline independent of buffer size.
        let temporary = |error| Failure::io(error, &std::env::temp_dir());
        let (input, inherited_patch_output) = super::child_streams(body, patch);
        let stdin = match input {
            super::ChildInput::Json(body) => {
                let mut file = tempfile::tempfile().map_err(temporary)?;
                file.write_all(body.to_string().as_bytes())
                    .map_err(temporary)?;
                file.rewind().map_err(temporary)?;
                Stdio::from(file)
            }
            super::ChildInput::Inherit => Stdio::inherit(),
            super::ChildInput::Null => Stdio::null(),
        };
        let capture = || -> Result<_, Failure> {
            let file = tempfile::tempfile().map_err(temporary)?;
            let child = Stdio::from(file.try_clone().map_err(temporary)?);
            Ok((file, child))
        };
        let (mut stdout, child_stdout) = capture()?;
        let (mut stderr, child_stderr) = capture()?;
        let mut child = Command::new("gh")
            .args(args)
            .stdin(stdin)
            .stdout(if inherited_patch_output {
                Stdio::null()
            } else {
                child_stdout
            })
            .stderr(if inherited_patch_output {
                Stdio::inherit()
            } else {
                child_stderr
            })
            .spawn()
            .map_err(|e| Failure::io(e, Path::new("gh")))?;
        let seconds =
            crate::publication::command_seconds(crate::publication::CommandProfile::Component);
        let status =
            crate::publication::content::wait_for_child(&mut child, Duration::from_secs(seconds))
                .map_err(|e| Failure::io(e, Path::new("gh")))?
                .ok_or_else(|| {
                    Failure::typed(
                        "subprocess.TimeoutExpired",
                        format!(
                            "Command '{}' timed out after {seconds} seconds",
                            command_text(args)
                        ),
                    )
                })?;
        let read = |file: &mut std::fs::File| -> Result<Vec<u8>, Failure> {
            file.rewind().map_err(temporary)?;
            let mut bytes = Vec::new();
            file.read_to_end(&mut bytes).map_err(temporary)?;
            Ok(bytes)
        };
        #[cfg(unix)]
        let exit = {
            use std::os::unix::process::ExitStatusExt;
            status
                .code()
                .unwrap_or_else(|| -status.signal().unwrap_or(1))
        };
        #[cfg(not(unix))]
        let exit = status.code().unwrap_or(1);
        Ok(Output {
            exit,
            stdout: read(&mut stdout)?,
            stderr: read(&mut stderr)?,
        })
    }

    const FLAGS: [&str; 7] = [
        "--repository",
        "--source-sha",
        "--tag",
        "--binary",
        "--companion",
        "--refresh-action",
        "--help",
    ];
    // Python's original ArgumentParser treated each usage fragment as indivisible.
    const USAGE_PARTS: [&str; 7] = [
        "[-h]",
        "--repository REPOSITORY",
        "--source-sha SOURCE_SHA",
        "--tag TAG",
        "[--binary BINARY]",
        "[--companion COMPANION]",
        "[--refresh-action]",
    ];
    const ACTIONS: [(&str, &str); 7] = [
        ("-h, --help", "show this help message and exit"),
        ("--repository REPOSITORY", ""),
        ("--source-sha SOURCE_SHA", ""),
        ("--tag TAG", ""),
        (
            "--binary BINARY",
            "command registered by a publisher that does not use a Copier release plan",
        ),
        (
            "--companion COMPANION",
            "second command published as part of the same release",
        ),
        (
            "--refresh-action",
            "refresh the current version's installation Action",
        ),
    ];

    // verus-boundary 142e0f8d69a36d789fb88b5a5a3bbb7953dfe869f047110531d0e9d040d912c9 Format the usage and help text for the command line.
    pub fn usage(program: &str, width: usize) -> String {
        let mut out = format!("usage: {program}");
        let own_line = out.len() > width.saturating_mul(3) / 4;
        let indent = if own_line { 7 } else { out.len() + 1 };
        let mut line_len = out.len();
        for (index, part) in USAGE_PARTS.iter().enumerate() {
            if super::wrap_usage(index == 0, own_line, line_len, part.len(), width) {
                out.push('\n');
                out.push_str(&" ".repeat(indent));
                line_len = indent;
            } else {
                out.push(' ');
                line_len += 1;
            }
            out.push_str(part);
            line_len += part.len();
        }
        out
    }

    // All help text is fixed ASCII. Break long words only when the word itself exceeds the column width.
    // verus-boundary 39a167f5e6ad65093961207c45f2d35dc9a4182b5c2806b319fca91790af0201 Format the usage and help text for the command line.
    fn prose(text: &str, width: usize) -> Vec<String> {
        let mut lines = Vec::new();
        let mut line = String::new();
        for mut word in text.split_whitespace() {
            if super::wrap_prose(line.len(), word.len(), width) {
                lines.push(std::mem::take(&mut line));
            }
            if !line.is_empty() && line.len() < width {
                line.push(' ');
            }
            while line.len() + word.len() > width {
                let (part, tail) = word.split_at(width - line.len());
                line.push_str(part);
                lines.push(std::mem::take(&mut line));
                word = tail;
            }
            line.push_str(word);
        }
        if !line.is_empty() {
            lines.push(line);
        }
        lines
    }

    // verus-boundary 7578133c12fba6ed8d72d718e4b0102bb5c5566669a37b9fecbd77e8acffa00d Format the usage and help text for the command line.
    pub fn help(program: &str, width: usize) -> String {
        let mut lines = vec![usage(program, width), String::new()];
        lines.extend(prose(
            "Publish a fixed mise recipe in the component's own repository.",
            width.max(11),
        ));
        lines.extend([String::new(), "options:".to_owned()]);
        let position = help_indent(width);
        let action_width = position - 4;
        let prefix = " ".repeat(position);
        for (name, description) in ACTIONS {
            if description.is_empty() {
                lines.push(format!("  {name}"));
                continue;
            }
            let mut words = prose(description, width.saturating_sub(position).max(11)).into_iter();
            if name.len() <= action_width {
                lines.push(format!(
                    "  {name:<action_width$}  {}",
                    words.next().unwrap()
                ));
            } else {
                lines.push(format!("  {name}"));
            }
            lines.extend(words.map(|line| format!("{prefix}{line}")));
        }
        lines.join("\n")
    }

    // verus-boundary ffccf6a42d9ca0a8340a3434f3408ba46efdb6783610e569c45af12c36d7220b Render verified argv locations and diagnostics using the declared option names and launcher path.
    pub fn parse(path: &Path, args: &[String]) -> Result<Option<Request>, String> {
        let (parsed, stop) = super::parse_words(args, &FLAGS.map(str::as_bytes));
        let name = |i: usize| if i == 6 { "-h/--help" } else { FLAGS[i] };
        match stop {
            Stop::Help => return Ok(None),
            Stop::Ambiguous(indices) => {
                let flags = indices.iter().map(|i| FLAGS[*i]).collect::<Vec<_>>();
                return Err(format!(
                    "ambiguous option: {} could match {}",
                    args[parsed.at],
                    flags.join(", ")
                ));
            }
            Stop::Missing(i) => return Err(format!("argument {}: expected one argument", name(i))),
            Stop::Unexpected(i, start) => {
                return Err(format!(
                    "argument {}: ignored explicit argument {}",
                    name(i),
                    quoted(&args[parsed.at][start..])
                ));
            }
            Stop::Required => {
                let missing: Vec<_> = FLAGS[..3]
                    .iter()
                    .zip(&parsed.values)
                    .filter_map(|(flag, v)| v.is_none().then_some(*flag))
                    .collect();
                return Err(format!(
                    "the following arguments are required: {}",
                    missing.join(", ")
                ));
            }
            Stop::Extra => {
                let mut unexpected: Vec<_> =
                    parsed.extra.iter().map(|i| args[*i].as_str()).collect();
                unexpected.extend(args[parsed.at..].iter().map(String::as_str));
                return Err(format!("unrecognized arguments: {}", unexpected.join(" ")));
            }
            Stop::Request => {}
        }
        let [repository, source, tag, binary, companion] = parsed
            .values
            .map(|value| value.map(|(i, start)| args[i][start..].to_owned()));
        Ok(Some(Request {
            repository: repository.unwrap(),
            source: source.unwrap(),
            tag: tag.unwrap(),
            binary,
            companion,
            refresh: parsed.refresh,
            action_template: path.with_file_name("setup-component.yml"),
        }))
    }

    // verus-boundary 1664861e04aa6ea6e9c05a3ecfa3d93dee5bbd919713828de3a54135f1a0d8ed Connect the argument parser to the command process.
    pub fn run(path: &Path, columns: usize, args: &[String]) -> i32 {
        let program = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("publish_pin.py");
        let width = columns.saturating_sub(2);
        let (result, status) = super::run_command(parse(path, args), |request| {
            publish_component(&mut CopierApi(execute), &request)
        });
        match result {
            super::RunResult::Help => println!("{}", help(program, width)),
            super::RunResult::Usage(reason) => {
                eprintln!("{}\n{program}: error: {reason}", usage(program, width))
            }
            super::RunResult::Published(commit) => println!("{commit}"),
            super::RunResult::Rejected(error) => eprintln!("{error}"),
        }
        status
    }
}

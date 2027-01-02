//! Recursive-descent parser for the surface syntax. See `docs/syntax.md`.
//!
//! It builds no trees: it records where each construct starts and ends
//! ([`Mark`]s), from which the lossless tree is built ([`crate::tree`]), and
//! the compiler's tree is lowered from that ([`crate::lower`]). It decides
//! only how the tokens group, from the tokens; checks on what has been
//! grouped, such as a parameter named twice, are the lowering's. (A few
//! still read the marks back to make a message or a choice, which breaks the
//! rule in [`crate::tree`]'s "Marks" until docs/proposals/parser-end-state.md's
//! T2 moves them to the lowering.)
//!
//! Layout rule: a declaration starts at column 0, and every following line
//! that is indented belongs to it. Definitions are `def` and `theorem`
//! headers with a `:=` body or arms (`parser/declarations.rs`).
//!
//! Blocks: an expression that starts on a new line is a block, whose lines
//! start at that line's column. Each line is a statement (`let x := e`, a local
//! `def` or `theorem`, with its arms indented further, or an
//! expression run for its effects) and the last is the result. Lines indented
//! further continue the line above. A line at the block's column right after
//! one ending in an operator (like `->`) continues it too.

use crate::ast::{Expr, MatchKind, Pattern};
use crate::lexer::{Tok, Token, Trivia};
use crate::lower::Lower;
use crate::negation::{
    argument_bang, argument_minus, argument_prefix, negative_numeral, opens_argument, opens_atom,
};
use crate::stack::StackLimit;
use crate::tree::{DeclMarks, Mark, NodeKind, Recovery, RecoveryPoint, SyntaxFile};
use crate::{Diagnostic, FileId, Span};

mod application;
mod atoms;
mod blocks;
mod collections;
mod cursor;
mod declarations;
mod effects;
mod entry;
mod failed_names;
mod forms;
mod lambdas;
mod matching;
mod names;
mod operators;
mod patterns;
mod quantifiers;
mod recovery;
mod sections;
mod type_decls;
use declarations::misplaced_attributes;

#[cfg(test)]
pub(crate) use entry::parse_with_tree;
pub use entry::{
    parse_expression, parse_expression_tree, parse_expression_within, parse_module,
    parse_module_and_tree, parse_module_recovering, parse_module_within, parse_namespace_line,
    parse_result_type_within, parse_tree,
};
pub(crate) use failed_names::{failed_names_in, failed_names_of, imported_names_of};

/// The parser's results box their error: with an unboxed `Diagnostic`,
/// every `Result<()>` would be as large as a `Diagnostic`, and each level
/// of a nested expression (`((…(0)…))`) holds several on the stack. When
/// b0f1a3ea (SW-914) grew `Diagnostic` from 96 to 112 bytes, each level took
/// about 350 bytes more and the bench's check-nested-parens (12,000
/// brackets) stopped parsing. An error happens
/// once per declaration at most, so the box costs nothing that matters.
type Result<T> = std::result::Result<T, Box<Diagnostic>>;

/// What the public functions return: the error unboxed.
type Parsed<T> = std::result::Result<T, Diagnostic>;

/// Bytes of stack the parser may use when the caller doesn't say: safe on a
/// 2 MiB thread (Rust's default for spawned threads and tests), like the
/// core's default `Limits`.
pub const DEFAULT_STACK: usize = 1536 * 1024;

/// The largest `n` in `Type n`: the kernel's top universe
/// (`stitchwort_core::MAX_LEVEL`, docs/core.md "Universes"; a core test
/// checks they agree). Far below `u32::MAX`, so no arithmetic on levels can
/// wrap (SW-902).
pub const MAX_UNIVERSE_LEVEL: u32 = 65535;

/// `E-RESOURCE`, from the parser or the lowering running out of stack at
/// `at`.
pub(super) fn nested_too_deeply(at: Span) -> Diagnostic {
    Diagnostic::resource(
        crate::Limit::Nesting,
        "ran out of resources: the program is nested too deeply to parse",
    )
    .with_label(at, "nested too deeply here")
    .with_note("this isn't a syntax error: there's a limit on how deeply expressions nest")
}

/// The name a name token holds, or "" for any other token.
fn name_text(token: &Token) -> &str {
    match &token.tok {
        Tok::Lower(text) | Tok::Upper(text) => text,
        _ => "",
    }
}

/// Whether an import item is `Type.method`: a type's name, a dot and a
/// function's, as in `import Fmt (Tok.within1)`.
pub fn extension_item(text: &str) -> bool {
    text.split_once('.').is_some_and(|(ty, method)| {
        ty.starts_with(|c: char| c.is_ascii_uppercase())
            && method.starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
            && !method.contains('.')
    })
}

/// The last part of a dotted name.
fn short_name(text: &str) -> &str {
    text.rsplit('.').next().unwrap_or(text)
}

/// That the name `token` isn't qualified: a binder, a field or a
/// constructor being declared has a short name.
fn unqualified(token: &Token) -> Result<()> {
    let text = name_text(token);
    if text.contains('.') {
        return Err(error(
            token.span,
            format!("`{text}` is a qualified name, which can't be used here"),
        )
        .with_note("only declarations and references can be qualified; write a short name")
        .into());
    }
    Ok(())
}

/// What the arms of a construct are, as far as telling one from another
/// construct's goes.
#[derive(Clone, Copy, PartialEq)]
enum Arms {
    /// A `match`'s, each of so many patterns.
    Patterns(usize),
    /// A `handle`'s or a `match reify`'s: `return x`, or an operation with its
    /// argument and the rest.
    Operations,
    /// A `match induct`'s: a case of the function, with its names.
    Cases,
}

/// What a lowering in the parser gave ([`Parser::lowered`]).
enum Lowered {
    Expr(Expr),
    Pattern(Pattern),
}

/// A line of a block, as far as the block needs to know: the last line
/// must be an expression.
enum Line {
    Expr,
    /// A `let`, at this keyword.
    Let(Span),
    /// A local definition, at its keyword.
    Def(Span),
}

/// The first attribute of a group, for messages about where attributes
/// can't go ([`declarations::misplaced_attributes`]).
pub(super) struct FirstAttribute {
    pub(super) name: String,
    pub(super) span: Span,
}

/// What the callers of the binder parsers check: the binder's first
/// attribute, whether it is `auto` and has no name, where its first name
/// is (past `auto`), and the tokens of its type and default value.
struct BinderRead {
    attribute: Option<FirstAttribute>,
    auto: bool,
    nameless: bool,
    first_name: Span,
    ty: (u32, u32),
    default: Option<(u32, u32)>,
}

/// The token range of each top-level declaration, in order: the column-0 split
/// the parser uses (attributes belong to the declaration after them). Together
/// the ranges cover `tokens`. Fails if the first token isn't at column 0.
pub fn decl_ranges(tokens: &[Token]) -> Parsed<Vec<std::ops::Range<usize>>> {
    let groups = split_decls(tokens).map_err(|d| *d)?;
    // The groups run to the end of `tokens`, so the first starts after
    // whatever precedes it.
    let mut start = tokens.len() - groups.iter().map(|group| group.len()).sum::<usize>();
    Ok(groups
        .into_iter()
        .map(|group| {
            let range = start..start + group.len();
            start = range.end;
            range
        })
        .collect())
}

fn split_decls(tokens: &[Token]) -> Result<Vec<&[Token]>> {
    if let Some(first) = tokens.first()
        && first.column != 0
    {
        return Err(error(
            first.span,
            "declarations must start at the beginning of a line",
        )
        .into());
    }
    // A token at column 0 starts a declaration, except:
    // - `:=`, which ends a header (`decreasing e` then `:=`,
    //   docs/proposals/well-founded-recursion.md §6.1), unless it is the
    //   file's first token: then it starts a group, whose parse reports that
    //   a declaration can't start with it (SW-1918, review F11);
    // - a token inside an open `@[`, so a group of attributes may close with
    //   `]` at column 0 (but a declaration's keyword still starts one, so an
    //   unclosed `@[` doesn't swallow the rest of the file);
    // - a `,` or closing bracket while any bracket of the declaration is
    //   still open, so a multi-line bracket may close (or continue with a
    //   comma) in column 0, however far left (docs/syntax.md, Brackets
    //   continue lines). A declaration's keyword in column 0 still starts a
    //   declaration, so an unclosed `{` doesn't swallow the rest of the file;
    // - the first token after a group that is only attributes so far: they
    //   belong to the next declaration (docs/syntax.md, Attributes).
    let mut starts: Vec<usize> = Vec::new();
    // Brackets open inside the current `@[`, counting its own `[`.
    let mut depth = 0usize;
    let mut opening = false;
    let mut attributes_only = false;
    // Brackets open in the current declaration, of any kind.
    let mut open_brackets = 0usize;
    for (i, token) in tokens.iter().enumerate() {
        if token.column == 0 && (token.tok != Tok::ColonEq || starts.is_empty()) {
            let keyword = matches!(
                token.tok,
                Tok::KwType
                    | Tok::KwInterface
                    | Tok::KwDef
                    | Tok::KwTheorem
                    | Tok::KwExport
                    | Tok::KwOpaque
                    | Tok::KwInstance
                    | Tok::KwAbility
                    | Tok::KwTest
                    | Tok::KwNamespace
                    | Tok::KwImport
            );
            let inside = depth > 0 || opening;
            let continues = open_brackets > 0
                && matches!(
                    token.tok,
                    Tok::Comma | Tok::RParen | Tok::RBracket | Tok::RBrace
                );
            if starts.is_empty()
                || (!inside && !attributes_only && !continues)
                || (inside && keyword)
            {
                starts.push(i);
                depth = 0;
                open_brackets = 0;
                opening = false;
                attributes_only = true;
            }
        }
        match token.tok {
            Tok::LParen | Tok::LBracket | Tok::LBrace => open_brackets += 1,
            Tok::RParen | Tok::RBracket | Tok::RBrace => {
                open_brackets = open_brackets.saturating_sub(1);
            }
            _ => {}
        }
        match token.tok {
            Tok::At if depth == 0 => opening = true,
            Tok::LParen | Tok::LBracket | Tok::LBrace if depth > 0 || opening => {
                depth += 1;
                opening = false;
            }
            Tok::RParen | Tok::RBracket | Tok::RBrace if depth > 0 => depth -= 1,
            _ if depth == 0 => {
                attributes_only = false;
                opening = false;
            }
            _ => {}
        }
    }
    let mut groups = Vec::new();
    for (n, &start) in starts.iter().enumerate() {
        let end = starts.get(n + 1).copied().unwrap_or(tokens.len());
        groups.push(&tokens[start..end]);
    }
    Ok(groups)
}

/// The parser's modes: the state that says how the tokens ahead are read
/// (which ones end the current construct), as opposed to where the parser
/// is. Each construct that sets one saves the old value and puts it back
/// when it finishes. A recovery point snapshots them all ([`Snapshot`]),
/// since a construct that fails doesn't put back what it set
/// (docs/proposals/syntax-error-recovery.md §2.5).
#[derive(Clone, Copy, Debug, Default)]
struct Modes {
    /// Whether the item being parsed is in a list literal's brackets, for the
    /// bare-`..` error's note.
    in_list: bool,
    /// Inside a block: its column. A token starting a line at or left of it
    /// ends the current statement, so `peek` doesn't see it.
    limit: Option<u32>,
    /// The token starting the current statement, which `limit` doesn't stop.
    allow: Option<usize>,
    /// The steps of the innermost `calc` the parser is inside, if any: which
    /// lines starting with `_` are its steps, not an argument of the line
    /// before ([`Parser::starts_calc_step`]).
    calc_steps: Option<CalcSteps>,
    /// While a `rewrite` rule or target is being parsed: the token it starts
    /// at. A `then` outside brackets ends it, and so does an `in`, so that
    /// the old spelling `rewrite h in t` gets an error naming `then`.
    rewrite_rule: Option<usize>,
    /// While an arm's guard is being parsed: the token it starts at. A `=>`
    /// outside brackets ends it, so `| x if flag => e` is not a lambda.
    guard_start: Option<usize>,
    /// Whether an `at` outside brackets, after the first token, ends the
    /// `rewrite` rule too: true for a rule, false for the target after `at`.
    rewrite_at: bool,
    /// While a `let`'s value is being parsed: the token the `let` starts
    /// at. A `;` outside brackets opened since ends the value (the
    /// expression `let`'s body follows it), so it doesn't start a sequence
    /// `a; b` (SW-888). A block resets it.
    let_value: Option<usize>,
    /// The first token of the list item being read: an `if` there may be a
    /// guarded item, `if c => x`, so its condition stops at a `=>` outside
    /// brackets, as a guard's does. A nested `if` starts at another token.
    item_start: Option<usize>,
    /// The first token of a guarded item's own item, so that `if c => if d
    /// => x` can be told from `if c => if d then x else y`.
    guard_item_start: Option<usize>,
    /// Whether the parser is in a top-level definition's body, where it
    /// recovers from syntax errors (docs/proposals/syntax-error-recovery.md
    /// §2.2): elsewhere, as in a header or a data type, an error still
    /// fails the declaration whole.
    recover: bool,
    /// The token of a method section that starts an expression, `.f x + 1`,
    /// which the expression's parser marks as the `Section` once it has
    /// read the whole expression it takes (D1192), so the application at
    /// the section's head doesn't. Only the application starting at this
    /// token reads it, before reading anything, so it is never put back: a
    /// value left from an expression already read names a token behind the
    /// parser.
    section_head: Option<usize>,
    /// The token of a method section that a composition after it has
    /// already ended (`.name ∘ parse`, [`Parser::compose_chain`]), so the
    /// expression's parser doesn't mark the whole expression as the
    /// section.
    section_closed: Option<usize>,
    /// The first token of the current line of a block that has lines after
    /// it ([`Parser::block`] with `many`): an `if` starting there may leave
    /// out its `else`, as an `if` line (docs/proposals/early-exit.md §5.1).
    block_line: Option<usize>,
}

/// Where the steps of a `calc` stand.
#[derive(Clone, Copy, Debug)]
enum CalcSteps {
    /// No step has been read yet: the first `_` that starts a line is one.
    Unread,
    /// The column of the first step's `_`, and how many brackets were open
    /// there (as [`Parser::depth_before`] counts them).
    At { column: u32, depth: i32 },
}

/// What a recovery point restores before it carries on past an error
/// ([`Parser::recover_to`]): the modes. The position isn't in it, since
/// recovery only moves forward; marks recorded since stay, as finished
/// constructs inside the skipped tokens, and nest in the `Error` node the
/// recovery point marks from where the construct that failed started.
#[derive(Clone, Copy, Debug)]
struct Snapshot {
    modes: Modes,
}

struct Parser<'t> {
    tokens: &'t [Token],
    /// The source the tokens were lexed from: an operator's span reads its
    /// spelling from here, since `∉` and `!in` share a token (SW-5400).
    source: &'t str,
    pos: usize,
    file: FileId,
    eof: u32,
    modes: Modes,
    /// Whether this is a lone expression (`parse_expression`, for the REPL
    /// and `--at`) rather than a declaration in a file: then the end of the
    /// text is the end of the input, not of the declaration.
    expression: bool,
    /// For each opening bracket (`(`, `[`, `{`), the index of its partner,
    /// and `NO_PARTNER` for every other token and for unmatched brackets.
    /// Built once per declaration, so that skipping a bracketed group is one
    /// lookup (the lambda scan and `is_pi_binder`).
    matching: Vec<u32>,
    /// For each token index `i` up to the token count, the brackets opened
    /// and not closed by the tokens before `i` (openers minus closers, so it
    /// can go negative, and counts unmatched brackets too). Built once per
    /// declaration: the layout checks run on every peek of a line start, so
    /// counting from the declaration's start each time was quadratic.
    depth_before: Vec<i32>,
    /// How deep the recursion may go.
    stack: StackLimit,
    /// Set by recovery before a top-level `def` or `theorem`, which takes
    /// it: that definition sets `header_kept` once its header has parsed
    /// and its body starts.
    keep_header: bool,
    /// Whether the top-level definition being parsed has a whole header
    /// and a body after it, if `keep_header` asked: then if the body
    /// doesn't parse, the declaration keeps its signature
    /// (docs/proposals/tests-with-errors.md §3.3).
    header_kept: bool,
    /// The constructs finished so far, in the order they finished, for the
    /// lossless tree (`crate::tree`, "Marks").
    marks: Vec<Mark>,
    /// The syntax errors recovered from so far, in the order met. The entry
    /// points that give one error fail on any, as they do on an error that
    /// unwinds ([`Parser::strict`]).
    errors: Vec<Diagnostic>,
    /// Where each error in [`Self::errors`] was recovered from, and how: a
    /// declaration with any is failed ([`crate::tree::Node::recoveries`]).
    recovered: Vec<Recovery>,
    /// The token position of the last R1 gap ([`Self::ran_out`]): a
    /// bracket whose contents ran out there and has read nothing since was
    /// left open ([`Self::close_bracket`]).
    ran_out_at: Option<usize>,
    /// While the body of an arm is parsed: what the arms beside it are, and
    /// the bracket depth they are at, for a note on an arm that belongs to a
    /// `match` in the body instead.
    arm_around: Option<(Arms, i32)>,
    /// The last `rewrite` that read more than one rule: its token, the last
    /// comma between its rules, and the position after them
    /// ([`Self::field_read_as_rule`]).
    rules_read: Option<(usize, usize, usize)>,
    /// The last `rewrite` target inside brackets with a comma after it: the
    /// `at`'s token and the comma ([`Self::rule_after_target`]).
    target_read: Option<(usize, usize)>,
    /// The last `cases` with no `then` after its names: its token, and the
    /// position after the names ([`Self::cases_of_expression`]).
    cases_read: Option<(usize, usize)>,
}

/// What to write where an arm belongs to a `match` in the arm before it and
/// was meant for the `match` around both.
pub const NESTED_MATCH_NOTE: &str = "an arm belongs to the nearest `match` before it that isn't in \
     brackets: put the inner `match` in brackets, `(match … with …)`, or write its arms on lines \
     of their own, further in than the outer `match`'s";

/// The note for an arm such as `| [], _ | _, [] =>`, whose `|` was meant to
/// separate `rows`, each a pattern for every column of the `match`.
fn rows_note(rows: &[String]) -> String {
    let arms: Vec<String> = rows.iter().map(|row| format!("`| {row} => …`")).collect();
    format!(
        "a `|` inside an arm is between patterns for one value, so this isn't read as {} cases: \
         write an arm for each with the same body, {}",
        rows.len(),
        arms.join(", "),
    )
}

/// [`rows_note`] for an arm of a definition, whose `patterns` were read as they
/// are written; `None` if its `|`s don't make rows of `columns` patterns.
#[cold]
pub fn or_rows_note(patterns: &[crate::ast::Pattern], columns: usize) -> Option<String> {
    use crate::ast::Pattern;
    let mut rows: Vec<Vec<String>> = vec![Vec::new()];
    for pattern in patterns {
        let alternatives = match pattern {
            Pattern::Or(alternatives, _) => alternatives.as_slice(),
            one => std::slice::from_ref(one),
        };
        for (i, one) in alternatives.iter().enumerate() {
            if i > 0 {
                rows.push(Vec::new());
            }
            rows.last_mut().expect("one at least").push(one.shown());
        }
    }
    let rows_of_columns = rows.len() > 1 && rows.iter().all(|row| row.len() == columns);
    let rows: Vec<String> = rows.iter().map(|row| row.join(", ")).collect();
    rows_of_columns.then(|| rows_note(&rows))
}

const NO_PARTNER: u32 = u32::MAX;

/// The message for a computation type written where an expression is read,
/// `a => {Partial} a`, so that its braces are a record.
pub const ROW_AS_RECORD: &str =
    "a computation type can't stand on its own here: these braces are read as a record";

/// How to write what [`ROW_AS_RECORD`] was about.
pub const ROW_AS_RECORD_NOTE: &str = "an ability row is written only on a result type, after `→` or \
     a definition's `:`; for a type of computations, take `()`: `() → {Partial} Nat`, with your \
     abilities and result type";

/// Whether the `{` at `tokens[open]`, where a result type starts (after a
/// declaration's `:` or an arrow), is a record literal or update rather
/// than an ability row (SW-1015): a theorem's statement may start with one,
/// `{ p | x = 3 }.x = 3`. A row is always followed by its type, and holds
/// only abilities and a row variable, never an `=` outside brackets. So the
/// braces are a record when they hold such an `=` (`{ id = 2 }`,
/// `{ p | x = 3 }`), or when they don't start with an ability's name and
/// what follows them can't start a type (`{ p | x }.x`, `{} = r`). A row
/// missing its type (`{IO} :=`) is still read as a row, and reported as one,
/// and so is a record type (`{ name: Nat }`), which `row` explains can't be
/// written there. The parser and the formatter (which spaces a row's braces
/// tightly) both ask this.
pub fn record_braces(tokens: &[Token], open: usize) -> bool {
    let first = tokens.get(open + 1).map(|t| &t.tok);
    if matches!(first, Some(Tok::Lower(_)))
        && tokens.get(open + 2).map(|t| &t.tok) == Some(&Tok::Colon)
    {
        return false;
    }
    let mut depth = 0usize;
    let mut close = None;
    for (i, token) in tokens.iter().enumerate().skip(open + 1) {
        match token.tok {
            Tok::Equals if depth == 0 => return true,
            Tok::LParen | Tok::LBracket | Tok::LBrace => depth += 1,
            Tok::RParen | Tok::RBracket | Tok::RBrace if depth > 0 => depth -= 1,
            Tok::RBrace => {
                close = Some(i);
                break;
            }
            _ => {}
        }
    }
    let Some(close) = close else {
        return false;
    };
    if matches!(first, Some(Tok::Upper(_))) {
        return false;
    }
    tokens
        .get(close + 1)
        .is_some_and(|t| !(opens_atom(&t.tok) || matches!(t.tok, Tok::TypeU | Tok::Prop)))
}

/// For each opening bracket in `tokens`, the index of its closing partner.
/// The table is its own stack: while an opener is unmatched its entry holds
/// the opener below it, so there is a single allocation (the nesting
/// benchmarks' allocation and heap counts depend on that).
fn match_brackets(tokens: &[Token]) -> Vec<u32> {
    let mut matching = vec![NO_PARTNER; tokens.len()];
    let mut top = NO_PARTNER;
    for (i, token) in tokens.iter().enumerate() {
        match token.tok {
            Tok::LParen | Tok::LBracket | Tok::LBrace => {
                matching[i] = top;
                top = i as u32;
            }
            Tok::RParen | Tok::RBracket | Tok::RBrace => {
                if top == NO_PARTNER {
                    continue;
                }
                let want = match token.tok {
                    Tok::RParen => Tok::LParen,
                    Tok::RBracket => Tok::LBracket,
                    _ => Tok::LBrace,
                };
                if tokens[top as usize].tok == want {
                    let below = matching[top as usize];
                    matching[top as usize] = i as u32;
                    top = below;
                }
            }
            _ => {}
        }
    }
    // Openers never closed: forget the links.
    while top != NO_PARTNER {
        let below = matching[top as usize];
        matching[top as usize] = NO_PARTNER;
        top = below;
    }
    matching
}

/// `depth_before` for `tokens`: entry `i` is the bracket depth just before
/// token `i`, and the last entry the depth after all of them.
fn depths_before(tokens: &[Token]) -> Vec<i32> {
    let mut depths = Vec::with_capacity(tokens.len() + 1);
    let mut depth = 0i32;
    for token in tokens {
        depths.push(depth);
        match token.tok {
            Tok::LBracket | Tok::LParen | Tok::LBrace => depth += 1,
            Tok::RBracket | Tok::RParen | Tok::RBrace => depth -= 1,
            _ => {}
        }
    }
    depths.push(depth);
    depths
}

/// A `Diagnostic` for a chain of comparisons that isn't allowed: `first`
/// says why it started a chain, `at` why it can't go on.
fn chain_error(
    (first, first_label): (Span, &str),
    (at, at_label): (Span, &str),
    message: String,
    note: impl Into<String>,
) -> Box<Diagnostic> {
    Box::new(
        Diagnostic::error("E-COMPARISON-CHAIN", message)
            .with_label(first, first_label)
            .with_label(at, at_label)
            .with_note(note.into()),
    )
}

/// How a comparison operator is written in a suggestion.
fn written(tok: Option<&Tok>) -> &'static str {
    match tok {
        Some(Tok::Lt) => "<",
        Some(Tok::Le) => "<=",
        Some(Tok::Gt) => ">",
        Some(Tok::Ge) => ">=",
        Some(Tok::Equals) => "=",
        Some(Tok::EqEq) => "==",
        Some(Tok::NotEq) => "!=",
        _ => "<",
    }
}

fn describe(tok: &Tok) -> String {
    match tok {
        Tok::Lower(s) | Tok::Upper(s) => format!("`{s}`"),
        Tok::Num(n) => format!("`{n}`"),
        Tok::Float(text) => format!("`{text}`"),
        Tok::Str(s) => format!("`\"{s}\"`"),
        Tok::StrStart(_) | Tok::StrMid(_) | Tok::StrEnd(_) => "a text literal".into(),
        Tok::InterpOpen => "`${`".into(),
        Tok::InterpClose => "`}` closing a `${…}`".into(),
        Tok::Char(c) => format!("`'{c}'`"),
        Tok::KwTest => "`test`".into(),
        Tok::KwInterface => "`interface`".into(),
        Tok::KwInstance => "`instance`".into(),
        Tok::KwType => "`type`".into(),
        Tok::KwTheorem => "`theorem`".into(),
        Tok::KwDef => "`def`".into(),
        Tok::KwExport => "`export`".into(),
        Tok::TypeU => "`Type`".into(),
        Tok::Prop => "`Prop`".into(),
        Tok::LParen => "`(`".into(),
        Tok::RParen => "`)`".into(),
        Tok::LBracket => "`[`".into(),
        Tok::RBracket => "`]`".into(),
        Tok::Comma => "`,`".into(),
        Tok::Semi => "`;`".into(),
        Tok::Colon => "`:`".into(),
        Tok::ColonEq => "`:=`".into(),
        Tok::Equals => "`=`".into(),
        Tok::Arrow => "`->`".into(),
        Tok::Pipe => "`|`".into(),
        Tok::Plus => "`+`".into(),
        Tok::PlusPlus => "`++`".into(),
        Tok::Underscore => "`_`".into(),
        Tok::Question => "`?`".into(),
        Tok::Minus => "`-`".into(),
        Tok::Star => "`*`".into(),
        Tok::Slash => "`/`".into(),
        Tok::Percent => "`%`".into(),
        Tok::NotEq => "`!=`".into(),
        Tok::AndAnd => "`&&`".into(),
        Tok::OrOr => "`||`".into(),
        Tok::PipeGt => "`|>`".into(),
        Tok::KwAbility => "`ability`".into(),
        Tok::KwWhere => "`where`".into(),
        Tok::KwHandle => "`handle`".into(),
        Tok::KwWith => "`with`".into(),
        Tok::KwMatch => "`match`".into(),
        Tok::KwReturn => "`return`".into(),
        Tok::KwLet => "`let`".into(),
        Tok::KwImport => "`import`".into(),
        Tok::KwInclude => "`include`".into(),
        Tok::KwNamespace => "`namespace`".into(),
        Tok::KwByWalking => "`byWalking`".into(),
        Tok::KwByFacts => "`byFacts`".into(),
        Tok::KwCalc => "`calc`".into(),
        Tok::KwRewrite => "`rewrite`".into(),
        Tok::KwArithmetic => "`arithmetic`".into(),
        Tok::KwAlgebra => "`algebra`".into(),
        Tok::KwCases => "`cases`".into(),
        Tok::KwDecreasing => "`decreasing`".into(),
        Tok::KwOpaque => "`opaque`".into(),
        Tok::KwUnfolding => "`unfolding`".into(),
        Tok::LBrace => "`{`".into(),
        Tok::RBrace => "`}`".into(),
        Tok::FatArrow => "`=>`".into(),
        Tok::EqEq => "`==`".into(),
        Tok::Lt => "`<`".into(),
        Tok::Le => "`<=`".into(),
        Tok::Gt => "`>`".into(),
        Tok::Ge => "`>=`".into(),
        Tok::Bang => "`!`".into(),
        Tok::KwIn => "`in`".into(),
        Tok::NotIn => "`!in`".into(),
        Tok::Subset => "`⊆`".into(),
        Tok::Superset => "`⊇`".into(),
        Tok::Union => "`∪`".into(),
        Tok::Intersect => "`∩`".into(),
        Tok::Iff => "`<->`".into(),
        Tok::Compose => "`<<`".into(),
        Tok::ComposeForward => "`>>`".into(),
        Tok::LeftArrow => "`<-`".into(),
        Tok::KwExists => "`exists`".into(),
        Tok::KwForall => "`forall`".into(),
        Tok::KwFor => "`for`".into(),
        Tok::KwIf => "`if`".into(),
        Tok::KwThen => "`then`".into(),
        Tok::KwElse => "`else`".into(),
        Tok::Dot => "`.`".into(),
        Tok::DotDot => "`..`".into(),
        Tok::DotDotLt => "`..<`".into(),
        Tok::DotDotEq => "`..=`".into(),
        Tok::At => "`@[`".into(),
    }
}

/// `E-PARSE`: `∘` (or `<<`) and `>>` in one chain without brackets, the
/// first at `first` (`backward` if it is `∘`), the second at `here`.
#[cold]
#[inline(never)]
fn mixed_composition(first: Span, backward: bool, here: Span) -> Diagnostic {
    let (first_label, here_label) = if backward {
        ("this composes right to left", "and this left to right")
    } else {
        ("this composes left to right", "and this right to left")
    };
    Diagnostic::error("E-PARSE", "`∘` and `>>` can't be mixed without brackets")
        .with_label(first, first_label)
        .with_label(here, here_label)
        .with_note(
            "write the chain in one direction, `h ∘ g ∘ f` or `f >> g >> h`, or bracket a \
             part: `h ∘ (f >> g)`",
        )
}

/// `E-PARSE`: a lambda's parameter with a default value.
fn lambda_default(default: Span) -> Diagnostic {
    error(default, declarations::DEFAULT_PLACES).with_note(
        "a lambda has no declaration to keep a default with: define the function with `def` \
         to give its parameters defaults",
    )
}

/// `E-PARSE`: a lambda written with a result type, `(x: A): B => body`.
fn lambda_result_type(colon: Span) -> Diagnostic {
    error(colon, "a lambda doesn't take a result type").with_note(
        "write the parameters' types only, `(x: A) => body`; to give the result's type too, \
         annotate the body, `(x: A) => (body: B)`, or the `let`, `let f: A → B := x => body`",
    )
}

/// `rewrite h at then t`: the `at` after a rule starts the hypothesis to
/// rewrite, so a hypothesis called `at` can't be an argument of the rule.
fn rewrite_at_without_target(at: Span) -> Diagnostic {
    error(
        at,
        "`at` after a `rewrite` rule names the hypothesis to rewrite, but no hypothesis follows it",
    )
    .with_note(
        "`at` is reserved after a rule, so a hypothesis called `at` can't be passed to the rule: \
         give the hypothesis another name",
    )
}

/// `rewrite f at, h`: an `at` where a rule's argument was meant, with nothing
/// after it that could be a hypothesis.
fn rewrite_at_as_name(at: Span) -> Diagnostic {
    error(
        at,
        "`at` after a `rewrite` rule names the hypothesis to rewrite, so it can't be a rule's \
         argument here",
    )
    .with_note(
        "`at` is reserved after a rule (`rewrite p, q at h then …`). To pass a variable called \
         `at` to a rule, write it in brackets, `(at)`, or give the variable another name",
    )
}

/// `rewrite f at b, h`: a comma after the hypothesis to rewrite, which ends
/// the rules.
fn rewrite_rule_after_target(at: Span, comma: Span) -> Diagnostic {
    error(
        comma,
        "a `rewrite`'s rules all come before `at`, and one hypothesis after it: \
         `rewrite p, q at h then …`",
    )
    .with_label(at, "this `at` starts the hypothesis to rewrite")
    .with_note(
        "if `at` here is a variable passed to the rule, write it in brackets, `(at)`, or give \
         the variable another name",
    )
}

/// `rewrite h in t` or `cases in t`: the spelling before `then` replaced
/// `in` there (D3648), so `in` is only membership.
fn old_in(at: Span, construct: &str) -> Diagnostic {
    error(at, format!("write `then`, not `in`, after `{construct}`")).with_note(format!(
        "the proof that follows a `{construct}` comes after `then`: `{construct} … then t`; \
         `in` is only a membership test"
    ))
}

/// The keywords that start a proof term running to the end of the expression
/// (`byFacts`, `byWalking`, `rewrite`, `calc`), which can't be a bare
/// argument. `cases` and the closed ones (`arithmetic`, `algebra`) can.
fn is_proof_word(tok: &Tok) -> bool {
    matches!(
        tok,
        Tok::KwByFacts | Tok::KwByWalking | Tok::KwRewrite | Tok::KwCalc
    )
}

/// An `E-PARSE` error at `span`, labelled `here`: the message already says
/// what went wrong, and repeating it under the caret adds nothing.
/// The note for a bounded `∀` or `∃` followed by `->`.
const BOUNDED_ARROW: &str = "a bounded binder is followed by `=>` too, as every quantifier's \
                             parameters are: `∀ (x ∈ xs) => P`; `->` is the arrow inside its body";

pub(crate) fn error(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::error("E-PARSE", message).with_label(span, "here")
}

#[cfg(test)]
mod tests;

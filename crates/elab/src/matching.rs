//! `match` expressions (docs/proposals/syntax-conveniences.md §4).
//!
//! Two translations. A `match` that is the whole right-hand side of an
//! equation (or of an alternative of such a `match`), on unnamed variables
//! of the equation, is compiled into the enclosing case tree ([`in_tree`],
//! §4.3). Any other is elaborated where it is, as a case tree over the
//! variables in scope, and lifted into a generated definition
//! `owner.%matchN` (`lift.rs`, §4.4).
//!
//! A lifted `match` matches variables. A scrutinee that isn't an unnamed
//! variable of the context (an expression, a named one `h : e`, or a
//! variable a case split has already replaced) is *generalised*: a new
//! variable `s` is bound for it, occurrences of the expression in the
//! expected type and in the types of variables in scope are replaced by `s`
//! (the occurrence test, [`Generalise`]), and those variables get copies,
//! bound after `s` with the replaced types, that the alternatives see
//! instead. The call passes the expression for `s` and the original
//! variables for their copies. A named scrutinee also binds its equation
//! `h : e = s`, after the copies, passed `byComputing`.

use std::rc::Rc;

use crate::check::{quote_internal, quote_unfolded};
use crate::kernel;
use crate::known_arms::{Fate, undone_if_failed};
use stitchwort_core::budget::ResourceError;
use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::value::{Head, proof_field, proof_param, quote_at_most};
use stitchwort_core::{DataId, DefId, Ev, Name, Term, Value, pretty};
use stitchwort_syntax::ast::{self, Alt, Expr, MatchKind, Pattern, Scrutinee};
use stitchwort_syntax::{Diagnostic, DidNotApply, Kind};

use crate::check::{Ctx, Result, infer, insert};
use crate::closed_arms::Way;
use crate::lift::{self, Draft};
use crate::signature_types::Signed;
use crate::trace::case_phase;
use crate::{Row, check_tree_here};

mod as_written;
mod fields;
mod laws_first;
pub(crate) mod near;
mod one_by_one;
mod untouched;
pub(crate) use as_written::{
    Outcome as AsWritten, note_kept as note_kept_as_written, report_transport, transport_target,
};
pub(crate) use untouched::{certainly, holds_unknown, mentions};

fn parts(expr: &Expr) -> (&[Scrutinee], &[Alt], stitchwort_syntax::Span, MatchKind) {
    let Expr::Match {
        scrutinees,
        alts,
        span,
        kind,
    } = expr
    else {
        unreachable!("only called on a `match`")
    };
    (scrutinees, alts, *span, *kind)
}

/// The variables of `term`, by level, but not those an unknown in it is only
/// applied to because they are in scope.
pub(crate) fn known_levels(term: &Term, level: usize) -> Vec<usize> {
    near::known_levels(term, level)
}

/// A `match` where no type is expected: its type is a new unknown, which the
/// first alternative usually determines.
pub(crate) fn infer_match(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    let _scope = stitchwort_core::open_counts::scope("match");
    let goal = cx.eval(&unknown_type(cx, expr))?;
    crate::effects::note_unjudged_type(cx, expr, &goal)?;
    let whole = crate::row_joins::Whole::Other;
    crate::both_branches::match_told(
        cx,
        (expr, None, false),
        |cx| {
            crate::row_joins::check_joining(cx, expr.span(), whole, goal, |cx, goal| {
                check_match(cx, expr, goal)
            })
        },
        &mut |cx, other| crate::check::infer(cx, other).map(|(term, _)| term),
    )
}

/// A new unknown for the type of a `match` where none is expected. It can't
/// depend on the variables matched: a split doesn't refine it, so each
/// alternative's type is compared with the same one (§4.4, "when the
/// `match` isn't checked against a type").
pub(crate) fn unknown_type(cx: &Ctx, expr: &Expr) -> Term {
    let (scrutinees, _, _, _) = parts(expr);
    let matched: Vec<usize> = scrutinees.iter().filter_map(|s| variable(cx, s)).collect();
    let mut ty = Term::Meta(cx.metas().new_meta(cx.span));
    for (level, value) in cx.env.iter().enumerate() {
        if is_var(value, level) && !matched.contains(&level) {
            ty = Term::app(ty, Term::Var(cx.level() - 1 - level));
        }
    }
    crate::check::note_param_origin(
        cx,
        &ty,
        &"type".into(),
        "the type of this `match`, not worked out from its arms".into(),
    );
    ty
}

pub(crate) fn is_var(value: &Value, level: usize) -> bool {
    matches!(value, Value::Neutral(Head::Var(l, _, _), s) if *l == level && s.is_empty())
}

/// The variable an unnamed scrutinee names, if it's one a case split hasn't
/// replaced.
fn variable(cx: &Ctx, s: &Scrutinee) -> Option<usize> {
    if s.name.is_some() {
        return None;
    }
    let Expr::Var(x) = &s.expr else {
        return None;
    };
    let level = cx.lookup(&x.text)?;
    cx.e.note_local(cx, x, &cx.types[level]);
    is_var(&cx.env[level], level).then_some(level)
}

/// The variables a tuple scrutinee is built from, in order, if all of them
/// are local variables: `(a, b, c)` is `(a, (b, c))`, a variable then the
/// rest.
fn tuple_names(cx: &Ctx, expr: &Expr) -> Option<Vec<String>> {
    if !matches!(expr, Expr::Tuple(..)) {
        return None;
    }
    let local = |e: &Expr| match e {
        Expr::Var(x) if cx.lookup(&x.text).is_some() => Some(x.text.to_string()),
        _ => None,
    };
    let mut names = Vec::new();
    let mut part = expr;
    while let Expr::Tuple(first, rest, _) = part {
        names.push(local(first)?);
        part = rest;
    }
    names.push(local(part)?);
    Some(names)
}

/// The names of the variables `term` has free, in the order they occur.
fn free_variable_names(cx: &Ctx, term: &Term) -> Vec<String> {
    let mut levels: Vec<usize> = Vec::new();
    for (t, binders) in term.subterms() {
        let Term::Var(i) = t else {
            continue;
        };
        // `i` counts the binders it is under; what's left is a variable of
        // the context.
        let Some(root) = i.checked_sub(binders) else {
            continue;
        };
        let Some(level) = cx.level().checked_sub(1 + root) else {
            continue;
        };
        if level < cx.level() && !levels.contains(&level) {
            levels.push(level);
        }
    }
    levels
        .into_iter()
        .filter_map(|level| cx.name_of_level(level).map(str::to_string))
        .collect()
}

/// Records a lifted `match` whose scrutinee isn't a plain variable, for a
/// termination error inside it to explain: the recursion can't see that the
/// pieces its patterns bind came from the variables it was built from
/// (SW-941, SW-4803). A tuple of variables is recorded as such, for wording
/// of its own; anything else computed is recorded with the variables it
/// mentions.
fn note_computed_match(cx: &Ctx, s: &Scrutinee, term: &Term, span: stitchwort_syntax::Span) {
    // A plain variable is what the note suggests; there is nothing to say.
    if let Expr::Var(x) = &s.expr
        && cx.lookup(&x.text).is_some()
    {
        return;
    }
    let (shown, names, tuple) = match tuple_names(cx, &s.expr) {
        Some(names) => (format!("({})", names.join(", ")), names, true),
        None => {
            let names = free_variable_names(cx, term);
            if names.is_empty() {
                return;
            }
            (pretty::term(&cx.g(), &cx.names, term), names, false)
        }
    };
    let mut log = cx.e.decl.computed_matches.borrow_mut();
    if !log.iter().any(|m| m.span == span) {
        log.push(crate::state::ComputedMatch {
            span,
            shown,
            names,
            tuple,
        });
    }
}

fn motive_error(span: stitchwort_syntax::Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::match_motive(message)
        .with_label(span, "this `match`")
        .with_note(
            "a top-level helper with a written signature can always do what this `match` \
             would: define one and call it",
        )
}

/// A `match` compiled ([`compile`]): its case tree, and the rows and
/// column types it was compiled from, for `W-UNREACHABLE` to compile it
/// again without some arms (`crate::deletable`).
struct Compiled<'a> {
    tree: crate::Tree<'a>,
    rows: Vec<Row<'a>>,
    types: Vec<Option<Value>>,
}

impl<'a> Compiled<'a> {
    fn recheck<'r>(
        &'r self,
        columns: &'r [usize],
        span: stitchwort_syntax::Span,
        start: usize,
        goal: &'r Value,
    ) -> crate::Recheck<'r, 'a> {
        crate::Recheck {
            rows: &self.rows,
            columns,
            types: &self.types,
            skip: 0,
            span,
            start,
            goal,
        }
    }
}

/// Compiles the alternatives into a case tree on `columns`. `absurd` are
/// rows with no right-hand side, whose `()` patterns say a type has no
/// values (only the compiler writes them: `reify.rs`).
fn compile<'a>(
    cx: &Ctx,
    alts: &'a [Alt],
    absurd: &'a [Vec<Pattern>],
    columns: &[usize],
    span: stitchwort_syntax::Span,
    kind: MatchKind,
) -> Result<Compiled<'a>> {
    let absurd_rows = absurd.iter().map(|pats| Row {
        pats: pats.iter().map(std::borrow::Cow::Borrowed).collect(),
        aliases: Vec::new(),
        texts: Vec::new(),
        written: crate::written_names(pats),
        binders: Vec::new(),
        rhs: None,
        span,
        alternatives: Vec::new(),
        guard: None,
        unsplit: Vec::new(),
    });
    let rows: Vec<Row> = alts
        .iter()
        .map(|alt| Row {
            pats: crate::row_patterns(&alt.patterns, alt.body.is_some()),
            aliases: Vec::new(),
            texts: Vec::new(),
            written: crate::written_names(&alt.patterns),
            binders: Vec::new(),
            rhs: alt.body.as_ref(),
            span: alt.span,
            alternatives: Vec::new(),
            guard: alt.guard.as_ref(),
            unsplit: Vec::new(),
        })
        .chain(absurd_rows)
        .collect();
    let types: Vec<Option<Value>> = columns
        .iter()
        .map(|&l| crate::reading::variable_as_written(cx, l, &cx.types[l]).map(Some))
        .collect::<crate::check::Result<_>>()?;
    let tree = (cx.e.compile_top(cx, &rows, columns, &types, 0, span))
        .map_err(|d| match kind {
            MatchKind::Match | MatchKind::Clause => cx.e.with_nested_arm(d, &rows, 0, span),
            _ => d,
        })
        .map_err(|d| in_context(cx, d, kind, first_patterns(alts), columns))?;
    cx.e.warn_redundant(&rows[..alts.len()], &tree, kind == MatchKind::LetElse);
    Ok(Compiled { tree, rows, types })
}

/// The first alternative's patterns: a refutable `let`'s or lambda's.
fn first_patterns(alts: &[Alt]) -> &[Pattern] {
    alts.first().map_or(&[], |alt| &alt.patterns)
}

/// `body`, the checking of the alternatives `alts` of a `match` of `kind`
/// on `columns`, with [`in_context`] as its error frame (D2091): a coverage
/// error inside it, also from a check that waits and fails later, is worded
/// as the construct words it.
fn in_alternatives<T>(
    cx: &mut Ctx,
    kind: MatchKind,
    alts: &[Alt],
    columns: &[usize],
    body: impl FnOnce(&mut Ctx) -> Result<T>,
) -> Result<T> {
    crate::queue::framed(cx, body, |_| AltsFrame {
        kind,
        patterns: first_patterns(alts).to_vec(),
        columns: columns.to_vec(),
    })
}

/// A `match`'s alternatives, as an error frame ([`in_alternatives`]).
struct AltsFrame {
    kind: MatchKind,
    patterns: Vec<Pattern>,
    columns: Vec<usize>,
}

impl crate::queue::ErrorFrame for AltsFrame {
    fn map(&self, cx: &mut Ctx, d: Diagnostic) -> Diagnostic {
        in_context(cx, d, self.kind, &self.patterns, &self.columns)
    }
}

/// A coverage error as the construct being matched words it: the same for
/// the errors found while the alternatives are compiled and for the
/// indexed-family check made as they are checked (`families::case_branch`).
/// Anything but a missing case is left as it is.
fn in_context(
    cx: &Ctx,
    d: Diagnostic,
    kind: MatchKind,
    patterns: &[Pattern],
    columns: &[usize],
) -> Diagnostic {
    if matches!(kind, MatchKind::Let | MatchKind::Lambda)
        && matches!(d.kind, Kind::UnknownName | Kind::NotAConstructor)
    {
        return capital_bound(cx, d, kind, patterns);
    }
    if d.code != "E-NONEXHAUSTIVE" || d.missing_words().is_none() {
        return d;
    }
    match kind {
        MatchKind::Match | MatchKind::Clause | MatchKind::LetElse => {
            let mut d = d;
            d.message = (d.message).replace("no arm matches", "no arm of this `match` matches");
            d.clear_missing_words();
            d
        }
        // The hidden last alternative of the others covers whatever is left.
        MatchKind::ClauseSome | MatchKind::ClauseMatches => d,
        MatchKind::Let | MatchKind::ClauseArgument | MatchKind::Lambda | MatchKind::Generator => {
            refutable(cx, &d, kind, patterns, columns)
        }
    }
}

/// `let T := e`, `let (A, b) := e` or `(A, b) => …`: a capitalised name alone is
/// a constructor pattern, so the error for there being no such constructor says
/// why it was read as one, of every such name in the pattern.
#[cold]
fn capital_bound(cx: &Ctx, mut d: Diagnostic, kind: MatchKind, patterns: &[Pattern]) -> Diagnostic {
    let Some(at) = d.labels.first().map(|label| label.span) else {
        return d;
    };
    let mut left: Vec<&Pattern> = patterns.iter().rev().collect();
    let mut alone = Vec::new();
    while let Some(pattern) = left.pop() {
        match pattern {
            Pattern::Ctor(name, args, _) if args.is_empty() && !name.text.contains('.') => {
                alone.push(name);
            }
            Pattern::Ctor(_, args, _) => left.extend(args.iter().rev()),
            Pattern::Tuple(a, b, _) => left.extend([&**b, &**a]),
            Pattern::Record { fields, .. } | Pattern::CtorFields { fields, .. } => {
                left.extend(fields.iter().rev().map(|(_, p)| p));
            }
            _ => {}
        }
    }
    let Some(name) = alone.iter().find(|name| name.span == at).copied() else {
        return d;
    };
    let lower = |name: &ast::Name| {
        let mut chars = name.text.chars();
        let mut lower: String = (chars.next().into_iter())
            .flat_map(char::to_lowercase)
            .chain(chars)
            .collect();
        if stitchwort_syntax::keywords().contains(&lower.as_str()) {
            lower.push('\'');
        }
        lower
    };
    d.message = format!(
        "`{}` is read as a constructor: a name bound by {} starts with a small letter",
        name.text,
        if kind == MatchKind::Let {
            "`let`"
        } else {
            "a lambda"
        }
    );
    d.labels[0].message = "no such constructor".to_string();
    alone.retain(|other| {
        other.span == at || matches!(cx.e.resolve(&other.text), crate::scope::Resolved::Missing)
    });
    for other in alone.iter().filter(|other| other.span != at) {
        d = d.with_label(other.span, "nor this one");
    }
    let small: Vec<String> = (alone.iter())
        .map(|name| format!("`{}`", lower(name)))
        .collect();
    d.with_note(match patterns {
        [Pattern::Ctor(only, ..)] if kind == MatchKind::Let && only.span == at => {
            format!(
                "rename it, here and where it's used: `let {} …`",
                lower(name)
            )
        }
        _ if small.len() > 1 => format!(
            "rename them, here and where they're used: {}",
            crate::opaque::join_and(&small, "and")
        ),
        _ => format!("rename it, here and where it's used: {}", small.concat()),
    })
}

/// `E-LET-REFUTABLE` (§5.1): a pattern in `let`, in a lambda or in a handler clause must match
/// every value of its type, which is decided by the ordinary coverage check
/// of its one-alternative `match`; `missing` is what that check reported.
fn refutable(
    cx: &Ctx,
    missing: &Diagnostic,
    kind: MatchKind,
    patterns: &[Pattern],
    columns: &[usize],
) -> Diagnostic {
    // For several cases the message's first line is a count: the cases
    // themselves, as patterns, when it lists them.
    // A literal miss ("numbers other than 0 and 1") says more in its own
    // words than as the arm `_` that covers it.
    let words = missing.missing_words();
    let own_words = words.is_some_and(|w| w.own_words);
    let listed = missing.missing_data().filter(|_| !own_words).map(|m| {
        let mut shown: Vec<String> = m.shown().iter().map(|p| format!("`{p}`")).collect();
        if m.more() > 0 {
            shown.push(format!("{} more", m.more()));
        }
        shown.join(", ")
    });
    let what = listed
        .as_deref()
        .unwrap_or_else(|| words.map_or("every case", |w| w.what.as_str()));
    let span = patterns[0].span().to(patterns[patterns.len() - 1].span());
    let message = match columns {
        [column] => match stitchwort_core::value::force(&cx.g(), cx.types[*column].clone()) {
            Ok(Value::Neutral(Head::Meta(_), _)) | Err(_) => {
                format!("this pattern doesn't match every case: it doesn't match {what}")
            }
            Ok(ty) => format!(
                "this pattern doesn't match every `{}`: it doesn't match {what}",
                cx.show(&ty)
            ),
        },
        _ => format!("these patterns don't match every argument: they don't match {what}"),
    };
    // A comprehension's generator (docs/proposals/comprehensions.md §4.3).
    if kind == MatchKind::Generator {
        return Diagnostic::error("E-FOR-REFUTABLE", message)
            .with_label(span, format!("doesn't match {what}"))
            .with_generic_note(
                "write `some` before the pattern to keep only the elements it matches, as in \
                 `[for some (Some x) in xs => x]`",
            );
    }
    let note = match kind {
        // docs/proposals/early-exit.md §6.
        MatchKind::Let => {
            "add `else` and the value for the other cases, `let p := e else x` on a line of a \
             block, or use `match` to say what happens otherwise"
        }
        MatchKind::ClauseArgument => {
            "a handler's clause answers every use of its operation: name the argument, and use \
             `match` on it inside the clause to say what happens otherwise"
        }
        _ => "use `match` to say what happens otherwise",
    };
    Diagnostic::error("E-LET-REFUTABLE", message)
        .with_label(span, format!("doesn't match {what}"))
        .with_generic_note(note)
}

/// A `match` that is the whole right-hand side of an equation, in its case
/// tree (§4.3): if every scrutinee is an unnamed variable of the equation,
/// none twice, the alternatives split them further. `None` otherwise.
pub(crate) fn in_tree(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Option<Result<Term>> {
    // A tuple or record `let` binds projections instead (`patlet.rs`):
    // outside a proof via `check_match`; in a proof here, on proofs that are
    // variables, falling back to the tree.
    let kept = cx.kept_matches;
    let result = (|| {
        match crate::patlet::applies(cx, expr, goal) {
            Ok(false) => {}
            Ok(true) => match crate::patlet::proposition(cx, goal) {
                Ok(true) if parts(expr).0.iter().all(|s| variable(cx, s).is_some()) => {
                    match crate::patlet::check_let(cx, expr, goal) {
                        Ok(Some(term)) => return Some(Ok(term)),
                        Ok(None) => {}
                        Err(e) => return Some(Err(e)),
                    }
                }
                Ok(_) => return None,
                Err(e) => return Some(Err(e)),
            },
            Err(e) => return Some(Err(e)),
        }
        tree(cx, expr, goal)
    })();
    cx.kept_matches = kept;
    result
}

/// [`in_tree`] for a `match` that isn't a pattern `let` made into
/// projections.
fn tree(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Option<Result<Term>> {
    let (scrutinees, alts, span, kind) = parts(expr);
    note_match_step(cx, alts, span, goal);
    let mut columns = Vec::new();
    for s in scrutinees {
        let level = variable(cx, s)?;
        if columns.contains(&level) {
            return None;
        }
        columns.push(level);
    }
    if let Err(stop) = crate::closed_arms::looked_at(cx, expr, goal, Way::InTree) {
        return Some(Err(stop));
    }
    Some(
        compile(cx, alts, &[], &columns, span, kind).and_then(|compiled| {
            in_alternatives(cx, kind, alts, &columns, |cx| {
                let recheck = compiled.recheck(&columns, span, cx.level(), goal);
                crate::families::warn_unreachable(cx, &recheck, |cx| {
                    check_tree_here(cx, &compiled.tree, goal)
                })
            })
        }),
    )
}

/// A probe's step for a `match` at `span` against `goal`: its head is
/// `match … with`, and it numbers its arms.
#[inline(never)]
fn note_match_step(cx: &Ctx, alts: &[Alt], span: stitchwort_syntax::Span, goal: &Value) {
    let Some(first) = alts.first() else {
        return;
    };
    let head = stitchwort_syntax::Span {
        end: first.span.start,
        ..span
    };
    if !cx.e.records_steps(head) {
        return;
    }
    let parts = (alts.iter())
        .map(|a| stitchwort_syntax::Span {
            end: a.body.as_ref().map_or(a.span.end, |b| b.span().start),
            ..a.span
        })
        .collect();
    cx.e.note_step(
        cx,
        crate::goals::StepNote {
            form: crate::goals::StepForm::Match,
            head,
            index: Some((0, alts.len())),
            before: None,
            after: goal.clone(),
            after_term: None,
            adds: Vec::new(),
            rule: None,
            parts,
            target: None,
            extra: Vec::new(),
        },
    );
}

/// [`check_match`] against `named`, the goal before it was forced, where
/// that is a call of a `Prop` definition (`Parse.Follows a b`): the motive
/// then keeps the call, so the arms' goals show it folded and the partial
/// unfold sees the call it is designed around, rather than the `∀` it
/// computes to. Where that fails, the `match` is checked again against the
/// forced `expected`, as before, and that outcome stands, so a `match` that
/// checks unfolded still checks.
///
/// A call with an unknown in it (`Reads0 (() => _j lt)`, the continuation of
/// a `reads0Then` not worked out yet) is kept folded too. Such a `match` is
/// usually an argument checked before a later one fixes the unknown: an arm
/// then compares `_j False` with what it proves, which no unknown applied
/// to a constructor solves, folded or not, and the argument is checked again
/// once the unknown is known.
///
/// With the errors of the arms beside it where what is matched is wrong
/// ([`crate::both_branches::match_told`]).
pub(crate) fn check_match_named(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    crate::both_branches::match_told(
        cx,
        (expr, Some(named), false),
        |cx| check_named(cx, expr, expected, named),
        &mut |cx, other| crate::check::check(cx, other, named),
    )
}

/// [`check_match_named`], but for what a wrong value hides.
#[inline(never)]
fn check_named(cx: &mut Ctx, expr: &Expr, expected: &Value, named: &Value) -> Result<Term> {
    let _scope = stitchwort_core::open_counts::scope("match");
    if crate::goals::is_prop_call(&cx.g(), named) {
        check_folded(cx, expr, expected, named)
    } else {
        check_match(cx, expr, expected)
    }
}

/// [`check_named`] where `named` is a call of a `Prop` definition.
#[inline(never)]
fn check_folded(cx: &mut Ctx, expr: &Expr, expected: &Value, named: &Value) -> Result<Term> {
    let start = crate::unfold_path::start(cx);
    let folded = undone_if_failed(cx, Fate::Undone, |cx| check_match(cx, expr, named));
    match folded {
        Err(e) if !crate::undo::fatal(&e) => check_computed(cx, expr, expected, start, e),
        done => done,
    }
}

/// [`check_folded`]'s second way, against the goal computed, after the first
/// failed with `e`: out of line, as nested `match`es stand on its frame.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn check_computed(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    start: Box<crate::unfold_path::Start>,
    e: Diagnostic,
) -> Result<Term> {
    let (snapshot, written) = *start;
    let mut said = snapshot.restore_saying(cx);
    // Reported if the second way runs out.
    let e = said.with(e);
    let first = crate::further::WayTried::new(&e, Vec::new());
    cx.written_goal = written;
    let _noted = crate::progress::retrying(cx.e, &e);
    let fired = crate::retries::fire(crate::retries::Site::MatchNamed, Some(expr.span()), &e);
    let noted = cx.e.attempt.branch_errors.borrow().len();
    let result = check_match(cx, expr, expected);
    // Not found either time: said of the goal as written.
    said.in_place(cx);
    fired
        .finish(result)
        .map_err(|second| first.told_where_further(cx, second, noted))
}

/// Whether `goal` is a proposition, as far as a few steps tell.
pub(crate) fn proves(cx: &Ctx, goal: &Value) -> bool {
    crate::cases_failed::aside_within(cx, 100_000, || Ok(Some(near::proposition(cx, goal)?)))
        == Some(true)
}

/// A `match`, lifted (§4.4): first with the unknowns of `goal` kept from
/// depending on the variables matched ([`apart_from_matched`]), where it
/// has any, then against `goal` as it is. An error says where the goal has
/// something close to what the `match` is on ([`near::explained`]).
pub(crate) fn check_match(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Result<Term> {
    crate::both_branches::known_scrutinees(cx, expr)?;
    near::looked_at(cx, expr, goal)?;
    crate::closed_arms::looked_at(cx, expr, goal, Way::Lifted)?;
    let mark = cx.mark();
    let apart = |cx: &mut Ctx| check_match_apart(cx, expr, goal);
    crate::effects::with_arms_of(cx, expr, goal, apart)
        .map_err(|e| near::explained(cx, expr, goal, mark, e))
}

/// The usual way is alone on this frame, which nested `match`es stand on: the
/// tries with the unknowns kept apart are out of line (SW-9226).
fn check_match_apart(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Result<Term> {
    match apart_from_matched(cx, expr, goal)? {
        Apart::Unchanged => {}
        apart => return after_apart(cx, expr, goal, apart),
    }
    match function_unknowns(cx, expr, goal)? {
        None => check_match_retried(cx, expr, goal),
        Some(found) => function_apart(cx, expr, goal, found),
    }
}

/// [`check_match_apart`] once [`apart_from_matched`] has checked the `match`,
/// or failed to.
#[inline(never)]
fn after_apart(cx: &mut Ctx, expr: &Expr, goal: &Value, apart: Apart) -> Result<Term> {
    let first = match apart {
        Apart::Checked(term) => return Ok(term),
        Apart::Unchanged => return check_match_retried(cx, expr, goal),
        Apart::Failed(first) => first,
        Apart::FailedElsewhere(first) => return Err(*first),
    };
    let _noted = crate::progress::retrying(cx.e, &first);
    let fired = crate::retries::fire(crate::retries::Site::MatchApart, Some(expr.span()), &first);
    let second = check_match_retried(cx, expr, goal);
    match fired.finish(second) {
        // The first error is the one to read: it was found with the arms'
        // types comparable, where the second's usually says an unknown
        // applied to a pattern isn't what an arm gives.
        Err(e) if !crate::undo::fatal(&e) => Err(*first),
        second => second,
    }
}

/// What [`apart_from_matched`] did.
enum Apart {
    /// Nothing, or nothing kept: the `match` is still to be checked.
    Unchanged,
    Checked(Term),
    /// It failed, and was undone.
    Failed(Box<Diagnostic>),
    /// The same, before anything looked at an unknown of the goal: it fails so
    /// against the goal as it is too.
    FailedElsewhere(Box<Diagnostic>),
}

/// A `match` against `goal`. Made again without the partial unfold if it
/// fails after keeping a result of it ([`crate::unfold_path::retried`]):
/// its motive, or a `match` or `rewrite` inside it, can leave an arm a goal
/// partly folded that fails where the goal unfolded didn't. All of that
/// again without the late search if it used that
/// ([`crate::unfold_path::late_retried`]).
fn check_match_retried(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Result<Term> {
    // The term is boxed to pass through the frames of both, which nested
    // `match`es stand on.
    crate::unfold_path::late_retried(
        cx,
        |cx| {
            crate::unfold_path::retried(
                cx,
                |cx| check_match_once(cx, expr, goal).map(Box::new),
                || as_written::report_retried(parts(expr).2),
            )
        },
        || as_written::report_late_retried(parts(expr).2),
    )
    .map(|term| *term)
}

/// How far into its goal [`apart_from_matched`] looks: `Result (a, b) e`
/// and the like.
const UNKNOWN_DEPTH: usize = 3;

/// The unknowns in `goal`, itself or in the arguments of a data type, that
/// are applied to a variable the `match` splits (`matched`).
///
/// Depth: `depth` counts down, from [`UNKNOWN_DEPTH`] at most.
fn unknowns_of_matched(
    cx: &Ctx,
    goal: &Value,
    matched: &[usize],
    depth: usize,
    found: &mut Vec<Value>,
) -> Result<()> {
    let g = cx.g();
    match stitchwort_core::value::force(&g, goal.clone())? {
        Value::Data(_, args) if depth > 0 => {
            for arg in &args {
                unknowns_of_matched(cx, arg, matched, depth - 1, found)?;
            }
        }
        Value::Neutral(Head::Meta(m), spine) => {
            let mut holds = false;
            for elim in spine.iter() {
                let stitchwort_core::value::Elim::App(arg, _) = elim else {
                    return Ok(());
                };
                let arg = stitchwort_core::value::force(&g, arg.clone())?;
                holds |= matched.iter().any(|&level| is_var(&arg, level));
            }
            if holds {
                found.push(Value::Neutral(Head::Meta(m), spine));
            }
        }
        _ => {}
    }
    Ok(())
}

/// A `match` on variables against a data type, not a proposition, holding
/// an unknown that could depend on them: `r.map f` gives `match tokens with …` the type `Result
/// (_a tokens) Fault`, since `_a` was made where `tokens` is in scope. In
/// an arm `tokens` is a constructor's value, and no unknown applied to one
/// is solved by comparing, so every arm that would say what `_a` is fails.
///
/// So the arms are first checked with each such unknown not depending on
/// the matched variables, as the type of a `match` with no expected type
/// doesn't ([`unknown_type`]). Nothing is kept if there is no such
/// unknown, if that fails, or if it leaves one of them unknown: the caller
/// then checks the `match` against `goal` as it is, which a type that does
/// depend on a matched variable needs.
///
/// Not if it failed before anything looked at one of them, as for a mistake
/// in a local function that an outer one is made of. Such unknowns are all
/// that the two ways differ in, so the other fails there too; and each level
/// of functions defined in each other checked the mistake twice (SW-8761).
/// A look is any force, read-back or comparison that meets one, except those
/// that only ask what form a type has (`Ctx::form`) and [`unit_parameter`]'s.
#[inline(never)]
fn apart_from_matched(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Result<Apart> {
    let (scrutinees, _, _, _) = parts(expr);
    let matched: Vec<usize> = scrutinees.iter().filter_map(|s| variable(cx, s)).collect();
    if matched.is_empty() {
        return Ok(Apart::Unchanged);
    }
    // Only a data type in `Type` over unknowns, such as `Result _a Fault`.
    // A statement's unknown usually does depend on what is matched, and its
    // arms are proofs, costly to check in a try that then fails.
    let g = cx.g();
    let Value::Data(data, args) = stitchwort_core::value::force(&g, goal.clone())? else {
        return Ok(Apart::Unchanged);
    };
    if g.data(data).sort() == stitchwort_core::Sort::Prop {
        return Ok(Apart::Unchanged);
    }
    let mut found = Vec::new();
    for arg in &args {
        unknowns_of_matched(cx, arg, &matched, UNKNOWN_DEPTH - 1, &mut found)?;
    }
    if found.is_empty() {
        return Ok(Apart::Unchanged);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let written = cx.written_goal.clone();
    let reported = cx.e.attempt.branch_errors.borrow().len();
    let narrowed = kept_apart(cx, &found, &matched)?;
    let mut looked_at = true;
    let first = if let Some(apart) = &narrowed {
        // What the goal holds now: narrowing may have solved the fresh unknown
        // by yet another one.
        let mut held = Vec::new();
        for unknown in &found {
            if let Value::Neutral(Head::Meta(m), _) = unknown {
                held.push(*m);
            }
        }
        let mut all = true;
        for fresh in apart {
            if let Value::Neutral(Head::Meta(m), _) =
                stitchwort_core::value::force(&cx.g(), fresh.clone())?
            {
                held.push(m);
            } else {
                all = false;
            }
        }
        let watched = cx.metas().watch(held.into_iter());
        let result = check_match_retried(cx, expr, goal);
        looked_at = cx.metas().unwatch(watched) || !all;
        match result {
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            result => Some(result),
        }
    } else {
        None
    };
    if let Some(Ok(term)) = &first {
        let g = cx.g();
        let mut settled = true;
        for fresh in narrowed.iter().flatten() {
            settled &= !matches!(
                stitchwort_core::value::force(&g, fresh.clone())?,
                Value::Neutral(Head::Meta(_), _)
            );
        }
        if settled {
            return Ok(Apart::Checked(term.clone()));
        }
    }
    // The errors of the other arms, reported beside the first's.
    let others = cx.e.attempt.branch_errors.borrow_mut().split_off(reported);
    let said = snapshot.restore_saying(cx);
    cx.written_goal = written;
    Ok(match first {
        Some(Err(e)) if looked_at => Apart::Failed(Box::new(e)),
        Some(Err(e)) => {
            said.again(cx);
            cx.e.attempt.branch_errors.borrow_mut().extend(others);
            Apart::FailedElsewhere(Box::new(e))
        }
        _ => Apart::Unchanged,
    })
}

/// Solves each of `unknowns` by one that doesn't depend on the variables
/// `matched`: those, or `None` if one can't be.
fn kept_apart(cx: &mut Ctx, unknowns: &[Value], matched: &[usize]) -> Result<Option<Vec<Value>>> {
    let mut apart = Vec::new();
    for unknown in unknowns {
        let mut ty = Term::Meta(cx.metas().new_meta(cx.span));
        for (level, value) in cx.env.iter().enumerate() {
            if is_var(value, level) && !matched.contains(&level) {
                ty = Term::app(ty, Term::Var(cx.level() - 1 - level));
            }
        }
        let fresh = cx.eval(&ty)?;
        if !crate::undo::unify(cx, unknown, &fresh)? {
            return Ok(None);
        }
        apart.push(fresh);
    }
    Ok(Some(apart))
}

/// A `match` against `goal`, the type of a function, not a proof, with
/// unknowns applied to variables matched on (`found`), and where that fails,
/// against it with the unknowns not depending on those, as
/// [`apart_from_matched`] has it: the abilities `?e b` of
/// `apply (match b with …)`, for `apply (f: Nat → {e} Nat)`, which no arm
/// could say (SW-8227). Only where the definition doesn't check otherwise
/// ([`crate::further`]).
#[allow(clippy::boxed_local)]
#[inline(never)]
fn function_apart(
    cx: &mut Ctx,
    expr: &Expr,
    goal: &Value,
    found: Box<FunctionUnknowns>,
) -> Result<Term> {
    let FunctionUnknowns { matched, unknowns } = *found;
    let snapshot = crate::undo::Snapshot::take(cx);
    let written = cx.written_goal.clone();
    let reported = cx.e.attempt.branch_errors.borrow().len();
    let first = match check_match_retried(cx, expr, goal) {
        Err(e) if !crate::undo::fatal(&e) => e,
        checked => return checked,
    };
    let steps = crate::known_arms::steps(cx.e);
    if (cx
        .e
        .decl
        .further
        .allowed_alone(expr.span(), steps, u64::MAX))
    .is_none()
    {
        return Err(first);
    }
    let others = cx.e.attempt.branch_errors.borrow_mut().split_off(reported);
    snapshot.restore(cx);
    cx.written_goal = written;
    let apart = kept_apart(cx, &unknowns, &matched)?.is_some();
    let again = match apart {
        true => check_match_retried(cx, expr, goal),
        false => Err(first.clone()),
    };
    let took = crate::known_arms::steps(cx.e) - steps;
    (cx.e.decl.further).tried(expr.span(), again.is_ok(), took);
    again.map_err(|e| {
        if crate::undo::fatal(&e) {
            return e;
        }
        let mut errors = cx.e.attempt.branch_errors.borrow_mut();
        if apart && !crate::undo::stops_arms(&e) {
            let again = std::iter::once(&e).chain(&errors[reported..]);
            let still: Vec<stitchwort_syntax::Span> = (again.filter(|e| e.kind == Kind::Ability))
                .filter_map(Diagnostic::primary_span)
                .collect();
            // Those that the abilities around allow (`Ctx::row_around`): with none
            // of them, what performs one is wrong wherever the unknown stands.
            let may = (std::iter::once(&first).chain(&others))
                .filter(|e| {
                    e.kind == Kind::Ability
                        && (cx.row_around.as_ref()).is_some_and(|row| row.allows_refused(cx, e))
                })
                .filter_map(Diagnostic::primary_span)
                .filter(|at| !still.contains(at));
            cx.e.decl.further.may_perform_there(may);
        }
        errors.truncate(reported);
        errors.extend(others);
        first
    })
}

/// What [`function_unknowns`] found.
struct FunctionUnknowns {
    /// The variables that the `match` and those in its arms match on.
    matched: Vec<usize>,
    /// The unknowns applied to one of them.
    unknowns: Vec<Value>,
}

/// The variables that `expr` and the `match`es in its arms match on, and the unknowns in `goal`, a
/// function's type and not a proposition, that are applied to one of them;
/// `None` if none is.
#[inline(never)]
fn function_unknowns(cx: &Ctx, expr: &Expr, goal: &Value) -> Result<Option<Box<FunctionUnknowns>>> {
    let g = cx.g();
    if !matches!(
        stitchwort_core::value::force(&g, goal.clone())?,
        Value::Pi(..)
    ) {
        return Ok(None);
    }
    // With what a `match` that is an arm of it matches on, and so on down: the
    // unknowns of the function's type may be applied to that too.
    let mut matched = Vec::new();
    let mut pending = vec![expr];
    while let Some(expr) = pending.pop() {
        let (scrutinees, alts, ..) = parts(expr);
        for level in scrutinees.iter().filter_map(|s| variable(cx, s)) {
            if !matched.contains(&level) {
                matched.push(level);
            }
        }
        let bodies = alts.iter().filter_map(|alt| alt.body.as_ref());
        pending.extend(bodies.filter(|body| matches!(body, Expr::Match { .. })));
    }
    if matched.is_empty() || crate::rewrite::is_proof_type(cx, goal)? {
        return Ok(None);
    }
    let goal = crate::interfaces::scanned(cx, goal)?;
    let mut found: Vec<(usize, Value)> = Vec::new();
    for (term, binders) in goal.subterms() {
        let (Term::Meta(m), args) = term.spine() else {
            continue;
        };
        // Each argument a variable from around the function's type.
        let around: Option<Vec<usize>> = (args.iter())
            .map(|arg| match arg.strip_loc() {
                Term::Var(i) => i.checked_sub(binders),
                _ => None,
            })
            .collect();
        let Some(around) = around else { continue };
        let on_matched =
            (around.iter()).any(|i| matched.iter().any(|level| cx.level() - 1 - level == *i));
        if !on_matched || found.iter().any(|(other, _)| other == m) {
            continue;
        }
        let unknown = (around.into_iter()).fold(Term::Meta(*m), |f, i| Term::app(f, Term::Var(i)));
        found.push((*m, cx.eval(&unknown)?));
    }
    if found.is_empty() {
        return Ok(None);
    }
    let unknowns = found.into_iter().map(|(_, v)| v).collect();
    Ok(Some(Box::new(FunctionUnknowns { matched, unknowns })))
}

fn check_match_once(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Result<Term> {
    matches_gives_bool(cx, expr, goal)?;
    let taken_apart = taken_apart(cx, expr)?;
    let kept = cx.kept_matches;
    match as_pattern_let(cx, expr, goal) {
        Ok(Some(term)) => return Ok(term),
        Ok(None) => {}
        Err(e) => return Err(certain_if_of_failed(cx, taken_apart, e)),
    }
    let result = check_match_as_match(cx, expr, goal);
    cx.kept_matches = kept;
    result.map_err(|e| certain_if_of_failed(cx, taken_apart, e))
}

/// What says the type of the one thing that `expr` matches, where its first
/// alternative takes that apart: for [`certain_if_of_failed`].
#[inline(never)]
fn taken_apart(cx: &Ctx, expr: &Expr) -> Result<Option<Box<Signed>>> {
    let (scrutinees, alts, _, _) = parts(expr);
    let ([scrutinee], Some(first)) = (scrutinees, alts.first()) else {
        return Ok(None);
    };
    Ok(match &first.patterns[..] {
        [Pattern::Tuple(..) | Pattern::Record { .. } | Pattern::Ctor(..)] => {
            Signed::of(cx, &scrutinee.expr)?.map(Box::new)
        }
        _ => None,
    })
}

/// `e`, the error of a `match` that takes apart a value whose type `signed`
/// says: certain, where it is that the type is a call of a definition that
/// failed, and the signature says so (SW-8848).
///
/// Such a call computes to nothing, so no pattern takes a value of it apart.
/// In another way of checking the declaration the value may be of another
/// type, but not if its signature has that call for every argument
/// ([`Signed::failed`]), as `h` of `(h: ∀ (x: Nat) => Short x)` has. Every way
/// then fails here, and the declaration waits for the definition.
///
/// Only the first alternative is looked at, since a later one may never be
/// reached, and only a `match` on one thing, whose pattern can't be left out
/// for what is beside it.
#[cold]
#[inline(never)]
fn certain_if_of_failed(cx: &Ctx, signed: Option<Box<Signed>>, e: Diagnostic) -> Diagnostic {
    if !e.is_of_failed() || crate::undo::fatal(&e) {
        return e;
    }
    match signed.and_then(|signed| signed.failed(cx)) {
        Some(failed) => {
            // As a message that shows the type does: a record pattern's doesn't.
            cx.e.note_of_error_in(failed);
            e.with_certain()
        }
        None => e,
    }
}

/// `e`, the error of a pattern at a value of type `ty`, noted if that is a
/// call of a definition that failed.
#[cold]
#[inline(never)]
pub(crate) fn note_of_failed(e: &crate::Elaborator, ty: &Value, error: Diagnostic) -> Diagnostic {
    match stitchwort_core::value::force(&e.ev(), ty.clone()).ok() {
        Some(Value::Neutral(Head::Def(id), _)) if e.has_error(id) => {
            e.note_of_error_in(id);
            error.with_of_failed()
        }
        _ => error,
    }
}

/// `expr` as a pattern `let` made into projections, if it is one. Out of
/// line, as are the other steps of [`check_match_once`]: every level of
/// nested matches stands on its frame (SW-6776).
#[inline(never)]
fn as_pattern_let(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Result<Option<Term>> {
    if crate::patlet::applies(cx, expr, goal)? {
        return crate::patlet::check_let(cx, expr, goal);
    }
    Ok(None)
}

/// A `matches` whose type is still unknown is a `Bool`, whatever its arms
/// say: its hidden last arm is `False`. Fixing that before the arms are
/// checked gives an arm such as `n != 7` the `Bool` reading of its
/// operator; checked against the unknown, a first arm that reads as a
/// proposition would make the whole `matches` one, which nothing then
/// decides (SW-6545).
#[inline(never)]
fn matches_gives_bool(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Result<()> {
    if !matches!(
        expr,
        Expr::Match {
            kind: MatchKind::ClauseMatches,
            ..
        }
    ) {
        return Ok(());
    }
    if !matches!(
        stitchwort_core::value::force(&cx.g(), goal.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ) {
        return Ok(());
    }
    let bool_data = crate::check::builtin_data(cx, stitchwort_core::registry::Builtin::Bool)?;
    let bool_ty = Value::Data(bool_data, Vec::new().into());
    // If it doesn't unify, the arms report the mismatch as before.
    crate::undo::unify(cx, goal, &bool_ty)?;
    Ok(())
}

/// [`check_match_once`] for a `match` that isn't a pattern `let` made into
/// projections.
fn check_match_as_match(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Result<Term> {
    if let Some(body) = unit_parameter(cx, expr, goal)? {
        return crate::check::check(cx, body, goal);
    }
    let (scrutinees, alts, span, kind) = parts(expr);
    note_match_step(cx, alts, span, goal);
    let base = cx.level();
    let mark = cx.mark();
    // A `match` that is the whole of an expression checked against the
    // statement has arms checked against it too (`Ctx::statement`).
    let arms = (cx.statement.as_ref()).is_some_and(|s| s.at == expr.span());
    let statement_arms = std::mem::replace(&mut cx.statement_arms, arms);
    let start = MatchStart::take(cx, mark, arms, statement_arms);
    let result = lifted(cx, scrutinees, alts, span, kind, goal, base);
    if let Err(e) = result {
        return match_failed(cx, expr, goal, start, e);
    }
    cx.statement_arms = statement_arms;
    cx.reset(mark);
    result
}

/// Where [`check_match_as_match`] began, for another try: boxed, since nested
/// `match`es stand on its frame.
struct MatchStart {
    base: usize,
    mark: crate::check::Mark,
    before: crate::undo::Snapshot,
    /// How many warnings, and errors of other arms, there were.
    reported: (usize, usize),
    /// `Ctx::statement_arms` for this `match`'s arms, and as it was.
    arms: bool,
    statement_arms: bool,
}

impl MatchStart {
    #[inline(never)]
    fn take(
        cx: &Ctx,
        mark: crate::check::Mark,
        arms: bool,
        statement_arms: bool,
    ) -> Box<MatchStart> {
        Box::new(MatchStart {
            base: cx.level(),
            mark,
            before: crate::undo::Snapshot::take(cx),
            reported: (
                cx.e.attempt.lambda_warnings.borrow().len(),
                cx.e.attempt.branch_errors.borrow().len(),
            ),
            arms,
            statement_arms,
        })
    }
}

/// [`check_match_as_match`] where [`lifted`] failed with `e`: the other ways
/// of checking the `match`, and the context put back.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn match_failed(
    cx: &mut Ctx,
    expr: &Expr,
    goal: &Value,
    start: Box<MatchStart>,
    e: Diagnostic,
) -> Result<Term> {
    let (scrutinees, alts, span, kind) = parts(expr);
    let MatchStart {
        base,
        mark,
        before,
        reported,
        arms,
        statement_arms,
    } = *start;
    // Whether an error is about this `match`, not one inside an alternative.
    let own = |e: &Diagnostic| e.primary_span() == Some(span);
    if e.kind != Kind::ScrutineesOverlap || !own(&e) {
        cx.statement_arms = statement_arms;
        cx.reset(mark);
        if laws_first::noted(cx, span) {
            return laws_first::again_or(cx, expr, goal, before, reported, e);
        }
        return one_by_one::nested_or(cx, expr, goal, before, reported, e);
    }
    let result = match without_carried(cx, scrutinees, alts) {
        Some((scrutinees, alts, carried)) => {
            before.restore(cx);
            cx.reset(mark);
            cx.statement_arms = arms;
            // The second attempt's own error is the one to read (a
            // wrong arm, a missing one), unless it is the same
            // refusal of this `match` again.
            let fired = crate::retries::fire(crate::retries::Site::MatchCarried, Some(span), &e);
            let second = lifted(cx, &scrutinees, &alts, span, kind, goal, base);
            fired.outcome(&second);
            match second {
                Err(again) if again.kind == Kind::ScrutineesOverlap && own(&again) => Err(e),
                // A missing case is worded by the columns checked:
                // say which the source has besides, and offer no
                // arm to paste, which would be a column short.
                Err(mut again)
                    if own(&again)
                        && again.detail.as_ref().is_some_and(|d| d.missing.is_some()) =>
                {
                    again.detail_mut().missing = None;
                    Err(again.with_note(format!(
                        "this `match` was checked without {carried}, which it only carries \
                         along (generalising the other scrutinees refines it in each \
                         arm already): the arm to add has `_` there too"
                    )))
                }
                second => second,
            }
        }
        None => Err(e),
    };
    cx.statement_arms = statement_arms;
    cx.reset(mark);
    result
}

/// A `match` whose scrutinees overlap, without the ones that are only
/// carried along: a `let`-bound local (as `rewrite … at h then` rebinds
/// `h`) whose pattern in every alternative is `_` or its own name. Such a
/// column tests nothing, and generalising the other scrutinees already
/// gives the name its refined type in the alternatives, as it does every
/// hypothesis in scope; as a scrutinee it is the `let`'s value, an
/// expression whose type mentions the others, which isn't generalised
/// (SW-7730). With their names, for a note. `None` if no scrutinee is
/// one, or none would be left.
fn without_carried(
    cx: &Ctx,
    scrutinees: &[Scrutinee],
    alts: &[Alt],
) -> Option<(Vec<Scrutinee>, Vec<Alt>, String)> {
    let carried = carried_columns(cx, scrutinees, alts)?;
    let keep = |column: &usize| !carried[*column];
    let names: Vec<String> = (scrutinees.iter().zip(&carried))
        .filter(|(_, carried)| **carried)
        .map(|(s, _)| match &s.expr {
            Expr::Var(x) => format!("`{}`", x.text),
            _ => unreachable!("a carried scrutinee is a name"),
        })
        .collect();
    let scrutinees = (scrutinees.iter().enumerate())
        .filter(|(column, _)| keep(column))
        .map(|(_, s)| s.clone())
        .collect();
    let alts = (alts.iter())
        .map(|alt| Alt {
            patterns: (alt.patterns.iter().enumerate())
                .filter(|(column, _)| keep(column))
                .map(|(_, p)| p.clone())
                .collect(),
            ..alt.clone()
        })
        .collect();
    Some((scrutinees, alts, names.join(", ")))
}

/// Which scrutinees [`without_carried`] leaves out: some, and not all.
fn carried_columns(cx: &Ctx, scrutinees: &[Scrutinee], alts: &[Alt]) -> Option<Vec<bool>> {
    let carried: Vec<bool> = (scrutinees.iter().enumerate())
        .map(|(column, s)| {
            let Expr::Var(x) = &s.expr else {
                return false;
            };
            s.name.is_none()
                && (cx.lookup(&x.text)).is_some_and(|l| cx.lets[l].is_some())
                && alts.iter().all(|alt| match alt.patterns.get(column) {
                    Some(Pattern::Wildcard(_)) => true,
                    // Its own name, which no other pattern of the
                    // alternative binds to something else.
                    Some(Pattern::Var(name)) => {
                        name.text == x.text
                            && (alt.patterns.iter().enumerate()).all(|(other, p)| {
                                let mut bound = Vec::new();
                                crate::autobind::pattern_vars(p, &mut bound);
                                other == column || !bound.contains(&x.text.to_string())
                            })
                    }
                    _ => false,
                })
        })
        .collect();
    if !carried.contains(&true) || !carried.contains(&false) {
        return None;
    }
    Some(carried)
}

/// A result the parser wrote into a clause lambda: `Some e` and the last
/// arm's `None` for `match some`, the last arm's `False` for `matches`.
/// They have empty spans, since there is nothing in the source for them; what is wrong
/// with them is the keyword's (`Option` or `Bool`).
fn clause_result(expr: &Expr) -> Option<(&'static str, &'static str)> {
    let hidden = |name: &ast::Name| name.span.start == name.span.end;
    let (name, arg) = match expr {
        Expr::Var(name) if hidden(name) => (name, false),
        Expr::App(f, _) => match &**f {
            Expr::Var(name) if hidden(name) => (name, true),
            _ => return None,
        },
        _ => return None,
    };
    match (&*name.text, arg) {
        ("Std.Option.Some", true) | ("Std.Option.None", false) => Some(("Option", "match some")),
        ("Std.Bool.False", false) => Some(("Bool", "matches")),
        _ => None,
    }
}

/// Where a `match some` or `matches` is expected to give something else
/// than an `Option` or a `Bool`, says so, rather than leave the reader with
/// a mismatch on the `Some` or `False` the parser wrote.
pub(crate) fn check_clause_result(cx: &Ctx, expr: &Expr, expected: &Value) -> Result<()> {
    if !matches!(expr, Expr::Var(_) | Expr::App(..)) {
        return Ok(());
    }
    let Some((what, word)) = clause_result(expr) else {
        return Ok(());
    };
    let builtin = if what == "Option" {
        stitchwort_core::registry::Builtin::Option
    } else {
        stitchwort_core::registry::Builtin::Bool
    };
    let right = crate::check::builtin_data(cx, builtin)?;
    let other =
        |ty: &Value| matches!(ty, Value::Data(d, _) if *d != right) || matches!(ty, Value::Pi(..));
    if !other(expected) {
        return Ok(());
    }
    // Where an arm performs, what is expected is a computation in the row:
    // it is what that gives that should be an `Option` or a `Bool`.
    if let Some((_, given)) = crate::effects::comp_parts(cx, expected)?
        && !other(&stitchwort_core::value::force(&cx.g(), given)?)
    {
        return Ok(());
    }
    let span = expr.span();
    let (label, note) = if what == "Option" {
        (
            "gives `Some` of each result, or `None`",
            "write `match` to give the results as they are, with an arm for every case, or \
             `matches` for a `Bool`",
        )
    } else {
        (
            "gives a `Bool`: `True` where an arm matches, `False` otherwise",
            "write `match` to give the results as they are, with an arm for every case, or \
             `match some` for an `Option`",
        )
    };
    Err(Diagnostic::error(
        "E-TYPE-MISMATCH",
        format!(
            "`{word}` gives {}, but {} is expected here",
            crate::a_type(what),
            crate::a_type(&cx.show(expected))
        ),
    )
    .with_label(span, label)
    .with_note(note))
}

/// The body of a thunk `() => body`, if `expr` is the `match` its `()`
/// parameter stands for (`%arg0 => match %arg0 with | () => body`) and
/// splitting on it would change nothing: the parameter is a `()` and `goal`
/// doesn't mention it. The thunk is then the plain lambda `%arg0 => body`.
/// Lifted, each thunk would be a hidden helper of its own, so the same
/// thunk written in a law's use and in the statement it proves would be two
/// terms, only equal once the helpers exist (SW-422). Where the goal
/// mentions the parameter (a proof of `(u: ()) -> P u`), the split refines
/// it to `P ()`, so the `match` is kept.
#[inline(never)]
fn unit_parameter<'e>(cx: &mut Ctx, expr: &'e Expr, goal: &Value) -> Result<Option<&'e Expr>> {
    let (scrutinees, alts, _, kind) = parts(expr);
    let ([scrutinee], [alt], MatchKind::Lambda) = (scrutinees, alts, kind) else {
        return Ok(None);
    };
    if !matches!(alt.patterns.as_slice(), [Pattern::Absurd(_)]) {
        return Ok(None);
    }
    let Some(level) = variable(cx, scrutinee) else {
        return Ok(None);
    };
    let index = cx.level() - 1 - level;
    // Not noted as a look at an unknown of the goal, though the answer is
    // another where one is applied to the parameter
    // ([`apart_from_matched`]). `body` is checked either way: here against
    // `goal`, there as the one alternative, against `goal` with `()` for the
    // parameter. It can't name the parameter, and no later variable's type
    // mentions it, so all that differs is `()` among what the unknown is
    // applied to, and `body` failing without a look at that fails there too.
    // Only a failure rests on this: a `body` that checks gives the thunk
    // here, `%arg0 => body`, whatever was looked at.
    let mentioned = {
        let _unnoted = cx.metas().unnoted();
        cx.quote_unfolded(goal)?.mentions(index)
    };
    if mentioned {
        return Ok(None);
    }
    let unit = Value::Data(
        crate::check::builtin_data(cx, stitchwort_core::registry::Builtin::UnitType)?,
        Vec::new().into(),
    );
    let ty = cx.types[level].clone();
    let Some(body) = &alt.body else {
        return Ok(None);
    };
    Ok(crate::undo::unify(cx, &ty, &unit)?.then_some(body))
}

/// What a scrutinee is matched as.
#[derive(Clone)]
enum Column {
    /// A variable in scope, by name (looked up once copies are bound).
    Var(Option<usize>, ast::Name),
    /// A generalised expression: its index in `Generalise::exprs`.
    Expr(usize),
}

/// A `match` on `scrutinees`, made into a helper. Nested `match`es stand on
/// this frame, so its scrutinees are read out of line ([`read_columns`]), and
/// so is what is checked when all are variables (SW-9226).
fn lifted(
    cx: &mut Ctx,
    scrutinees: &[Scrutinee],
    alts: &[Alt],
    span: stitchwort_syntax::Span,
    kind: MatchKind,
    goal: &Value,
    base: usize,
) -> Result<Term> {
    let read = read_columns(cx, scrutinees, alts, span, base)?;
    if read.exprs.is_empty() {
        return lifted_variables(cx, &read.columns, alts, span, kind, goal, base);
    }
    let Columns { columns, exprs } = *read;
    generalised(cx, columns, exprs, alts, &[], span, kind, goal, base)
}

/// What [`read_columns`] read of a `match`'s scrutinees, boxed.
struct Columns {
    columns: Vec<Column>,
    /// Those that are expressions, elaborated.
    exprs: Vec<Scrut>,
}

/// [`lifted`]'s scrutinees: variables stay as they are; anything else is
/// elaborated, to be generalised.
#[inline(never)]
fn read_columns(
    cx: &mut Ctx,
    scrutinees: &[Scrutinee],
    alts: &[Alt],
    span: stitchwort_syntax::Span,
    base: usize,
) -> Result<Box<Columns>> {
    let g = cx.g();
    // The scrutinees are elaborated outside the statement's tree: the flag
    // is off until they are, and on again for the arms.
    let statement_arms = std::mem::replace(&mut cx.statement_arms, false);
    let mut columns = Vec::new();
    let mut exprs: Vec<Scrut> = Vec::new();
    // Read only for an expression scrutinee with no name: it walks every arm.
    let mut calls_itself = None;
    for s in scrutinees {
        let mut again = None;
        if let Some(level) = variable(cx, s) {
            let Expr::Var(x) = &s.expr else {
                unreachable!()
            };
            again = columns.iter().find_map(|c| match c {
                Column::Var(Some(l), first) if *l == level => Some(if first.text == x.text {
                    format!("`{}` is matched twice in this `match`", x.text)
                } else {
                    format!(
                        "`{}` is `{}`, which this `match` matches too",
                        x.text, first.text
                    )
                }),
                _ => None,
            });
            if again.is_none() {
                columns.push(Column::Var(Some(level), x.clone()));
                continue;
            }
        }
        let before = crate::Elaborator::before_proposition(cx);
        let snapshot = crate::undo::Snapshot::take(cx);
        let (term, ty) = infer(cx, &s.expr)?;
        let (term, ty) = insert(cx, term, ty)?;
        // A proposition with a decision procedure (`match h: a <= b with`) is
        // matched as the `Bool` it decides, as `if` reads it (SW-206 item 5).
        let decided = matches!(
            stitchwort_core::value::force(&g, ty.clone())?,
            Value::Sort(stitchwort_core::Sort::Prop)
        );
        let mut stated = None;
        let (term, ty) = if decided {
            snapshot.restore(cx);
            let (term, prop) = crate::logic::stated_operand(cx, &s.expr, "match")?;
            if s.name.is_some() {
                stated = prop;
                crate::Elaborator::settle_proposition(cx, &before)?;
            }
            let bool_ty = Value::Data(
                crate::check::builtin_data(cx, stitchwort_core::registry::Builtin::Bool)?,
                Vec::new().into(),
            );
            (term, bool_ty)
        } else {
            (term, ty)
        };
        // A decision's normal form is read now; any other scrutinee's is
        // left for the occurrence test to compute, as far as it needs
        // ([`normals`]).
        let normal = if decided {
            Some(
                (|| Ok(quote_unfolded(&g, base, &cx.eval(&term)?)?))()
                    .map_err(|d| in_scrutinee(d, s.expr.span()))?,
            )
        } else {
            None
        };
        // As written where unfolded is too large (a `let` annotated with a
        // huge type) or too long to compute: the occurrence tests then see a
        // call, never a match.
        let ty_term = cx.quote_or_written(&ty)?;
        // A `let`'s variable, matched by name: in the alternatives, the
        // name is the matched value, as a variable's name would be.
        let alias = match &s.expr {
            Expr::Var(x) if s.name.is_none() => cx
                .lookup(&x.text)
                .filter(|&l| cx.lets[l].is_some() && cx.local(&x.text).ok().flatten().is_none()),
            _ => None,
        };
        // In a `decreasing` body, an arm's recursive call gets the equation
        // whether or not it is named, for its decrease proof; `f.unfold`
        // shows the `match` without it (`decreasing/plain.rs`).
        let name = match &s.name {
            None if alias.is_none()
                && *calls_itself
                    .get_or_insert_with(|| crate::decreasing::arms_call_itself(cx, alts)) =>
            {
                Some(ast::Name {
                    text: crate::decreasing::FOUND.into(),
                    span: s.expr.span(),
                })
            }
            name => name.clone(),
        };
        // A decision (`match p < 3 with`) binds nothing, so there's no part
        // of a variable it could hide.
        if !decided {
            note_computed_match(cx, s, &term, span);
        }
        columns.push(Column::Expr(exprs.len()));
        exprs.push(Scrut {
            term,
            normal,
            ty,
            ty_term,
            name,
            span: s.expr.span(),
            alias,
            on_path: true,
            hidden_equation: false,
            stated,
            again,
            overlaps: false,
        });
    }
    if exprs.len() > 1 && carried_columns(cx, scrutinees, alts).is_none() {
        exprs.iter_mut().for_each(|s| s.overlaps = true);
    }
    cx.statement_arms = statement_arms;
    Ok(Box::new(Columns { columns, exprs }))
}

/// [`lifted`] where every scrutinee is a variable: a case tree on them, with
/// nothing to generalise. The arms stand on this frame, so what comes before
/// and after them is out of line.
#[inline(never)]
fn lifted_variables(
    cx: &mut Ctx,
    columns: &[Column],
    alts: &[Alt],
    span: stitchwort_syntax::Span,
    kind: MatchKind,
    goal: &Value,
    base: usize,
) -> Result<Term> {
    let on = compile_variables(cx, columns, alts, span, kind)?;
    let (levels, compiled) = &*on;
    let body = in_alternatives(cx, kind, alts, levels, |cx| {
        let outer = crate::families::enter_reach(cx);
        let result = check_tree_here(cx, &compiled.tree, goal);
        leave_variables(cx, outer, &on, span, goal, result)
    })?;
    draft_variables(cx, base, on, body, goal, span)
}

/// The levels of [`lifted_variables`]'s scrutinees, and the case tree on them.
type OnVariables<'a> = Box<(Vec<usize>, Compiled<'a>)>;

#[inline(never)]
fn compile_variables<'a>(
    cx: &Ctx,
    columns: &[Column],
    alts: &'a [Alt],
    span: stitchwort_syntax::Span,
    kind: MatchKind,
) -> Result<OnVariables<'a>> {
    let levels: Vec<usize> = columns
        .iter()
        .map(|c| match c {
            Column::Var(Some(l), _) => *l,
            _ => unreachable!(),
        })
        .collect();
    let compiled = compile(cx, alts, &[], &levels, span, kind)?;
    Ok(Box::new((levels, compiled)))
}

/// [`crate::families::leave_reach`] of the arms of `on`, which gave `result`.
#[inline(never)]
fn leave_variables(
    cx: &mut Ctx,
    outer: Box<crate::families::OuterReach>,
    on: &OnVariables,
    span: stitchwort_syntax::Span,
    goal: &Value,
    result: Result<Term>,
) -> Result<Term> {
    let (levels, compiled) = &**on;
    let recheck = compiled.recheck(levels, span, cx.level(), goal);
    crate::families::leave_reach(cx, outer, false, &recheck, result)
}

/// The helper of `body`, the case tree of `on` checked.
#[inline(never)]
fn draft_variables(
    cx: &Ctx,
    base: usize,
    on: OnVariables,
    body: Term,
    goal: &Value,
    span: stitchwort_syntax::Span,
) -> Result<Term> {
    let (levels, _) = *on;
    let eqs = vec![None; levels.len()];
    let columns = Some((levels, eqs));
    lift::draft_with(cx, base, Vec::new(), body, goal, span, false, columns)
}

/// The name of a `match`'s equation when the source doesn't name it and a
/// decision's proofs are carried along it ([`Transport`]). No source can
/// name it.
pub(crate) const TESTED: &str = "%tested";

/// An expression scrutinee, elaborated in the `match`'s context.
#[derive(Clone)]
struct Scrut {
    term: Term,
    /// As types hold it (evaluated and read back), if already known: a
    /// decided proposition's, read as the `Bool` it tests. Otherwise
    /// [`normals`] computes it for the occurrence test.
    normal: Option<Term>,
    ty: Value,
    ty_term: Term,
    name: Option<ast::Name>,
    span: stitchwort_syntax::Span,
    /// The `let` it names, if it's one by name.
    alias: Option<usize>,
    /// The proposition a named one states, where it is matched as the
    /// `Bool` that decides it ([`crate::check::Stated`]).
    stated: Option<Term>,
    /// For a variable that an earlier scrutinee is too, perhaps by another
    /// name (`| p => match o, p with` in a `match o`): what to say of it if
    /// the `match` refines it.
    again: Option<String>,
    /// Whether it may be part of another where the `match` refines neither:
    /// not beside one only carried along, without which the `match` is
    /// checked again ([`without_carried`]).
    overlaps: bool,
    /// Whether it is looked for inside calls on the path to it
    /// ([`crate::unfold_path`]): not for a computation `match reify` made,
    /// whose arms' goals then show the handlers' insides rather than
    /// computing to what the statement says (`examples/goals/reify-return.sw`).
    on_path: bool,
    /// Whether it is named [`TESTED`] by [`with_hidden_equation`]'s retry,
    /// the only one whose equation the arms may rewrite an uncomputed
    /// scrutinee along (`Ctx::unread_scrutinees`). The decision-transport
    /// retry after `E-MATCH-MOTIVE` names it [`TESTED`] too, but its arms
    /// checked without that rewrite before it existed, and must check to
    /// the same terms.
    hidden_equation: bool,
}

/// A `match` on one expression the compiler has elaborated itself (`term`,
/// of type `ty`), generalised as an expression scrutinee is: the
/// alternatives `alts`, and `absurd` rows with no right-hand side
/// (`match reify`, `reify.rs`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn generalised_term(
    cx: &mut Ctx,
    term: Term,
    ty: Value,
    scrutinee_span: stitchwort_syntax::Span,
    alts: &[Alt],
    absurd: &[Vec<Pattern>],
    span: stitchwort_syntax::Span,
    goal: &Value,
) -> Result<Term> {
    generalised_scrut(
        cx,
        term,
        ty,
        scrutinee_span,
        None,
        alts,
        absurd,
        span,
        goal,
        false,
    )
}

/// Which variables in scope a generalised `match` leaves as they are, even
/// if their types mention a scrutinee: the alternatives see them unrefined.
pub(crate) type Skip = fn(&Ctx, usize) -> bool;

/// [`generalised_term`], with the equation `name : term = s` bound in the
/// alternatives when `name` is given, as `match name: e with` binds it.
#[allow(clippy::too_many_arguments)]
pub(crate) fn generalised_named(
    cx: &mut Ctx,
    term: Term,
    ty: Value,
    scrutinee_span: stitchwort_syntax::Span,
    name: Option<ast::Name>,
    alts: &[Alt],
    absurd: &[Vec<Pattern>],
    span: stitchwort_syntax::Span,
    goal: &Value,
) -> Result<Term> {
    generalised_scrut(
        cx,
        term,
        ty,
        scrutinee_span,
        name,
        alts,
        absurd,
        span,
        goal,
        true,
    )
}

/// A written `match` generalised for `cases`' split, whose variables `skip`
/// says to leave uncopied: [`generalised_now`]'s reading, binding and
/// alternatives, with what lives across the alternatives' checks in one
/// box, so that the splits nested `cases` make stand on this frame and not
/// on the generalisation's (SW-6814). A split never waits ([`blocked`]).
pub(crate) fn generalised_split(
    cx: &mut Ctx,
    to_split: Box<ToSplit>,
    skip: Skip,
    span: stitchwort_syntax::Span,
    goal: &Value,
) -> Result<Term> {
    let mut split = match split_ready(cx, to_split, skip, span, goal) {
        SplitReady::Arms(split) => split,
        SplitReady::Done(result) => return result,
    };
    let term = case_phase(&cx.g(), "the arms' goals", || {
        // As [`in_arms`], whose frame the cases would otherwise stand on too.
        let arms = enter_split(cx, &mut split, span)?;
        let body = check_arms(cx, &arms);
        case_phase(&cx.g(), "the split's helper", || leave_arms(cx, arms, body))
    });
    split_leave(cx, split, span, term)
}

/// A split for [`generalised_split`] to make: the scrutinee and its type,
/// the name of its equation, and the alternatives. Boxed, so that the cases
/// nested splits make don't stand on it (SW-8517).
pub(crate) struct ToSplit {
    pub(crate) term: Term,
    pub(crate) ty: Value,
    pub(crate) name: Option<ast::Name>,
    pub(crate) alts: Vec<Alt>,
}

/// [`enter_arms`] of [`generalised_split`]'s alternatives.
#[inline(never)]
fn enter_split<'s>(
    cx: &mut Ctx,
    split: &'s mut Split,
    span: stitchwort_syntax::Span,
) -> Result<Box<Arms<'s>>> {
    let bound = split.bound.take().expect("bound once");
    let not_found = std::mem::take(&mut split.p.not_found);
    let split = &*split;
    enter_arms(
        cx,
        Header {
            columns: &split.p.columns,
            exprs: &split.p.exprs,
            alts: &split.alts,
            absurd: &[],
            span,
            kind: MatchKind::Match,
            base: split.base,
        },
        bound,
        split.motive_later,
        &split.p.targets.normals,
        not_found,
        false,
    )
}

/// What [`split_ready`] made ready for [`generalised_split`]'s alternatives.
enum SplitReady {
    Arms(Box<Split>),
    /// The split's result, the context put back: checked as written
    /// ([`unconfirmed_now`]), or failed before its alternatives.
    Done(Result<Term>),
}

/// What [`generalised_split`] keeps across its alternatives' checks.
struct Split {
    mark: crate::check::Mark,
    base: usize,
    alts: Vec<Alt>,
    p: Box<Prepared>,
    bound: Option<Box<Bound>>,
    motive_later: bool,
    refined_as_shown: bool,
}

/// [`generalised_split`]'s scrutinee, reading and binding, as
/// [`generalised_scrut`] and [`generalised_now`] make them.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn split_ready(
    cx: &mut Ctx,
    to_split: Box<ToSplit>,
    skip: Skip,
    span: stitchwort_syntax::Span,
    goal: &Value,
) -> SplitReady {
    let ToSplit {
        term,
        ty,
        name,
        alts,
    } = *to_split;
    let base = cx.level();
    let mark = cx.mark();
    let ready = (|| -> Result<std::result::Result<Box<Split>, Term>> {
        let exprs = one_scrutinee(cx, term, ty, span, name, true)?;
        let columns = vec![Column::Expr(0)];
        // As a written `match` leaves them ([`blocker`]).
        let read = Box::new(Read {
            untouched: untouched::levels(cx, &exprs, base)?,
            ..Read::default()
        });
        let skip = Some(skip);
        let g = cx.g();
        let read = case_phase(&g, "generalise: look for it", || {
            generalised_read(cx, columns, exprs, span, goal, base, skip, read)
        });
        let mut p = match read? {
            Readied::Ready(p) => p,
            Readied::Unconfirmed(u) => {
                let (columns, exprs, e) = *u;
                return unconfirmed_now(
                    cx,
                    columns,
                    exprs,
                    &alts,
                    &[],
                    span,
                    MatchKind::Match,
                    goal,
                    base,
                    skip,
                    e,
                    true,
                )
                .map(Err);
            }
        };
        let binding = case_phase(&g, "generalise: bind", || {
            generalised_bind(cx, &mut p, base, skip, span)
        })?;
        let Binding {
            bound,
            motive_later,
            refined_as_shown,
            ..
        } = *binding;
        Ok(Ok(Box::new(Split {
            mark,
            base,
            alts,
            p,
            bound: Some(bound),
            motive_later,
            refined_as_shown,
        })))
    })();
    match ready {
        Ok(Ok(split)) => SplitReady::Arms(split),
        Ok(Err(term)) => {
            cx.reset(mark);
            SplitReady::Done(Ok(term))
        }
        Err(e) => {
            cx.reset(mark);
            SplitReady::Done(Err(e))
        }
    }
}

/// [`generalised_split`] once its alternatives checked as `term`: the
/// warnings, and the context put back.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn split_leave(
    cx: &mut Ctx,
    mut split: Box<Split>,
    span: stitchwort_syntax::Span,
    term: Result<Term>,
) -> Result<Term> {
    let term = after_generalised(cx, &mut split.p, split.refined_as_shown, span, term);
    cx.reset(split.mark);
    term
}

/// [`generalised_term`] and [`generalised_named`], with [`Scrut::on_path`]
/// as given.
#[allow(clippy::too_many_arguments)]
fn generalised_scrut(
    cx: &mut Ctx,
    term: Term,
    ty: Value,
    scrutinee_span: stitchwort_syntax::Span,
    name: Option<ast::Name>,
    alts: &[Alt],
    absurd: &[Vec<Pattern>],
    span: stitchwort_syntax::Span,
    goal: &Value,
    on_path: bool,
) -> Result<Term> {
    let base = cx.level();
    let mark = cx.mark();
    let result = one_scrutinee(cx, term, ty, scrutinee_span, name, on_path).and_then(|exprs| {
        generalised(
            cx,
            vec![Column::Expr(0)],
            exprs,
            alts,
            absurd,
            span,
            MatchKind::Match,
            goal,
            base,
        )
    });
    cx.reset(mark);
    result
}

/// [`generalised_scrut`]'s scrutinee. Out of line, so that the `Scrut`
/// built here isn't in the frame the alternatives' checks stand on
/// (SW-6809).
#[inline(never)]
fn one_scrutinee(
    cx: &mut Ctx,
    term: Term,
    ty: Value,
    span: stitchwort_syntax::Span,
    name: Option<ast::Name>,
    on_path: bool,
) -> Result<Vec<Scrut>> {
    let ty_term = cx.quote_unfolded(&ty)?;
    Ok(vec![Scrut {
        term,
        normal: None,
        ty,
        ty_term,
        name,
        span,
        alias: None,
        on_path,
        hidden_equation: false,
        stated: None,
        again: None,
        overlaps: false,
    }])
}

/// The name of the equation a guard refining a proof's goal binds
/// ([`refined_guard`]). No source can name it: the arms get the guard's fact
/// in its own form instead.
const GUARD_EQUATION: &str = "%guard";

/// A guard `cond` in a proof's `match`, split as `match h: cond with | True
/// => … | False => …` splits (D3701, docs/proposals/guard-refinement.md):
/// `scrutinee`, the `Bool` the condition tests, is generalised in the goal
/// and the hypotheses, and `arm` is called once per case, `true` first, with
/// the case's goal and the level of the equation `scrutinee = True` (or
/// `False`). What `arm` returns is the case's body.
///
/// `None`, with nothing done, where the goal can't be generalised: what it
/// reads waits on an unknown, something is too large to read back
/// unfolded, or the motive doesn't check. The caller then splits as before,
/// without refining, so that no proof that checks unrefined stops checking.
/// An error from `arm` is passed on.
///
/// With `proofs_taken`, the goal is generalised only with the proofs
/// written in it taken out as variables ([`with_proofs_taken`]), which a
/// `match` on the condition does last (D4085): for the caller to try once
/// the unrefined split has failed ([`guard_takes_proofs`]), so that a proof
/// that checks unrefined keeps its term.
pub(crate) fn refined_guard(
    cx: &mut Ctx,
    scrutinee: Term,
    span: stitchwort_syntax::Span,
    goal: &Value,
    in_place: bool,
    proofs_taken: bool,
    arm: &mut dyn FnMut(&mut Ctx, bool, &Value, usize) -> Result<Term>,
) -> Result<Option<Term>> {
    let base = cx.level();
    if in_place {
        return match in_place_level(cx, &scrutinee, base)? {
            Some(level) => refined_in_place(cx, level, &scrutinee, span, goal, arm).map(Some),
            None => Ok(None),
        };
    }
    let mark = cx.mark();
    let bool_data = crate::check::builtin_data(cx, stitchwort_core::registry::Builtin::Bool)?;
    let Some((bound, normal)) = guard_bound(cx, &scrutinee, span, goal, bool_data, proofs_taken)?
    else {
        return Ok(None);
    };
    guard_arms(
        cx,
        bound,
        normal,
        &scrutinee,
        span,
        bool_data,
        (mark, base),
        arm,
    )
}

/// Whether [`refined_guard`] with the goal's proofs taken out would
/// generalise the goal for the guard `scrutinee`. Nothing it does is kept.
pub(crate) fn guard_takes_proofs(
    cx: &mut Ctx,
    scrutinee: &Term,
    span: stitchwort_syntax::Span,
    goal: &Value,
) -> Result<bool> {
    let mark = cx.mark();
    let snapshot = crate::undo::Snapshot::take(cx);
    let bool_data = crate::check::builtin_data(cx, stitchwort_core::registry::Builtin::Bool)?;
    let found = guard_bound(cx, scrutinee, span, goal, bool_data, true)?.is_some();
    snapshot.restore(cx);
    cx.reset(mark);
    Ok(found)
}

/// [`refined_guard`]'s binding: the generalisation and the condition's
/// normal form, or `None`, with nothing done, where the goal can't be
/// generalised.
fn guard_bound(
    cx: &mut Ctx,
    scrutinee: &Term,
    span: stitchwort_syntax::Span,
    goal: &Value,
    bool_data: DataId,
    proofs_taken: bool,
) -> Result<Option<(Bound, Term)>> {
    let g = cx.g();
    let base = cx.level();
    let snapshot = crate::undo::Snapshot::take(cx);
    let prepared = (|| -> Result<Option<(Bound, Term)>> {
        let normal = quote_unfolded(&g, base, &cx.eval(scrutinee)?)?;
        let exprs = vec![Scrut {
            term: scrutinee.clone(),
            normal: Some(normal.clone()),
            ty: Value::Data(bool_data, Vec::new().into()),
            ty_term: Term::Data(bool_data, Vec::new()),
            name: Some(ast::Name {
                text: GUARD_EQUATION.into(),
                span,
            }),
            span,
            alias: None,
            on_path: true,
            hidden_equation: false,
            stated: None,
            again: None,
            overlaps: false,
        }];
        let mut read = Read::default();
        if blocker(cx, &exprs, goal, base, None, &mut read)?.is_some() || read.too_large.is_some() {
            return Ok(None);
        }
        let mut type_terms = Vec::with_capacity(base);
        for l in 0..base {
            if read.untouched(l) {
                type_terms.push(Term::Refl);
                continue;
            }
            match read.types[l]
                .take()
                .map_or_else(|| read_type(cx, base, l), Ok)?
            {
                (ty, false) => type_terms.push(ty),
                // Read as written: the occurrence test can't be trusted.
                (_, true) => return Ok(None),
            }
        }
        let goal_term = match read.goal.take() {
            Some(goal_term) => goal_term,
            None => quote_internal(&g, base, goal)?,
        };
        let occurrences = [Some(&normal)];
        let mut copied: Vec<usize> = Vec::new();
        loop {
            let before = copied.len();
            for (l, ty) in type_terms.iter().enumerate() {
                if copied.contains(&l) || read.untouched(l) {
                    continue;
                }
                let unrefined = is_var(&cx.env[l], l) || cx.lets[l].is_some();
                if unrefined
                    && (any_occurs(&occurrences, ty)
                        || free_levels(ty, base).iter().any(|f| copied.contains(f)))
                {
                    copied.push(l);
                }
            }
            if copied.len() == before {
                break;
            }
        }
        copied.sort_unstable();
        let goal_folded = unrefined_goal(cx, &occurrences, &copied, goal, &goal_term, base)?;
        let today = as_written::Today {
            occurrences: &occurrences,
            copied: &copied,
            type_terms: &type_terms,
            goal_term: &goal_term,
            goal_exact: true,
            needs_goal: &std::cell::Cell::new(false),
            goal_folded: goal_folded.as_ref(),
            untouched: &read.untouched,
            shown: false,
        };
        if proofs_taken {
            let bound = with_proofs_taken(cx, &exprs, &today, base, span)?;
            return Ok(bound.map(|bound| (bound, normal)));
        }
        // The goal and the hypotheses are looked at as written first, as
        // `match` does ([`as_written`]), so that the arms show `0 < pick
        // True` and `0 < 1`, not what they compute to (`True = True`). No
        // `W-MATCH-UNCONFIRMED` here: a guard's goal is never too large to
        // read back unfolded, or `blocker` above would have refused it.
        let written = as_written::first(cx, &exprs, &today, goal, base, None, span)?;
        if let Some(w) = &written {
            let before_written = crate::undo::Snapshot::take(cx);
            let kept = crate::undo::attempt(cx, |cx| {
                let bound = bind_generalised(cx, &exprs, &today, Some(w), base, None)?;
                let checks = motive_checks_now(cx, base, &bound.extra, &bound.motive, span)?;
                Ok(checks.then_some(bound))
            })?
            .flatten();
            if let Some(bound) = kept {
                as_written::report_guard(w.outcome, span);
                w.count_kept(cx);
                return Ok(Some((bound, normal)));
            }
            // A motive that doesn't check leaves what it bound in `cx`.
            before_written.restore(cx);
            as_written::report_guard(as_written::Outcome::Unchecked, span);
        }
        let unbound = crate::undo::Snapshot::take(cx);
        let bound = bind_generalised(cx, &exprs, &today, None, base, None)?;
        if motive_checks_now(cx, base, &bound.extra, &bound.motive, span)? {
            return Ok(Some((bound, normal)));
        }
        // A program's `if` that used the condition's proof is
        // `Decidable.elim` on its decision: generalised with the decision's
        // proofs carried along the equation ([`Transport`]), as a `match`
        // on the decision's test is.
        unbound.restore(cx);
        let transport = Some(Transport::new(cx)?);
        let bound = bind_generalised(cx, &exprs, &today, None, base, transport)?;
        if motive_checks_now(cx, base, &bound.extra, &bound.motive, span)? {
            return Ok(Some((bound, normal)));
        }
        Ok(None)
    })();
    match prepared {
        Ok(Some(prepared)) => Ok(Some(prepared)),
        Err(e) if crate::undo::fatal(&e) && !crate::undo::recoverable(cx, &e) => Err(e),
        failed => {
            if let Err(e) = &failed
                && crate::undo::recoverable(cx, e)
            {
                crate::undo::recovered(cx);
            }
            snapshot.restore(cx);
            Ok(None)
        }
    }
}

/// [`refined_guard`]'s two cases, once the goal is generalised as `bound`
/// with the condition's normal form `normal`; `mark` is where the context
/// stood before.
#[allow(clippy::too_many_arguments)]
fn guard_arms(
    cx: &mut Ctx,
    bound: Bound,
    normal: Term,
    scrutinee: &Term,
    span: stitchwort_syntax::Span,
    bool_data: DataId,
    (mark, base): (crate::check::Mark, usize),
    arm: &mut dyn FnMut(&mut Ctx, bool, &Value, usize) -> Result<Term>,
) -> Result<Option<Term>> {
    let g = cx.g();
    let Bound {
        extra,
        equations,
        copies,
        motive,
        ..
    } = bound;
    let x = base;
    let copies: Rc<[(usize, usize)]> = copies.into();
    let equation = equations[0].1;
    // Within the arms, a proof whose type still has the condition where the
    // goal has `True` or `False` is carried along the equation, as in a
    // `match`'s arms (`Ctx::along_match_equation`).
    let known = cx.scrutinees.len();
    cx.scrutinees.push((base, normal, span, x, Some(equation)));
    cx.e.decl.guard_refined.borrow_mut().push(span);
    let shown = crate::arm_display::note_scrutinees(cx, [scrutinee].into_iter(), base, &equations);
    let body = (|| -> Result<Term> {
        let goal_term = cx.quote_folded(&motive)?;
        let mut cases: [Option<Term>; 2] = [None, None];
        let mut failed = Vec::new();
        let mut case = |cx: &mut Ctx, holds: bool| -> Result<Term> {
            let value = Value::Ctor(bool_data, usize::from(holds), Vec::new().into());
            let goal = stitchwort_core::value::eval(&g, &cx.env, &goal_term)?;
            let refined = cx.refined(x, &value, &goal)?;
            let case_goal = refined.goal.clone();
            let saved_values = cx.narrow_refined(refined);
            let saved_copies = std::mem::replace(&mut cx.guard_copies, copies.clone());
            let case_mark = cx.mark();
            let result = arm(cx, holds, &case_goal, equation);
            cx.reset(case_mark);
            cx.guard_copies = saved_copies;
            cx.restore_values(saved_values);
            result
        };
        for holds in [true, false] {
            match case(cx, holds) {
                Ok(term) => cases[usize::from(holds)] = Some(term),
                Err(e) if crate::undo::stops_arms(&e) || g.machine.budget.exhausted().is_some() => {
                    let stop = crate::retries::stopped_beside(cx, e, failed);
                    return Err(match holds {
                        true => crate::arms_after_stop::looked_at(cx, stop, 0..1, &mut |cx, _| {
                            case(cx, false).map(|_| ())
                        }),
                        false => stop,
                    });
                }
                Err(e) => failed.push(e),
            }
        }
        if let Some((first, failed)) = crate::undo::first_failed(failed) {
            cx.e.attempt.branch_errors.borrow_mut().extend(failed);
            return Err(first);
        }
        let branches: Vec<stitchwort_core::term::Branch> = cases
            .into_iter()
            .map(|body| stitchwort_core::term::Branch {
                names: Vec::new(),
                body: body.map(Rc::new),
            })
            .collect();
        Ok(Term::Loc(
            span,
            Rc::new(Term::Case(cx.level() - 1 - x, bool_data, branches.into())),
        ))
    })();
    crate::arm_display::forget_scrutinees(cx, shown);
    cx.e.decl.guard_refined.borrow_mut().pop();
    cx.scrutinees.truncate(known);
    let result = body.and_then(|body| {
        lift::draft_with(
            cx,
            base,
            extra,
            body,
            &motive,
            span,
            false,
            Some((vec![x], vec![Some(equation)])),
        )
    });
    cx.reset(mark);
    result.map(Some)
}

/// The level of the variable a guard's condition `scrutinee` is, if it is
/// one the guard can split where it is ([`refined_in_place`]): a variable
/// of the context, not a `let`, that the arms below don't split.
fn in_place_level(cx: &Ctx, scrutinee: &Term, base: usize) -> Result<Option<usize>> {
    let g = cx.g();
    Ok(
        match stitchwort_core::value::force(&g, cx.eval(scrutinee)?)? {
            Value::Neutral(Head::Var(level, _, _), spine)
                if spine.is_empty()
                    && level < base
                    && is_var(&cx.env[level], level)
                    && cx.lets[level].is_none()
                    && !cx.guard_splits.contains(&level) =>
            {
                Some(level)
            }
            _ => None,
        },
    )
}

/// [`refined_guard`] for a condition that is a variable of the context,
/// `level`, which the arms don't split again: it is split where it is, as
/// `match` splits a variable, so that in each arm the variable is `True`
/// or `False` wherever it appears, under any name. The equation `arm` is
/// given reads `True = True` (or `False = False`) once split.
fn refined_in_place(
    cx: &mut Ctx,
    level: usize,
    scrutinee: &Term,
    span: stitchwort_syntax::Span,
    goal: &Value,
    arm: &mut dyn FnMut(&mut Ctx, bool, &Value, usize) -> Result<Term>,
) -> Result<Term> {
    let g = cx.g();
    let base = cx.level();
    // The split substitutes the variable, as `match` on it does.
    crate::check::unpin_parameter_types(cx, level)?;
    let bool_data = crate::check::builtin_data(cx, stitchwort_core::registry::Builtin::Bool)?;
    let goal_term = cx.quote_folded(goal)?;
    cx.e.decl.guard_refined.borrow_mut().push(span);
    let no_copies = std::mem::replace(&mut cx.guard_copies, Rc::from([]));
    let body = (|| -> Result<Term> {
        let mut cases: [Option<Term>; 2] = [None, None];
        let mut failed = Vec::new();
        for holds in [true, false] {
            let ctor = usize::from(holds);
            let value = Value::Ctor(bool_data, ctor, Vec::new().into());
            let goal = stitchwort_core::value::eval(&g, &cx.env, &goal_term)?;
            let refined = cx.refined(level, &value, &goal)?;
            let case_goal = refined.goal.clone();
            let saved_values = cx.narrow_refined(refined);
            let case_mark = cx.mark();
            let result = (|| -> Result<Term> {
                let equation = Term::Eq(
                    Some(Rc::new(Term::Data(bool_data, Vec::new()))),
                    Rc::new(scrutinee.clone()),
                    Rc::new(Term::Ctor(bool_data, ctor, Vec::new())),
                );
                let ty = cx.eval(&equation)?;
                let ty_term = cx.quote_folded(&ty)?;
                cx.bind(GUARD_EQUATION, ty);
                let body = arm(cx, holds, &case_goal, base)?;
                Ok(Term::let_(GUARD_EQUATION.into(), ty_term, Term::Refl, body))
            })();
            cx.reset(case_mark);
            cx.restore_values(saved_values);
            match result {
                Ok(term) => cases[ctor] = Some(term),
                Err(e) if crate::undo::stops_arms(&e) || g.machine.budget.exhausted().is_some() => {
                    return Err(crate::retries::stopped_beside(cx, e, failed));
                }
                Err(e) => failed.push(e),
            }
        }
        if let Some((first, failed)) = crate::undo::first_failed(failed) {
            cx.e.attempt.branch_errors.borrow_mut().extend(failed);
            return Err(first);
        }
        let branches: Vec<stitchwort_core::term::Branch> = cases
            .into_iter()
            .map(|body| stitchwort_core::term::Branch {
                names: Vec::new(),
                body: body.map(Rc::new),
            })
            .collect();
        Ok(Term::Loc(
            span,
            Rc::new(Term::Case(base - 1 - level, bool_data, branches.into())),
        ))
    })();
    cx.guard_copies = no_copies;
    cx.e.decl.guard_refined.borrow_mut().pop();
    lift::draft(cx, base, Vec::new(), body?, goal, span)
}

/// A `match` with expression scrutinees, generalised: now, or, if what its
/// generalisation reads holds an unknown not solved yet, once it is solved
/// (step 4.0 of stage 4, D2090; docs/proposals/postponement.md). The
/// occurrence test and the motive check are choices that change the
/// outcome (which hypotheses are refined, whether the `match` is
/// accepted), so neither is made from an unknown: the `match` waits, whole,
/// as a queued [`WaitingMatch`], and a placeholder stands for it. What it
/// waits for is [`blocker`]'s. (`cases`' split doesn't come here: it never
/// waits, [`generalised_split`].)
#[allow(clippy::too_many_arguments)]
fn generalised(
    cx: &mut Ctx,
    columns: Vec<Column>,
    exprs: Vec<Scrut>,
    alts: &[Alt],
    absurd: &[Vec<Pattern>],
    span: stitchwort_syntax::Span,
    kind: MatchKind,
    goal: &Value,
    base: usize,
) -> Result<Term> {
    let read = match blocked(cx, &exprs, goal, base, span)? {
        Ok(read) => read,
        Err(m) => return waiting(cx, columns, exprs, alts, absurd, span, kind, goal, m),
    };
    generalised_now(
        cx, columns, exprs, alts, absurd, span, kind, goal, base, read,
    )
}

/// [`generalised`]'s look for an unknown to wait for (`Err`), or what it
/// read on the way. Out of line, and the reading boxed, so that the
/// alternatives' checks don't stand on them (SW-6809).
#[inline(never)]
fn blocked(
    cx: &mut Ctx,
    exprs: &[Scrut],
    goal: &Value,
    base: usize,
    span: stitchwort_syntax::Span,
) -> Result<std::result::Result<Box<Read>, usize>> {
    let mut read = Box::<Read>::default();
    if let Some(m) = blocker(cx, exprs, goal, base, None, &mut read)
        .map_err(|e| ran_out_at(e, span, "while generalising this `match`"))?
    {
        return Ok(Err(m));
    }
    Ok(Ok(read))
}

/// [`generalised`]'s `match` put aside until unknown `m` is solved. Out of
/// line, so that the frame nested `match`es stand on doesn't hold it
/// (SW-6782).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn waiting(
    cx: &mut Ctx,
    columns: Vec<Column>,
    exprs: Vec<Scrut>,
    alts: &[Alt],
    absurd: &[Vec<Pattern>],
    span: stitchwort_syntax::Span,
    kind: MatchKind,
    goal: &Value,
    m: usize,
) -> Result<Term> {
    crate::queue::note_match_waited(cx.e);
    if crate::trace::match_on() {
        eprintln!("[match] waits: what it matches on isn't known, blocked on ?{m}");
    }
    let error = motive_error(
        span,
        "this `match` can't be generalised: what it matches on isn't known",
    );
    let error = match exprs.first() {
        Some(s) => error.with_label(s.span, "nothing worked out what this is"),
        None => error,
    };
    let check = WaitingMatch {
        columns,
        exprs,
        alts: alts.to_vec(),
        absurd: absurd.to_vec(),
        span,
        kind,
        goal: goal.clone(),
    };
    crate::queue::queue(cx, Rc::new(check), crate::queue::on(m), goal.clone(), error)
}

/// The type of variable `l`, read back unfolded for the occurrence test,
/// or as written if that is too large or too long to compute (then with
/// `true`): a hypothesis such as `big: q (grow 30 (Leaf x))` that is only
/// along for the ride then doesn't make the `match` run out (SW-4091), nor
/// one that mentions a graph search build the graph (SW-6127). The test may then miss
/// a scrutinee hidden inside one of its calls, leaving that hypothesis
/// unrefined (as the generalisation as written does); the motive is
/// checked as usual. A `match` that refines such a hypothesis says so
/// (`W-MATCH-UNCONFIRMED`, [`generalised_now`]).
fn read_type(cx: &Ctx, base: usize, l: usize) -> std::result::Result<(Term, bool), ResourceError> {
    crate::check::quote_or_written(&cx.g(), base, &cx.types[l])
}

/// The goal as the occurrence test reads it, cheaply where it can be
/// (SW-4637): [`mixed_goal`]'s read-back, with the calls kept folded where
/// no scrutinee can be hidden.
struct MixedGoal {
    term: Term,
    /// Whether some call was kept folded: otherwise `term` is the goal read
    /// back unfolded, exactly.
    kept: bool,
    /// The variables the kept calls may mention once unfolded.
    hidden: HashSet<usize>,
    /// Whether a kept call may hold an unknown.
    hidden_unknown: bool,
}

/// Nodes of a goal read back unfolded below which [`mixed_goal`] keeps no
/// call folded: reading it is cheap, and computing the scrutinees' normal
/// forms first may not be.
const MIXED_FROM_NODES: u64 = 4096;

/// Steps [`mixed_goal`] may take computing a scrutinee's normal form, which
/// the occurrence test may not need to compute at all (SW-1096).
const MIXED_NORMAL_STEPS: u64 = 50_000;

/// Nodes a scrutinee's normal form may have for [`mixed_goal`] to run.
const MIXED_NORMAL_NODES: u64 = 1 << 14;

/// The goal read back unfolded for the occurrence test, but with a call
/// kept as written where none of `exprs` can occur in its unfolding nor
/// have its unfolding as a part, when no scrutinee occurs in the result.
/// A goal of under [`MIXED_FROM_NODES`] nodes is read back unfolded, with
/// nothing kept. `None` where it can't tell (a scrutinee with no free
/// variable, or too costly to compute) or where a scrutinee does occur:
/// the caller then reads the goal back unfolded, as before.
///
/// The argument. Let `n` be a scrutinee's normal form and `r` one of its
/// free variables. A call is kept folded only if, for every scrutinee, its
/// value can't mention such an `r` (so its unfolding can't either:
/// [`untouched`]'s argument), and its unfolding has more nodes than any
/// `n`. An occurrence of `n` in the unfolded goal then can't lie inside a
/// kept call's unfolding (it mentions `r`), nor hold one as a proper part
/// (it is smaller than that part), so it lies outside every kept call,
/// where this read-back is the unfolded one: it occurs here too. So if no
/// scrutinee occurs here, none occurs in the goal read back unfolded, and
/// the test's answer is the same. `hidden` collects the kept calls'
/// variables, which the unfolded goal may mention where this doesn't.
fn mixed_goal(cx: &Ctx, exprs: &[Scrut], goal: &Value, base: usize) -> Result<Option<MixedGoal>> {
    let g = cx.g();
    let recover = |e: Diagnostic| -> Result<Option<MixedGoal>> {
        if crate::undo::recoverable(cx, &e) {
            crate::undo::recovered(cx);
            Ok(None)
        } else {
            Err(e)
        }
    };
    match quote_at_most(&g, base, goal, MIXED_FROM_NODES) {
        Ok(Some(term)) => {
            return Ok(Some(MixedGoal {
                term,
                kept: false,
                hidden: HashSet::default(),
                hidden_unknown: false,
            }));
        }
        Ok(None) => {}
        Err(e) => return recover(e.into()),
    }
    let mut normals: Vec<(Term, Vec<usize>)> = Vec::with_capacity(exprs.len());
    for s in exprs {
        let normal = match &s.normal {
            Some(normal) => normal.clone(),
            None => {
                let mut remaining = MIXED_NORMAL_STEPS;
                let computed = g.machine.budget.limited(&mut remaining, || -> Result<_> {
                    let value = cx.eval(&s.term)?;
                    Ok(quote_at_most(&g, base, &value, MIXED_NORMAL_NODES)?)
                });
                match computed {
                    Ok(Some(Some(normal))) => normal,
                    Ok(_) => return Ok(None),
                    Err(e) => return recover(e),
                }
            }
        };
        let mut certain = free_levels(&normal, base);
        certain.sort_unstable();
        certain.dedup();
        if certain.is_empty() {
            return Ok(None);
        }
        normals.push((normal, certain));
    }
    let cap = (normals.iter())
        .map(|(n, _)| crate::search::size(n))
        .max()
        .unwrap_or(0) as u64;
    let mut hidden = HashSet::default();
    let mut hidden_unknown = false;
    let mut kept = false;
    let mut keep =
        |level: usize, call: &Value| -> std::result::Result<Option<Term>, ResourceError> {
            let Some((found, unknown)) = untouched::mentions(call) else {
                return Ok(None);
            };
            if (normals.iter()).any(|(_, certain)| certain.iter().all(|r| found.contains(r))) {
                return Ok(None);
            }
            if let Some(unfolded) = quote_at_most(&g, level, call, cap)? {
                return Ok(Some(unfolded));
            }
            hidden.extend(found);
            hidden_unknown |= unknown;
            kept = true;
            Ok(Some(stitchwort_core::value::quote_as_written(
                &g, level, call,
            )?))
        };
    let term = match stitchwort_core::value::quote_unfolded_keeping(&g, base, goal, &mut keep) {
        Ok(term) => term,
        Err(e) => return recover(e.into()),
    };
    if kept && normals.iter().any(|(n, _)| occurs(n, &term)) {
        return Ok(None);
    }
    Ok(Some(MixedGoal {
        term,
        kept,
        hidden,
        hidden_unknown,
    }))
}

/// What [`blocker`] read, for the generalisation after it: the variables'
/// types as [`read_type`] reads them (with whether as written), and the
/// goal it read back unfolded (`None` where it didn't, or had to read as
/// written), so that they aren't read back again (SW-4600: a hypothesis
/// `sb: (x + c).bits = Float.Model.roundRatio num 1 (-1074) z` unfolds to
/// 884,024 nodes, read twice for each `match` in its scope; SW-6113: a type
/// too large to read unfolded ran to the size limit twice), and what it
/// found too large to read back.
#[derive(Default)]
struct Read {
    types: Vec<Option<(Term, bool)>>,
    goal: Option<Term>,
    /// The goal's error where it was too large to read back unfolded: the
    /// generalisation would run out the same way.
    too_large: Option<Diagnostic>,
    /// The variables whose types needn't be read at all ([`untouched`]):
    /// never copied, and not read here either.
    untouched: Vec<bool>,
}

impl Read {
    fn untouched(&self, l: usize) -> bool {
        self.untouched.get(l).copied().unwrap_or(false)
    }
}

/// The unknown a generalisation in context `base` would read unsolved, if
/// any:
/// - one in a scrutinee as elaborated or in its type, or in a variable's
///   type in scope, whatever made it (a lambda parameter's type, a `.field`
///   waiting for its receiver's type, a dictionary the obligations will
///   find): the occurrence test can't find a scrutinee in an unknown, nor
///   an unknown scrutinee anywhere. In a variable's type, though, an
///   unwritten lambda parameter's type (`parameter_metas`) isn't waited
///   for: it can't depend on the scrutinee, as it can't on a split
///   variable ([`crate::check::unpin_parameter_types`], SW-873), and often
///   only an alternative's use fixes it, as `check b` does `r`'s in `let
///   check := r => 3 ∈ r.items` before `match n == 0 with | True => check
///   b | …`, so waiting for it would wait for ever (SW-4590);
/// - one in the expected type that the queue still has to settle
///   ([`crate::queue::pending`]), except `own`, the type of the waiting
///   `match` asking, which it settles itself.
///
/// An ordinary unknown in the expected type isn't waited for: an inferred
/// `match`'s type is a new unknown ([`unknown_type`]) that only its
/// alternatives fix, so waiting for it would wait for ever. A motive check
/// it holds up is made when the helper is lifted ([`check_motive`]).
/// Frozen unknowns (a helper's call, a local definition, an open goal) are
/// never solved by elaboration, so never waited for.
fn blocker(
    cx: &Ctx,
    exprs: &[Scrut],
    goal: &Value,
    base: usize,
    own: Option<usize>,
    out: &mut Read,
) -> Result<Option<usize>> {
    let g = cx.g();
    let unsolved = |m: usize| g.meta_solution(m).is_none() && !cx.metas().meta_frozen(m);
    for s in exprs {
        for t in [&s.term, &s.ty_term] {
            let t = cx.e.zonk_keeping(t, base, &|_| true)?;
            if let Some(m) = first_meta(&t, &unsolved) {
                return Ok(Some(m));
            }
        }
    }
    // Where the unfolded read-back is too large (and the `match` would fail
    // with `E-RESOURCE`), the one as written: a call shows its arguments,
    // and an unknown in what it computes to comes from them, as a
    // definition's body is closed. (Not the folded one, which still computes
    // a call that steps at once: `grow 30 (Leaf x)` in a hypothesis, SW-4091.) One missed (in a helper not lifted yet) can only make
    // the motive check, or the kernel, reject the result. The error is
    // passed on in `out`, so that the generalisation doesn't read the
    // same value back again only to run out again; so is what was read
    // back unfolded, which it would read again.
    let found_too_large = std::cell::RefCell::new(None);
    // Only the goal's error is passed on: a variable's type is read as the
    // generalisation reads it ([`read_type`]), as written where too large,
    // and handed over either way. The goal's term and whether it is the
    // unfolded one.
    let read_goal = |v: &Value| -> Result<(Term, bool)> {
        match quote_internal(&g, base, v) {
            Err(e) => {
                let e: Diagnostic = e.into();
                match crate::undo::recoverable(cx, &e) {
                    true => {
                        found_too_large.borrow_mut().get_or_insert(e);
                        Ok((
                            stitchwort_core::value::quote_as_written(&g, base, v)?,
                            false,
                        ))
                    }
                    false => Err(e),
                }
            }
            Ok(t) => Ok((t, true)),
        }
    };
    // A type left unread can't wait for an unknown either: a solution is
    // closed, so it can't bring the scrutinee in ([`untouched`]).
    out.untouched = untouched::levels(cx, exprs, base)?;
    let parameters = cx.e.attempt.parameter_metas.borrow();
    let unsolved_in_scope = |m: usize| unsolved(m) && !parameters.contains_key(&m);
    out.types = vec![None; base];
    out.goal = None;
    let unknown = (|| {
        for l in 0..base {
            if out.untouched[l] {
                continue;
            }
            let (ty, shown) = read_type(cx, base, l)?;
            if let Some(m) = first_meta(&ty, &unsolved_in_scope) {
                return Ok(Some(m));
            }
            out.types[l] = Some((ty, shown));
        }
        if cx.e.attempt.queue.len() == 0 {
            return Ok(None);
        }
        let pending = crate::queue::pending(cx)?;
        let is_pending = |m: usize| pending.contains(&m) && Some(m) != own;
        let (goal_term, unfolded) = read_goal(goal)?;
        let m = first_meta(&goal_term, &is_pending);
        if unfolded {
            out.goal = Some(goal_term);
        }
        Ok(m)
    })();
    out.too_large = found_too_large.into_inner();
    unknown
}

/// The first unknown in `t` that `which` picks.
fn first_meta(t: &Term, which: &dyn Fn(usize) -> bool) -> Option<usize> {
    t.subterms().find_map(|(t, _)| match t {
        Term::Meta(m) if which(*m) => Some(*m),
        _ => None,
    })
}

/// A generalised `match` waiting for an unknown its generalisation would
/// read ([`generalised`], [`blocker`]). Its scrutinees are kept as
/// elaborated (invariant 6): each was inferred with no expected type, so
/// nothing learnt later would elaborate it differently; what it holds that
/// waits is its own queued checks, which resume on their own. Its
/// alternatives are kept as syntax, elaborated when it is resumed. Its
/// defaults are the empty row for the open row of what it matches on and, in
/// the last check of a body, what its own alternatives say of a lambda
/// parameter's type ([`WaitingMatch::ask_alternatives`]). An unknown still
/// unsolved at the end is reported as finishing would report it.
struct WaitingMatch {
    columns: Vec<Column>,
    exprs: Vec<Scrut>,
    alts: Vec<Alt>,
    absurd: Vec<Vec<Pattern>>,
    span: stitchwort_syntax::Span,
    kind: MatchKind,
    goal: Value,
}

impl WaitingMatch {
    /// What it matches on and its expected type, evaluated afresh, so that a
    /// call stuck on an unknown solved since computes (as a waiting
    /// comparison's sides are), and what it still waits for ([`blocker`]).
    fn read_again(
        &self,
        cx: &mut Ctx,
        read: &mut Read,
    ) -> Result<(Vec<Scrut>, Value, Option<usize>)> {
        let g = &cx.g();
        let base = cx.level();
        let goal = cx.eval(&cx.quote_folded(&self.goal)?)?;
        for l in 0..base {
            let ty = cx.quote_folded(&cx.types[l])?;
            let value = cx.eval(&ty)?;
            cx.set_type(l, value);
        }
        let mut exprs = self.exprs.clone();
        for s in &mut exprs {
            s.normal = None;
            s.ty = cx.eval(&cx.quote_folded(&s.ty)?)?;
            s.ty_term = crate::check::quote_or_written(g, base, &s.ty)?.0;
        }
        // Its own type, which it settles, is pending only for others.
        let own = match stitchwort_core::value::force(g, goal.clone())? {
            Value::Neutral(Head::Meta(m), _) => Some(m),
            _ => None,
        };
        let blocked = blocker(cx, &exprs, &goal, base, own, read)?;
        Ok((exprs, goal, blocked))
    }

    /// Solves the unknown `m` that this waits on, and nothing else, with what
    /// the alternatives make of it (SW-929): they are checked with it still
    /// unknown, which makes the choices that the `match` waits to make, and
    /// all of that is undone but the solution, a closed term. The `match` is
    /// then resumed as if the solution had been written, with every choice
    /// and check made anew. Whether it was solved.
    fn ask_alternatives(&self, cx: &mut Ctx, m: usize) -> Result<bool> {
        let before = crate::undo::Snapshot::take(cx);
        let known = before.metas();
        let base = cx.level();
        let e = cx.e;
        let said = e.decl.last_check.asking(|| -> Result<Option<Term>> {
            let mut read = Box::<Read>::default();
            let (exprs, goal, _) = self.read_again(cx, &mut read)?;
            generalised_now(
                cx,
                self.columns.clone(),
                exprs,
                &self.alts,
                &self.absurd,
                self.span,
                self.kind,
                &goal,
                base,
                read,
            )?;
            let g = cx.g();
            if g.meta_solution(m).is_none() {
                return Ok(None);
            }
            let said =
                cx.e.zonk(&quote_internal(&g, 0, &crate::queue::on(m))?, 0)?;
            // An unknown made since is undone with the rest.
            Ok(first_meta(&said, &|n| n == m || n >= known)
                .is_none()
                .then_some(said))
        });
        before.restore(cx);
        let Some(said) = said? else {
            return Ok(false);
        };
        let said = stitchwort_core::value::eval(&cx.g(), &[], &said)?;
        cx.unify(&crate::queue::on(m), &said)
    }
}

impl crate::queue::Check for WaitingMatch {
    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        let base = cx.level();
        let mut read = Read::default();
        let (exprs, goal, blocked) = self.read_again(cx, &mut read)?;
        if let Some(m) = blocked {
            return Ok(crate::queue::Resumed::Waiting(crate::queue::on(m)));
        }
        let mark = cx.mark();
        // As [`check_match_retried`]: the late search is for a `match` that
        // waited too, such as the one a loop's law is given for each turn.
        let mut read = Some(Box::new(read));
        let result = crate::unfold_path::late_retried(
            cx,
            |cx| {
                generalised_now(
                    cx,
                    self.columns.clone(),
                    exprs.clone(),
                    &self.alts,
                    &self.absurd,
                    self.span,
                    self.kind,
                    &goal,
                    base,
                    read.take().unwrap_or_default(),
                )
            },
            || as_written::report_late_retried(self.span),
        );
        let result = result.map_err(|e| near::explained_waiting(cx, self, &exprs, &goal, mark, e));
        cx.reset(mark);
        Ok(crate::queue::Resumed::Done(result?))
    }

    fn stuck_error(&self, e: &crate::Elaborator, blocker: Option<usize>) -> Option<Diagnostic> {
        // Still waiting at the end on an unknown no check of the queue
        // fills: what finishing reports for it (a lambda parameter's type).
        let m = blocker?;
        if e.attempt.store.mirrors.is_unfilled(m) {
            return None;
        }
        let error = e.unsolved_error(m);
        // An unknown in what the `match` is on, which its arms would have
        // settled (`| Ok request => price request`) had they been read.
        // Only for a written `match e with`: a clause lambda, `e |> match …`,
        // is already the other way round (and may still wait, under an
        // ability row).
        let matched = matches!(self.kind, MatchKind::Match)
            && (self.exprs.iter()).any(|s| {
                [&s.term, &s.ty_term]
                    .iter()
                    .any(|t| first_meta(t, &|x| x == m).is_some())
            });
        Some(if matched {
            error.with_note(
                "a `match` reads its arms only once it knows the type of what it matches, so \
                 the arms can't say what this is; written the other way round, `e |> match` \
                 with the arms after it, they are read first and may",
            )
        } else {
            error
        })
    }

    fn default_priority(&self) -> Option<crate::queue::Priority> {
        Some(crate::queue::Priority::EmptyRow)
    }

    /// What it matches on may be, or hold, a call that waited itself (a
    /// method of `match Some 1 with …`, until the literal is a `Nat`), whose
    /// type then says a row that nothing has settled: `{e} List b`, for a
    /// `map`. `infer` settles such a row as empty where the call is known at
    /// once; this gives it the default it has at the end of the declaration
    /// ([`Elaborator::settle_rows`]), which comes after helpers are lifted
    /// (SW-8702).
    ///
    /// A lambda parameter's type is what its own alternatives say, asked only
    /// in the last check of a body ([`crate::last_check`]). Not another
    /// unknown, such as the `a` of `match read text with | Some n => …`,
    /// `read: Text → Option a`: the arms of a written `match` don't say what
    /// it matches (docs/syntax.md, "Clause lambdas"; `e |> match` is for that).
    fn apply_default(&self, cx: &mut Ctx) -> Result<bool> {
        let mut settled = false;
        while let (_, _, Some(m)) = self.read_again(cx, &mut Read::default())? {
            // Read first: asking the alternatives adds to it.
            let parameter = cx.e.attempt.parameter_metas.borrow().contains_key(&m);
            if !crate::rows::default_row(cx, m)?
                && !(parameter
                    && cx.e.decl.last_check.asks_alternatives()
                    && self.ask_alternatives(cx, m)?)
            {
                return Ok(false);
            }
            settled = true;
        }
        Ok(settled)
    }

    fn display(&self, _cx: &Ctx) -> Option<String> {
        Some("match … with …".into())
    }

    fn settles_type(&self) -> bool {
        // An expected type that is an unknown (an inferred `match`'s,
        // `unknown_type`) is fixed by the alternatives once it resumes: a
        // comparison meeting it meanwhile waits for it (stage 6).
        true
    }
}

/// [`generalised`], now: nothing it reads is waited for.
///
/// Every nested `match` in the alternatives stands on this frame, so what
/// only reading and binding need is out of line ([`generalised_read`],
/// [`generalised_bind`]) and kept in a box (SW-6782).
#[allow(clippy::too_many_arguments)]
fn generalised_now(
    cx: &mut Ctx,
    columns: Vec<Column>,
    exprs: Vec<Scrut>,
    alts: &[Alt],
    absurd: &[Vec<Pattern>],
    span: stitchwort_syntax::Span,
    kind: MatchKind,
    goal: &Value,
    base: usize,
    // What [`blocker`] read back, and found too large to read back: the
    // read-back below would run out the same way.
    read_before: Box<Read>,
) -> Result<Term> {
    let mut p = match generalised_read(cx, columns, exprs, span, goal, base, None, read_before)? {
        Readied::Ready(p) => p,
        Readied::Unconfirmed(u) => {
            let (columns, exprs, e) = *u;
            return unconfirmed_now(
                cx, columns, exprs, alts, absurd, span, kind, goal, base, None, e, true,
            );
        }
    };
    let binding = generalised_bind(cx, &mut p, base, None, span)?;
    generalised_usual(cx, p, binding, alts, absurd, span, kind, base)
}

/// [`generalised_now`]'s warnings once the alternatives checked as `term`.
#[inline(never)]
fn after_generalised(
    cx: &mut Ctx,
    p: &mut Prepared,
    refined_as_shown: bool,
    span: stitchwort_syntax::Span,
    term: Result<Term>,
) -> Result<Term> {
    if refined_as_shown && term.is_ok() {
        warn_unconfirmed(cx, exprs_span(&p.exprs, span));
    }
    if term.is_ok()
        && let Some(chosen) = &p.chosen
    {
        chosen.warn_if_solved(cx)?;
    }
    term
}

/// [`generalised_now`]'s alternatives for a `match` written in the source,
/// retried with a hidden equation if they fail ([`with_hidden_equation`]).
#[allow(clippy::too_many_arguments, clippy::boxed_local)]
#[inline(never)]
fn generalised_usual(
    cx: &mut Ctx,
    mut p: Box<Prepared>,
    binding: Box<Binding>,
    alts: &[Alt],
    absurd: &[Vec<Pattern>],
    span: stitchwort_syntax::Span,
    kind: MatchKind,
    base: usize,
) -> Result<Term> {
    let Binding {
        before_bind,
        bound,
        motive_later,
        as_written,
        refined_as_shown,
    } = *binding;
    let not_found = std::mem::take(&mut p.not_found);
    let term = with_hidden_equation(
        cx,
        &p.exprs,
        (base, &p.targets.normals, span, &p.targets.goal_term),
        before_bind,
        not_found,
        |cx, exprs, first, not_found| {
            let (bound, motive_later) = match first {
                Some(first) => first,
                None => bound_again(cx, &p, exprs, as_written, base, span)?,
            };
            in_arms(
                cx,
                &p.columns,
                exprs,
                alts,
                absurd,
                span,
                kind,
                base,
                bound,
                motive_later,
                &p.targets.normals,
                not_found,
                false,
            )
        },
        (bound, motive_later),
    );
    after_generalised(cx, &mut p, refined_as_shown, span, term)
}

/// Binds the scrutinees again, as [`generalised_bind`] bound them, for
/// [`with_hidden_equation`]: the usual way's other two attempts (a `cases`'
/// and a decision's) name every scrutinee, so never retry. Its last attempt,
/// with the goal's proofs taken out, names none, so a motive that needed it
/// needs it again here (SW-6910); tried only after the usual way fails, as in
/// [`bind_usual`].
#[inline(never)]
fn bound_again(
    cx: &mut Ctx,
    p: &Prepared,
    exprs: &[Scrut],
    as_written: bool,
    base: usize,
    span: stitchwort_syntax::Span,
) -> Result<(Box<Bound>, bool)> {
    let occurrences = p.targets.occurrences();
    let needs_goal = std::cell::Cell::new(false);
    let today = p.targets.today(&occurrences, &needs_goal);
    let w = p.written.as_ref().filter(|_| as_written);
    let before = crate::undo::Snapshot::take(cx);
    crate::trace::match_pass("hidden equation");
    let usual = (|| -> Result<(Bound, bool)> {
        let bound = bind_generalised(cx, exprs, &today, w, base, None)?;
        let later = w.is_none() && check_motive(cx, base, &bound, span)?;
        Ok((bound, later))
    })();
    let (bound, later) = match usual {
        Err(e) if e.did_not_apply == Some(DidNotApply::MatchMotive) && w.is_none() => {
            before.restore(cx);
            let taken = match with_proofs_taken(cx, exprs, &today, base, span)? {
                Some(bound) => Some(bound),
                None => with_fields_taken(cx, exprs, &today, base, span)?,
            };
            (taken.ok_or(e)?, false)
        }
        other => other?,
    };
    Ok((Box::new(bound), later))
}

/// The `cases` trace's phase for reading the goal and the hypotheses back
/// unfolded for the occurrence test.
const READ_UNFOLDED: &str = "generalise: read back unfolded";

/// What [`generalised_now`]'s occurrence test reads.
struct Targets {
    /// Each variable's type read back (`refl` for one never read).
    type_terms: Vec<Term>,
    /// Which of them were read as written, too large unfolded.
    shown: Vec<bool>,
    untouched: Vec<bool>,
    /// Each scrutinee's normal form, `None` where it occurs nowhere.
    normals: Vec<Option<Term>>,
    /// The variables to copy, in order of level.
    copied: Vec<usize>,
    goal_term: Term,
    /// Whether `goal_term` is the goal read back unfolded, exactly.
    goal_exact: bool,
    goal_folded: Option<Term>,
}

impl Targets {
    fn occurrences(&self) -> Vec<Option<&Term>> {
        self.normals.iter().map(Option::as_ref).collect()
    }

    fn today<'a>(
        &'a self,
        occurrences: &'a [Option<&'a Term>],
        needs_goal: &'a std::cell::Cell<bool>,
    ) -> as_written::Today<'a> {
        as_written::Today {
            occurrences,
            copied: &self.copied,
            type_terms: &self.type_terms,
            goal_term: &self.goal_term,
            goal_exact: self.goal_exact,
            needs_goal,
            goal_folded: self.goal_folded.as_ref(),
            untouched: &self.untouched,
            shown: false,
        }
    }
}

/// What [`generalised_read`] found, for [`generalised_now`] to bind and
/// check the alternatives under.
struct Prepared {
    columns: Vec<Column>,
    exprs: Vec<Scrut>,
    targets: Targets,
    written: Option<as_written::Written>,
    not_found: Vec<(usize, Diagnostic)>,
    chosen: Option<ChosenGoal>,
}

enum Readied {
    Ready(Box<Prepared>),
    /// Too large to read back: as written, unconfirmed, for this reason.
    Unconfirmed(Box<(Vec<Column>, Vec<Scrut>, Diagnostic)>),
}

/// [`generalised_now`]'s reading: the targets, the variables to copy, the
/// generalisation as written, and what isn't found. `read_before` comes
/// boxed so that [`generalised`]'s frame, which the alternatives stand on,
/// doesn't hold it.
#[allow(clippy::too_many_arguments, clippy::boxed_local)]
#[inline(never)]
fn generalised_read(
    cx: &mut Ctx,
    columns: Vec<Column>,
    exprs: Vec<Scrut>,
    span: stitchwort_syntax::Span,
    goal: &Value,
    base: usize,
    skip: Option<Skip>,
    mut read_before: Box<Read>,
) -> Result<Readied> {
    let g = cx.g();
    if let Some(e) = read_before.too_large.take() {
        let e = ran_out_at(e, span, "while generalising this `match`");
        return Ok(Readied::Unconfirmed(Box::new((columns, exprs, e))));
    }
    // What the scrutinees are looked for in: the variables' types and the
    // goal, as types hold them.
    let in_match = |e: stitchwort_core::budget::ResourceError| {
        ran_out_at(e.into(), span, "while generalising this `match`")
    };
    // Each variable's type, with whether it was read as written, and the
    // goal, with how it was read.
    type ReadBack = (Vec<(Term, bool)>, Term, Option<MixedGoal>);
    let read = || -> Result<ReadBack> {
        let type_terms: Vec<(Term, bool)> = (0..base)
            .map(
                |l| match skip.is_some_and(|skip| skip(cx, l)) || read_before.untouched(l) {
                    // Never copied, so never read (`cannot_occur` passes over it).
                    true => Ok((Term::Refl, false)),
                    false => match read_before.types.get_mut(l).and_then(Option::take) {
                        Some(read) => Ok(read),
                        None => read_type(cx, base, l).map_err(in_match),
                    },
                },
            )
            .collect::<Result<_>>()?;
        // Read with calls kept folded where no scrutinee can be hidden in
        // them, which is enough for the occurrence test; what keeps the
        // goal's term reads it unfolded, as before (`unfolded_goal`).
        let (goal_term, mixed) = match read_before.goal.take() {
            Some(goal_term) => (goal_term, None),
            None => match mixed_goal(cx, &exprs, goal, base)? {
                Some(m) if m.kept => (m.term.clone(), Some(m)),
                Some(m) => (m.term, None),
                None => (quote_internal(&g, base, goal).map_err(in_match)?, None),
            },
        };
        Ok((type_terms, goal_term, mixed))
    };
    let (type_terms, mut goal_term, mut mixed) = match case_phase(&g, READ_UNFOLDED, read) {
        Ok(read) => read,
        // Too large to read back unfolded, so the usual occurrence test
        // can't run and this `match` fails today: as written, unconfirmed.
        Err(e) if crate::undo::recoverable(cx, &e) => {
            return Ok(Readied::Unconfirmed(Box::new((columns, exprs, e))));
        }
        Err(e) => return Err(e),
    };
    // Which variables' types were read as written, too large unfolded.
    let (mut type_terms, shown): (Vec<Term>, Vec<bool>) = type_terms.into_iter().unzip();
    let untouched: Vec<bool> = (0..base).map(|l| read_before.untouched(l)).collect();
    let (mut normals, unread, cut) = case_phase(&g, "generalise: compute the scrutinee", || {
        normals(cx, &exprs, &type_terms, &goal_term, base)
    })?;
    // Whether what the scrutinee computes to is in what the `match` refines.
    // Where neither of two that overlap is, there is nothing to generalise,
    // so nothing to choose between them for: each is a value the arms take
    // apart, as a helper's arguments would be.
    let refines = |normal: &Term| {
        let found = [Some(normal)];
        any_occurs(&found, &goal_term) || type_terms.iter().any(|ty| any_occurs(&found, ty))
    };
    for (s, normal) in exprs.iter().zip(&normals) {
        if let (Some(again), Some(normal)) = (&s.again, normal)
            && refines(normal)
        {
            return Err(motive_error(span, again));
        }
    }
    // The first version's limitations (§4.4).
    for (i, a) in exprs.iter().enumerate() {
        for (j, b) in exprs.iter().enumerate() {
            if i == j {
                continue;
            }
            // With several scrutinees, each is read back in full.
            let (Some(a_normal), Some(b_normal)) = (&normals[i], &normals[j]) else {
                unreachable!("read back in full")
            };
            if occurs(a_normal, b_normal)
                && !(a.overlaps && !refines(a_normal) && !refines(b_normal))
            {
                return Err(motive_error(
                    span,
                    "one scrutinee of this `match` is part of another, which this version \
                     can't generalise",
                )
                .with_kind(Kind::ScrutineesOverlap)
                .with_label(a.span, "this is part of")
                .with_label(b.span, "this"));
            }
            if occurs(a_normal, &b.ty_term) {
                return Err(motive_error(
                    span,
                    "the type of one scrutinee of this `match` mentions another, which this \
                     version can't generalise",
                )
                .with_kind(Kind::ScrutineesOverlap)
                .with_label(b.span, "this one's type mentions")
                .with_label(a.span, "this one")
                .with_note(
                    "scrutinees that are variables are generalised together, so name both as \
                     parameters of a helper, `def go (n: Nat) (t: Tagged n): … := match n, t \
                     with …`, and call it with the two expressions (a local `def` does too)",
                ));
            }
        }
    }
    // The variables to copy: those whose types mention a scrutinee, and
    // those whose types mention a copied one.
    let occurrences: Vec<Option<&Term>> = normals.iter().map(Option::as_ref).collect();
    let mut copied = to_copy(cx, &occurrences, &type_terms, skip, &untouched, base);
    // A scrutinee's type can't mention a copied variable: its copy comes
    // after the scrutinee (§4.4's cycle).
    for s in &exprs {
        if free_levels(&s.ty_term, base)
            .iter()
            .any(|f| copied.contains(f))
        {
            return Err(motive_error(
                span,
                "this `match`'s type can't be built: a scrutinee's type mentions a variable \
                 whose type mentions the scrutinee",
            )
            .with_label(s.span, "this scrutinee"));
        }
    }
    // The goal read back unfolded, in place of the one read with calls kept
    // folded ([`mixed_goal`]); too large, as the `match` did when it read it
    // so at first: as written, unconfirmed.
    macro_rules! unfolded_goal {
        () => {
            match case_phase(&g, READ_UNFOLDED, || quote_internal(&g, base, goal)).map_err(in_match)
            {
                Ok(t) => {
                    goal_term = t;
                    mixed = None;
                }
                Err(e) if crate::undo::recoverable(cx, &e) => {
                    return Ok(Readied::Unconfirmed(Box::new((columns, exprs, e))));
                }
                Err(e) => return Err(e),
            }
        };
    }
    // The unfolded goal may mention a copy where a kept call hides it, and
    // a kept call may mention one that its unfolding doesn't.
    if let Some(m) = &mixed
        && (m.hidden.iter())
            .chain(&free_levels(&m.term, base))
            .any(|l| copied.contains(l))
    {
        unfolded_goal!();
    }
    let mut goal_folded = unrefined_goal(cx, &occurrences, &copied, goal, &goal_term, base)?;
    // The motive is then made from the goal's unfolded term.
    if mixed.is_some() && goal_folded.is_none() {
        unfolded_goal!();
    }
    let needs_goal = std::cell::Cell::new(false);
    let mut written = loop {
        let today = as_written::Today {
            occurrences: &occurrences,
            copied: &copied,
            type_terms: &type_terms,
            goal_term: &goal_term,
            goal_exact: mixed.is_none(),
            needs_goal: &needs_goal,
            goal_folded: goal_folded.as_ref(),
            untouched: &untouched,
            shown: false,
        };
        let written = case_phase(&g, "as written: other", || {
            as_written::first(cx, &exprs, &today, goal, base, skip, span)
        })?;
        if !needs_goal.replace(false) {
            break written;
        }
        unfolded_goal!();
    };
    // A scrutinee too long to compute was looked for as it is written, in a
    // goal and types that are computed, which can't show it so. A hypothesis
    // read as written can, as what a turn of a loop of adds is given does:
    // refined without the goal, it says nothing of what the arms are to prove.
    if written.is_none() && skip.is_none() && !any_occurs(&occurrences, &goal_term) {
        if cut {
            written = as_written::past_calls(cx, &exprs, goal, base)?
                .filter(|w| copied.is_empty() || w.in_goal(base));
        }
        // Or the goal is computed already, as an earlier `match` left it.
        if written.is_none()
            && copied.is_empty()
            && let Some((normal, taken)) =
                normal_in_computed(cx, &exprs, &normals, cut, &type_terms, &goal_term)?
        {
            let found = [Some(&normal)];
            let refined = to_copy(cx, &found, &type_terms, skip, &untouched, base);
            let of_type = free_levels(&exprs[0].ty_term, base);
            let in_goal = taken || any_occurs(&found, &goal_term);
            if (!refined.is_empty() || in_goal) && !of_type.iter().any(|l| refined.contains(l)) {
                crate::unfold_path::note_late(cx);
                copied = refined;
                normals = vec![Some(normal)];
                goal_folded = None;
                if mixed.is_some() {
                    unfolded_goal!();
                }
                if taken {
                    goal_term = fields_taken(cx, &goal_term)?;
                }
            }
        }
    }
    if skip.is_none()
        && let Some(found) = fields::found(
            cx,
            &exprs,
            fields::Before {
                normals: &normals,
                type_terms: &type_terms,
                goal_term: &goal_term,
                kept: mixed.is_some(),
                written: written.as_ref(),
                untouched: &untouched,
            },
            goal,
            base,
        )?
    {
        written = None;
        mixed = None;
        fields::Found {
            normals,
            type_terms,
            goal_term,
            copied,
            goal_folded,
        } = found;
    }
    let not_found = if skip.is_none() {
        let found = not_found(
            cx,
            &exprs,
            &normals,
            &unread,
            &copied,
            &type_terms,
            goal,
            &goal_term,
            mixed.as_ref(),
            goal_folded.as_ref(),
        )?;
        match found {
            Some(found) => found,
            None => {
                unfolded_goal!();
                not_found(
                    cx,
                    &exprs,
                    &normals,
                    &unread,
                    &copied,
                    &type_terms,
                    goal,
                    &goal_term,
                    None,
                    goal_folded.as_ref(),
                )?
                .expect("read back unfolded")
            }
        }
    } else {
        Vec::new()
    };
    let chosen = match skip {
        None => goal_unknowns(
            cx,
            &exprs,
            &normals,
            &unread,
            &copied,
            &type_terms,
            goal,
            &goal_term,
            base,
        )?,
        Some(_) => None,
    };
    Ok(Readied::Ready(Box::new(Prepared {
        columns,
        exprs,
        targets: Targets {
            type_terms,
            shown,
            untouched,
            normals,
            copied,
            goal_term,
            goal_exact: mixed.is_none(),
            goal_folded,
        },
        written,
        not_found,
        chosen,
    })))
}

/// The variables to copy: those whose types mention one of `occurrences`, and
/// those whose types mention a copied one, in order of level.
fn to_copy(
    cx: &Ctx,
    occurrences: &[Option<&Term>],
    type_terms: &[Term],
    skip: Option<Skip>,
    untouched: &[bool],
    base: usize,
) -> Vec<usize> {
    let mut copied: Vec<usize> = Vec::new();
    // Again until nothing is added: a type can mention a variable bound
    // after it (a split's equation, `c = MkChar code valid`, is bound before
    // the fields it names), which is copied only on a later pass.
    loop {
        let before = copied.len();
        for (l, ty) in type_terms.iter().enumerate() {
            if copied.contains(&l) || skip.is_some_and(|skip| skip(cx, l)) || untouched[l] {
                continue;
            }
            let free = free_levels(ty, base);
            // A `let`-bound variable is copied too, as a plain hypothesis: in
            // the alternatives its value is forgotten and only its (refined)
            // type is known.
            let unrefined = is_var(&cx.env[l], l) || cx.lets[l].is_some();
            if unrefined && (any_occurs(occurrences, ty) || free.iter().any(|f| copied.contains(f)))
            {
                copied.push(l);
            }
        }
        if copied.len() == before {
            break;
        }
    }
    copied.sort_unstable();
    copied
}

/// Steps [`normal_for_longer`] may take for each node of what the scrutinee
/// is looked for in. A saved write of a wide table takes about 60 for each
/// node it computes to (SW-8550).
const LONGER_PER_NODE: u64 = 100;

/// The normal form of the one scrutinee, which took too long for
/// [`normals`], with steps by the size of the goal and the types: were it in
/// one of them it would be no larger, so a small goal beside a long search
/// allows no more than before. `None` where it isn't computed in those, or
/// with the late search off: a `match` that this refines and that then fails
/// is made again without it ([`crate::unfold_path::late_retried`]).
fn normal_for_longer(
    cx: &Ctx,
    exprs: &[Scrut],
    type_terms: &[Term],
    goal: &Term,
) -> Result<Option<Term>> {
    let [s] = exprs else { return Ok(None) };
    if !crate::unfold_path::late_enabled() {
        return Ok(None);
    }
    let g = cx.g();
    let cap = (type_terms.iter().chain([goal]))
        .map(crate::search::size)
        .max()
        .unwrap_or(0) as u64;
    let mut steps = cap.saturating_mul(LONGER_PER_NODE);
    if steps <= crate::check::READ_STEPS {
        return Ok(None);
    }
    let allowed = steps;
    let read = g.machine.budget.limited(&mut steps, || -> Result<_> {
        let value = cx.eval(&s.term)?;
        Ok(quote_at_most(&g, cx.level(), &value, cap)?)
    });
    as_written::report_late("computed for longer", allowed, steps, exprs);
    match read {
        Ok(read) => Ok(read.flatten()),
        Err(e) if crate::undo::fatal(&e) && !crate::undo::recoverable(cx, &e) => Err(e),
        Err(_) => {
            crate::undo::recovered(cx);
            Ok(None)
        }
    }
}

/// The normal form of the one scrutinee, not found so far, as a goal that is
/// computed already may hold it: computed for longer where it was `cut`
/// ([`normal_for_longer`]), and where it is in the goal only once the fields
/// of records written out are taken in both ([`fields_taken`]), so taken, with
/// `true`. Reading a goal back can
/// leave `{ id = 1, starts, ends }.starts` where the scrutinee, computed on
/// its own, has `starts`: one term by computing, and two to the occurrence
/// test (SW-8789). `None` where there is nothing new to look for, or with the
/// late search off.
fn normal_in_computed(
    cx: &Ctx,
    exprs: &[Scrut],
    normals: &[Option<Term>],
    cut: bool,
    type_terms: &[Term],
    goal: &Term,
) -> Result<Option<(Term, bool)>> {
    if !crate::unfold_path::late_enabled() {
        return Ok(None);
    }
    let normal = match (cut, normals) {
        (true, _) => normal_for_longer(cx, exprs, type_terms, goal)?,
        (false, [Some(normal)]) => Some(normal.clone()),
        (false, _) => None,
    };
    let Some(normal) = normal else {
        return Ok(None);
    };
    // One that mentions nothing (`True`) says nothing of where it came from.
    let about_something = !free_levels(&normal, cx.level()).is_empty();
    if about_something
        && !occurs(&normal, goal)
        && (has_field_to_take(goal) || has_field_to_take(&normal))
    {
        let taken = fields_taken(cx, &normal)?;
        if occurs(&taken, &fields_taken(cx, goal)?) {
            return Ok(Some((taken, true)));
        }
    }
    Ok(cut.then_some((normal, false)))
}

/// The field that `t` takes of a record written out, if it does.
fn field_to_take(t: &Term) -> Option<&Term> {
    let Term::Proj(d, i, record) = t.strip_loc() else {
        return None;
    };
    match record.strip_loc() {
        Term::Ctor(e, 0, fields) if e == d => fields.get(*i).map(|field| &**field),
        _ => None,
    }
}

pub(crate) fn has_field_to_take(t: &Term) -> bool {
    t.subterms().any(|(t, _)| field_to_take(t).is_some())
}

/// `t`, in `cx`'s context, with each field of a record written out replaced
/// by what the record has there.
pub(crate) fn fields_taken(cx: &Ctx, t: &Term) -> Result<Term> {
    let g = cx.g();
    let depth = cx.level();
    let mut t = t.clone();
    // Each turn makes the term smaller. A field taken may be a record that
    // another is taken of, so again until there is none.
    while has_field_to_take(&t) {
        t = lift::replace_with(&g, &t, depth, &|l| Ok(Term::Var(depth - 1 - l)), &|t, _| {
            field_to_take(t).cloned()
        })?;
    }
    Ok(t)
}

/// How [`generalised_bind`] bound the scrutinees.
struct Binding {
    /// The state before binding, for [`with_hidden_equation`]'s retry.
    before_bind: Box<crate::undo::Snapshot>,
    bound: Box<Bound>,
    motive_later: bool,
    /// Whether the generalisation as written was kept.
    as_written: bool,
    /// Whether a hypothesis was refined where its type was read as written.
    refined_as_shown: bool,
}

/// [`generalised_now`]'s binding: the generalisation as written, if it
/// found something that agrees with the usual test and its motive checks
/// now: check 3 of `as_written`, made even for `cases`, whose usual motive
/// is left to the kernel. Otherwise the usual one, exactly as before.
#[inline(never)]
fn generalised_bind(
    cx: &mut Ctx,
    p: &mut Prepared,
    base: usize,
    skip: Option<Skip>,
    span: stitchwort_syntax::Span,
) -> Result<Box<Binding>> {
    let occurrences = p.targets.occurrences();
    let needs_goal = std::cell::Cell::new(false);
    let today = p.targets.today(&occurrences, &needs_goal);
    let before_bind = Box::new(crate::undo::Snapshot::take(cx));
    let snapshot = crate::undo::Snapshot::take(cx);
    let mut kept = None;
    if let Some(w) = &p.written {
        if let Some(bound) = bind_as_written(cx, &p.exprs, &today, w, base, span)? {
            // Found as written, so not "not found".
            p.not_found.retain(|(i, _)| !w.found[*i]);
            kept = Some(bound);
        } else {
            snapshot.restore(cx);
        }
    }
    let as_written = kept.is_some();
    // A hypothesis refined where its type was read as written was refined
    // without the search for copies hidden inside its calls: as when the
    // goal is too large ([`unconfirmed_now`]), the `match` says so.
    let shown = &p.targets.shown;
    let refined_as_shown = match p.written.as_ref().filter(|_| as_written) {
        Some(w) => w.copied.iter().any(|(l, _)| shown[*l]),
        None => p.targets.copied.iter().any(|l| shown[*l]),
    };
    let (bound, motive_later) = match kept {
        Some(bound) => (bound, false),
        None => bind_usual(cx, &mut p.exprs, &today, base, skip, span)?,
    };
    Ok(Box::new(Binding {
        before_bind,
        bound: Box::new(bound),
        motive_later,
        as_written,
        refined_as_shown,
    }))
}

/// [`generalised_now`]'s usual binding of the scrutinees, where the one as
/// written wasn't kept: the binding and whether the motive is checked
/// later. A decision's test generalised with its proofs renames `exprs`.
/// Out of line: its attempts' snapshots take stack only while it runs, not
/// under the arms, which nest (SW-6776).
#[inline(never)]
fn bind_usual(
    cx: &mut Ctx,
    exprs: &mut Vec<Scrut>,
    today: &as_written::Today,
    base: usize,
    skip: Option<Skip>,
    span: stitchwort_syntax::Span,
) -> Result<(Bound, bool)> {
    let usual = |cx: &mut Ctx, exprs: &[Scrut], transport| -> Result<_> {
        let bound = bind_generalised(cx, exprs, today, None, base, transport)?;
        let later = skip.is_none() && check_motive(cx, base, &bound, span)?;
        Ok((bound, later))
    };
    let retry = crate::undo::Snapshot::take(cx);
    let split = crate::undo::Snapshot::take(cx);
    crate::trace::match_pass("first");
    let first = usual(cx, exprs, None);
    // `cases`' motive is otherwise left to the kernel; checked here,
    // so that a split that would need the proofs carried has them.
    let first = match first {
        Ok((bound, _))
            if skip.is_some()
                && !motive_checks_now(cx, base, &bound.extra, &bound.motive, span)? =>
        {
            split.restore(cx);
            let again = crate::undo::Snapshot::take(cx);
            crate::trace::match_pass("cases split, decision's proofs carried");
            let carried = match usual(cx, exprs, Some(Transport::new(cx)?)) {
                Ok(found) => {
                    let checks =
                        motive_checks_now(cx, base, &found.0.extra, &found.0.motive, span)?;
                    match checks {
                        true => return Ok(found),
                        false => true,
                    }
                }
                Err(e) if crate::undo::fatal(&e) => return Err(e),
                Err(_) => false,
            };
            // With the proofs written in the goal taken out, last; else as
            // before, the motive left to the kernel. Not while an unknown is
            // read: the motive may only be waiting for it, and would check
            // as it is once solved.
            again.restore(cx);
            let found = match reads_unknown(today) {
                true => None,
                false => with_proofs_taken(cx, exprs, today, base, span)?,
            };
            // Last, so that nothing another way checks changes: the `if`'s
            // proposition kept, for a branch that uses its proof at a type
            // only computation gives.
            let found = match found {
                Some(found) => Some(found),
                None => with_proposition_kept(cx, exprs, today, base, span)?,
            };
            match found {
                Some(found) => Ok((found, false)),
                None if carried => {
                    crate::trace::match_pass("cases split, decision's proofs carried (again)");
                    usual(cx, exprs, Some(Transport::new(cx)?))
                }
                None => {
                    crate::trace::match_pass("cases split, as first");
                    usual(cx, exprs, None)
                }
            }
        }
        other => other,
    };
    // A decision's test, generalised where the decision is, takes
    // the decision's proofs with it ([`Transport`]). Tried second, so
    // nothing that checks the usual way changes.
    match first {
        Err(e) if e.did_not_apply == Some(DidNotApply::MatchMotive) && skip.is_none() => {
            retry.restore(cx);
            let last = crate::undo::Snapshot::take(cx);
            let named: Vec<Scrut> = (exprs.iter())
                .map(|s| {
                    let mut s = s.clone();
                    s.name.get_or_insert_with(|| ast::Name {
                        text: TESTED.into(),
                        span: s.span,
                    });
                    s
                })
                .collect();
            let calls = crate::undo::Snapshot::take(cx);
            crate::trace::match_pass("scrutinees named, decision's proofs carried");
            let found = match usual(cx, &named, Some(Transport::new(cx)?)) {
                Err(again) if crate::undo::fatal(&again) => return Err(again),
                // Then with `d.sound a` met as a call of the accessor
                // too, as a goal read back folded holds it: third, so
                // that what carried the projections alone is
                // unchanged, which carrying the calls as well can
                // break where their proposition mentions the test.
                Err(_) => {
                    calls.restore(cx);
                    crate::trace::match_pass(
                        "scrutinees named, decision's proofs and calls carried",
                    );
                    usual(cx, &named, Some(Transport::with_calls(cx)?))
                }
                found => found,
            };
            match found {
                Ok(found) => {
                    *exprs = named;
                    Ok(found)
                }
                Err(again) if crate::undo::fatal(&again) => Err(again),
                Err(_) => {
                    last.restore(cx);
                    if let Some(found) = with_proofs_taken(cx, exprs, today, base, span)? {
                        return Ok((found, false));
                    }
                    if laws_first::now(cx)
                        && let Some(found) = with_fields_taken(cx, exprs, today, base, span)?
                    {
                        return Ok((found, false));
                    }
                    if let Some(found) = decided_with_proof(cx, &named, today, base, span)? {
                        laws_first::note(cx, today, base, span)?;
                        *exprs = named;
                        return Ok((found, false));
                    }
                    if let Some(found) = with_fields_taken(cx, exprs, today, base, span)? {
                        return Ok((found, false));
                    }
                    match ill_typed_place(cx, today, base)? {
                        Some(note) => {
                            if crate::trace::match_on() {
                                crate::trace::match_line(&format!("blocked: {note}"));
                            }
                            Err(e.with_note(note))
                        }
                        None => Err(e),
                    }
                }
            }
        }
        other => other,
    }
}

/// [`bind_usual`]'s attempt with an `if`'s proposition kept
/// ([`Transport::keeping_proposition`]), for a branch that uses its proof at
/// a type only computation gives; then with the hypotheses that are proofs
/// kept in the goal as well, for a goal that uses one beside the `if`
/// (`Tool.read owned lent = Some { owned, lent, ok }`, split on the test
/// `ok` is about). The arms have both: the hypothesis refined, and in the
/// goal the one it was. Last both again with the record of a decision that
/// joins others, `if h: isSmall n && isOdd n`, carried whole
/// ([`Transport::carries_joined`]), where the definition fails without
/// ([`crate::further`]). Tried after the others, so nothing another way
/// checks changes. The binding if its motive checks now; `None`, with what
/// it bound undone, otherwise.
#[inline(never)]
fn with_proposition_kept(
    cx: &mut Ctx,
    exprs: &[Scrut],
    today: &as_written::Today,
    base: usize,
    span: stitchwort_syntax::Span,
) -> Result<Option<Bound>> {
    let proofs: Vec<usize> = (today.copied.iter().copied())
        .filter(|&l| cx.mark_of_type(&cx.types[l]).is_proof())
        .collect();
    // As for [`with_proofs_taken`], the motive may only be waiting for an
    // unknown: then only the first way.
    let ways = match (reads_unknown(today), proofs.is_empty()) {
        (true, _) => &[(false, false)][..],
        (false, true) => &[(false, false), (false, true)],
        (false, false) => &[(false, false), (true, false), (false, true), (true, true)],
    };
    for &(with_proofs, carries_joined) in ways {
        let total = crate::known_arms::steps(cx.e);
        if carries_joined && (cx.e.decl.further.allowed_alone(span, total, 0)).is_none() {
            break;
        }
        let before = crate::undo::Snapshot::take(cx);
        crate::trace::match_pass(match (with_proofs, carries_joined) {
            (false, false) => "proposition kept",
            (true, false) => "proposition and proofs in the goal kept",
            (false, true) => "proposition kept, joined decisions carried",
            (true, true) => "proposition and proofs in the goal kept, joined decisions carried",
        });
        let transport = Transport {
            kept_proofs: match with_proofs {
                true => proofs.clone(),
                false => Vec::new(),
            },
            carries_joined,
            ..Transport::keeping_proposition(cx)?
        };
        let start = cx.g().machine.budget.total_work();
        let found = match bind_generalised(cx, exprs, today, None, base, Some(transport)) {
            Ok(found) => {
                motive_checks_now(cx, base, &found.extra, &found.motive, span)?.then_some(found)
            }
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(_) => None,
        };
        if carries_joined {
            let took = cx.g().machine.budget.total_work() - start;
            cx.e.decl.further.tried(span, found.is_some(), took);
        }
        if found.is_some() {
            return Ok(found);
        }
        before.restore(cx);
    }
    Ok(None)
}

/// [`with_proposition_kept`] for a written `match`, which is refused where
/// no other way checks. Only for a proof, and not where the refusal tells
/// the caller something: a goal that holds an unknown may be waited for, and
/// `cases` splits on after its `t` fails.
#[inline(never)]
fn decided_with_proof(
    cx: &mut Ctx,
    exprs: &[Scrut],
    today: &as_written::Today,
    base: usize,
    span: stitchwort_syntax::Span,
) -> Result<Option<Bound>> {
    let goal = cx.eval(today.goal_term)?;
    if reads_unknown(today) || !cx.mark_of_type(&goal).is_proof() {
        return Ok(None);
    }
    let before = crate::undo::Snapshot::take(cx);
    let found = with_proposition_kept(cx, exprs, today, base, span)?;
    if found.is_some() && crate::cases::left_to_last_try(cx) {
        before.restore(cx);
        return Ok(None);
    }
    Ok(found)
}

/// [`with_proofs_taken`], the proofs in the fields of the goal's values taken
/// out too, for a written `match` that no other way checks (SW-8720). Only
/// where [`decided_with_proof`] may be, and for its reasons.
#[inline(never)]
fn with_fields_taken(
    cx: &mut Ctx,
    exprs: &[Scrut],
    today: &as_written::Today,
    base: usize,
    span: stitchwort_syntax::Span,
) -> Result<Option<Bound>> {
    let goal = cx.eval(today.goal_term)?;
    if reads_unknown(today) || !cx.mark_of_type(&goal).is_proof() {
        return Ok(None);
    }
    let before = crate::undo::Snapshot::take(cx);
    let found = taking_proofs(cx, exprs, today, base, span, true)?;
    if found.is_some() && crate::cases::left_to_last_try(cx) {
        before.restore(cx);
        return Ok(None);
    }
    Ok(found)
}

/// Whether the goal or a copied variable's type, as the usual occurrence
/// test read them, holds an unknown.
fn reads_unknown(today: &as_written::Today) -> bool {
    let goal = today.goal_folded.unwrap_or(today.goal_term);
    (today.copied.iter().map(|&l| &today.type_terms[l]))
        .chain([goal])
        .any(|t| t.subterms().any(|(s, _)| matches!(s, Term::Meta(_))))
}

/// [`bind_usual`]'s last attempt, when the motive is ill-formed every
/// other way: with the proofs written in the goal and the copies' types
/// whose places the generalisation changes taken out as variables
/// ([`proofs_to_take`]). Tried last, so that nothing that checks another
/// way changes. The binding if its motive checks now; `None`, with what it
/// bound undone, otherwise.
#[inline(never)]
fn with_proofs_taken(
    cx: &mut Ctx,
    exprs: &[Scrut],
    today: &as_written::Today,
    base: usize,
    span: stitchwort_syntax::Span,
) -> Result<Option<Bound>> {
    taking_proofs(cx, exprs, today, base, span, false)
}

/// [`with_proofs_taken`], or with `fields` the same with the proofs in the
/// fields of the goal's values too ([`proofs_to_take`]).
fn taking_proofs(
    cx: &mut Ctx,
    exprs: &[Scrut],
    today: &as_written::Today,
    base: usize,
    span: stitchwort_syntax::Span,
    fields: bool,
) -> Result<Option<Bound>> {
    // Each `byComputing` known by its term first, as before SW-7011, so
    // that what checked that way keeps its helper; then by its place. Then
    // both again with the decisions' proofs carried as well: a condition that
    // joins `x ∈ [3, …]` with `x = 3` has, about one test, a lemma to take out
    // (`List.memContains`) and a decision's own proofs to carry.
    let mut no_places = false;
    for (carry, by_place) in [(false, false), (false, true), (true, false), (true, true)] {
        if by_place && no_places {
            continue;
        }
        let taken = proofs_to_take(&cx.g(), today, base, by_place, fields)?;
        if taken.is_empty() {
            return Ok(None);
        }
        let before = crate::undo::Snapshot::take(cx);
        crate::trace::match_pass(match (carry, by_place) {
            (false, false) => "proofs taken out, by term",
            (false, true) => "proofs taken out, by place",
            (true, false) => "proofs taken out, by term, decision's proofs carried",
            (true, true) => "proofs taken out, by place, decision's proofs carried",
        });
        let bound = crate::undo::attempt(cx, |cx| {
            let transport = carry.then(|| Transport::new(cx)).transpose()?;
            let bound = bind_generalised_with(cx, exprs, today, None, base, transport, &taken)?;
            let checks = motive_checks_now(cx, base, &bound.extra, &bound.motive, span)?;
            Ok(checks.then_some(bound))
        })?
        .flatten();
        if bound.is_some() {
            return Ok(bound);
        }
        before.restore(cx);
        if !by_place && !taken.iter().any(|p| matches!(p.at.strip_loc(), Term::Refl)) {
            no_places = true;
        }
    }
    Ok(None)
}

/// [`generalised_now`]'s binding as written, `w`, if its motive checks now;
/// `None` (reported as unchecked) otherwise. Any error on this path but
/// running out of resources falls back.
#[inline(never)]
fn bind_as_written(
    cx: &mut Ctx,
    exprs: &[Scrut],
    today: &as_written::Today,
    w: &as_written::Written,
    base: usize,
    span: stitchwort_syntax::Span,
) -> Result<Option<Bound>> {
    crate::trace::match_pass("as written");
    let bound = crate::undo::attempt(cx, |cx| {
        let bound = bind_generalised(cx, exprs, today, Some(w), base, None)?;
        let checks = motive_checks_now(cx, base, &bound.extra, &bound.motive, span)?;
        Ok(checks.then_some(bound))
    })?
    .flatten();
    match &bound {
        Some(_) => {
            as_written::report(w.outcome, span);
            w.count_kept(cx);
        }
        None => as_written::report(as_written::Outcome::Unchecked, span),
    }
    Ok(bound)
}

/// Where `W-MATCH-UNCONFIRMED` points: the (first) scrutinee.
fn exprs_span(exprs: &[Scrut], span: stitchwort_syntax::Span) -> stitchwort_syntax::Span {
    exprs.first().map_or(span, |s| s.span)
}

/// Adds `W-MATCH-UNCONFIRMED` for the `match` whose scrutinee is at `at`,
/// once however often the `match` is elaborated.
fn warn_unconfirmed(cx: &mut Ctx, at: stitchwort_syntax::Span) {
    warn_once(cx, at, as_written::unconfirmed_warning(at));
}

/// Adds `warning`, about the `match` whose scrutinee is at `at`, unless one
/// of its code is noted there.
fn warn_once(cx: &mut Ctx, at: stitchwort_syntax::Span, warning: Diagnostic) {
    let mut warnings = cx.e.attempt.lambda_warnings.borrow_mut();
    let first = Some(at);
    if !(warnings.iter())
        .any(|w| w.code == warning.code && w.labels.first().map(|l| l.span) == first)
    {
        warnings.push(warning);
    }
}

/// match-refinement.md R2 (S1): checks the arms of a `match` generalised
/// with `exprs` (`arms`, given the binding already made, or `None` to bind
/// again). If they fail, and an arm met a comparison in which an unnamed
/// scrutinee's equation would have carried a proof across
/// ([`Ctx::note_equation_wanted`]), the binding is undone (`before`) and the
/// arms are checked again with that scrutinee named [`TESTED`], so that the
/// comparisons that carry proofs along a named `match`'s equation
/// ([`Ctx::along_match_equation`], [`Ctx::refined_again`]) have one. If that
/// fails too, the first way is checked again, so that its error and
/// everything it noted are what is reported. How that went is remembered
/// for the declaration ([`WantedEquation`]): a `match` checked again in a
/// context where it checked with the equation goes straight to that, and
/// one whose retry failed is retried only once every enclosing equation
/// that failure wanted is in scope. A `match` that checks the
/// first time is unchanged, and so is its helper, unless an `[auto]`
/// argument made in an arm wants the equation (effectful-let-facts.md
/// (c3)): such a proof is looked for only once the declaration is
/// elaborated, after the arms are left, so instead of an error the sign is
/// one whose goal mentions an unnamed scrutinee and that can't be proved
/// now ([`auto_wants_equation`]). The arms are then checked again with
/// every scrutinee named, and that is kept only if no such argument made
/// in them, about any of the `match`'s scrutinees, named ones included, is
/// still unproved: conservative, since one that an enclosing `match`'s
/// equation would prove counts against it. Otherwise the arms are checked
/// the first way again, so that the error at the end of the declaration is
/// today's. Which way won is remembered for the declaration, against the
/// same goal and hypotheses ([`AutoEquation`]), so a `match` checked again
/// (inside an enclosing one's retry) goes straight to it, unless the
/// equation wasn't kept and every enclosing one then missing is now in
/// scope: a chain of them costs a check per level, not two or three to the
/// power of its depth.
#[inline(never)]
fn with_hidden_equation(
    cx: &mut Ctx,
    exprs: &[Scrut],
    (base, normals, span, goal): (usize, &[Option<Term>], stitchwort_syntax::Span, &Term),
    before: Box<crate::undo::Snapshot>,
    not_found: Vec<(usize, Diagnostic)>,
    arms: impl CheckArms,
    bound: (Box<Bound>, bool),
) -> Result<Term> {
    let tried = hidden_try(cx, exprs, (base, span, goal), before, not_found);
    if tried.named_at_once {
        return with_named(cx, exprs, tried, &arms);
    }
    let first = arms(cx, exprs, Some(bound), tried.not_found.clone());
    after_first(cx, exprs, (base, normals, goal), tried, &arms, first)
}

/// Checks a `match`'s arms with its scrutinees as given, bound already or to
/// be bound again, for [`with_hidden_equation`].
trait CheckArms:
    Fn(&mut Ctx, &[Scrut], Option<(Box<Bound>, bool)>, Vec<(usize, Diagnostic)>) -> Result<Term>
{
}

impl<F> CheckArms for F where
    F: Fn(&mut Ctx, &[Scrut], Option<(Box<Bound>, bool)>, Vec<(usize, Diagnostic)>) -> Result<Term>
{
}

/// What [`with_hidden_equation`] keeps across its first check of the arms:
/// boxed, and made and read out of line, since nested `match`es stand on its
/// frame (SW-9226).
struct HiddenTry {
    before: Box<crate::undo::Snapshot>,
    not_found: Vec<(usize, Diagnostic)>,
    /// The scrutinees without a name.
    unnamed: Vec<stitchwort_syntax::Span>,
    /// The equations in scope.
    scope: Vec<stitchwort_syntax::Span>,
    /// The enclosing scrutinees with no equation in scope, whose equations
    /// an `[auto]` argument made in the arms may want besides this one's.
    missing: Vec<stitchwort_syntax::Span>,
    memo_key: Option<(stitchwort_syntax::Span, stitchwort_syntax::Span)>,
    /// What [`wanted_context`] read, where it was read already.
    context: Option<Option<WantedContext>>,
    here: Option<crate::undo::Snapshot>,
    learnt: WantedEquation,
    remembered: Option<AutoEquation>,
    /// Whether the arms are known to need the equation.
    named_at_once: bool,
    obligations_before: HashSet<usize>,
}

/// The scrutinees among `unnamed` whose equations the arms wanted, taken off
/// the declaration's list.
fn take_wanted(cx: &Ctx, unnamed: &[stitchwort_syntax::Span]) -> Vec<stitchwort_syntax::Span> {
    let mut wanted = cx.e.decl.equation_wanted.borrow_mut();
    let ours = (wanted.iter().copied())
        .filter(|w| unnamed.contains(w))
        .collect();
    wanted.retain(|w| !unnamed.contains(w));
    ours
}

/// [`with_hidden_equation`] where the arms are known to need the equation.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn with_named(
    cx: &mut Ctx,
    exprs: &[Scrut],
    tried: Box<HiddenTry>,
    arms: &impl CheckArms,
) -> Result<Term> {
    let HiddenTry {
        before,
        not_found,
        unnamed,
        ..
    } = *tried;
    before.restore(cx);
    let term = arms(cx, &named_scrutinees(exprs), None, not_found);
    take_wanted(cx, &unnamed);
    term
}

/// [`with_hidden_equation`] before its first check of the arms: what is
/// remembered of this `match`.
#[inline(never)]
fn hidden_try(
    cx: &mut Ctx,
    exprs: &[Scrut],
    (base, span, goal): (usize, stitchwort_syntax::Span, &Term),
    before: Box<crate::undo::Snapshot>,
    not_found: Vec<(usize, Diagnostic)>,
) -> Box<HiddenTry> {
    let unnamed: Vec<stitchwort_syntax::Span> = (exprs.iter())
        .filter(|s| s.name.is_none())
        .map(|s| s.span)
        .collect();
    let key = unnamed.first().copied();
    let scope = equations_in_scope(cx);
    let missing: Vec<stitchwort_syntax::Span> = (cx.scrutinees.iter())
        .chain(&cx.unread_scrutinees)
        .filter(|s| s.4.is_none())
        .map(|s| s.2)
        .collect();
    // What this `match` learnt checked before against the same goal and
    // hypotheses: a `cases` checks its body again at each split, and other
    // retries check a `match` again against other goals, where it may go
    // another way. The context is read only for a `match` that learnt
    // something, or is about to, and always as it is here, before the
    // arms run: what they solve would make the key one no later look-up
    // finds. Where it is first wanted after the arms, the state here is put
    // back for the read (`here`).
    let memo_key = key.map(|k| (span, k));
    let mut context: Option<Option<WantedContext>> = None;
    let seen = memo_key.is_some_and(|k| {
        cx.e.decl.wanted_equation.borrow().contains_key(&k)
            || cx.e.decl.auto_equation.borrow().contains_key(&k)
    });
    if seen {
        context = Some(wanted_context(cx, base, goal));
    }
    let here = (memo_key.is_some() && !seen).then(|| crate::undo::Snapshot::take(cx));
    let learnt_hit = match (&memo_key, &context) {
        (Some(k), Some(Some(c))) => (cx.e.decl.wanted_equation.borrow().get(k))
            .and_then(|all| all.iter().find(|(at, _)| at == c).map(|(_, l)| l.clone())),
        _ => None,
    };
    // An unreadable context is never in the memo: it is stored under no
    // key, and a look-up with none misses.
    let remembered = match (&memo_key, &context) {
        (Some(k), Some(Some(c))) => (cx.e.decl.auto_equation.borrow().get(k))
            .and_then(|all| all.iter().find(|(at, _)| at == c).map(|(_, l)| l.clone())),
        _ => None,
    };
    if crate::trace::match_on() && memo_key.is_some() {
        trace_memo_lookup(&context, learnt_hit.as_ref(), remembered.as_ref());
    }
    let learnt = learnt_hit.unwrap_or_default();
    let named_at_once =
        matches!(remembered, Some(AutoEquation::Kept)) || learnt.named.contains(&scope);
    Box::new(HiddenTry {
        before,
        not_found,
        unnamed,
        scope,
        missing,
        memo_key,
        context,
        here,
        learnt,
        remembered,
        named_at_once,
        obligations_before: obligation_metas(cx),
    })
}

/// [`with_hidden_equation`] once the arms were checked without the equation,
/// giving `first`: that, or the other ways of checking them.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn after_first(
    cx: &mut Ctx,
    exprs: &[Scrut],
    (base, normals, goal): (usize, &[Option<Term>], &Term),
    tried: Box<HiddenTry>,
    arms: &impl CheckArms,
    first: Result<Term>,
) -> Result<Term> {
    let HiddenTry {
        before,
        not_found,
        unnamed,
        scope,
        missing,
        memo_key,
        context,
        here,
        learnt,
        remembered,
        named_at_once: _,
        obligations_before,
    } = *tried;
    let wanted = take_wanted(cx, &unnamed);
    let retry_auto = match &remembered {
        None => true,
        Some(AutoEquation::Failed(wants)) => {
            !wants.is_empty() && wants.iter().all(|w| scope.contains(w))
        }
        Some(AutoEquation::Kept) => false,
    };
    let auto_wanted = match (&first, memo_key) {
        (Ok(_), Some(_)) if retry_auto => {
            let at = (base, normals, &obligations_before);
            auto_wants_equation(cx, exprs, &unnamed, at, false)?.is_some()
        }
        _ => false,
    };
    if auto_wanted {
        // Read as the arms found it, as the look-up above reads it.
        let context = match (context, here) {
            (Some(context), _) => context,
            (None, Some(here)) => {
                here.restore(cx);
                wanted_context(cx, base, goal)
            }
            (None, None) => None,
        };
        before.restore(cx);
        let named = named_scrutinees(exprs);
        let spans: Vec<stitchwort_syntax::Span> = exprs.iter().map(|s| s.span).collect();
        let retry = crate::undo::Snapshot::take(cx);
        let kept = match arms(cx, &named, None, not_found.clone()) {
            Ok(term) => {
                let at = (base, normals, &obligations_before);
                match auto_wants_equation(cx, &named, &spans, at, true)? {
                    None => Some(term),
                    Some(_) => None,
                }
            }
            Err(again) if crate::undo::fatal(&again) => return Err(again),
            Err(_) => None,
        };
        let way = match kept {
            Some(_) => AutoEquation::Kept,
            None => AutoEquation::Failed(missing.clone()),
        };
        if let (Some(k), Some(context)) = (memo_key, context) {
            let mut memo = cx.e.decl.auto_equation.borrow_mut();
            let all = memo.entry(k).or_default();
            match all.iter_mut().find(|(seen, _)| *seen == context) {
                Some((_, old)) => *old = way,
                None => all.push((context, way)),
            }
        }
        if let Some(term) = kept {
            return Ok(term);
        }
        retry.restore(cx);
        let term = arms(cx, exprs, None, not_found);
        take_wanted(cx, &unnamed);
        return term;
    }
    match first {
        Err(e) if !wanted.is_empty() && !crate::undo::fatal(&e) => {
            // The retry failed before, wanting no enclosing equation, or one
            // still missing from scope: it would fail again, and `e` is the
            // first way's error again.
            if let Some((elsewhere, wants)) = &learnt.failed
                && (wants.is_empty() || !wants.iter().all(|w| scope.contains(w)))
            {
                // As the scrutinees were named before they were bound.
                let names = &cx.names[..base.min(cx.names.len())];
                let note = elsewhere
                    .then(|| equation_wanted_note(cx, names, exprs, &wanted))
                    .flatten();
                return Err(with_wanted_note(note, e));
            }
            let context = match (context, here) {
                (Some(context), _) => context,
                (None, Some(here)) => {
                    here.restore(cx);
                    wanted_context(cx, base, goal)
                }
                (None, None) => None,
            };
            before.restore(cx);
            let named = named_scrutinees(exprs);
            let retry = crate::undo::Snapshot::take(cx);
            // The enclosing scrutinees whose equations the retry wants are
            // noted afresh, then added to those noted before.
            let noted = std::mem::take(&mut *cx.e.decl.equation_wanted.borrow_mut());
            let outcome = arms(cx, &named, None, not_found.clone());
            let wants = {
                let mut list = cx.e.decl.equation_wanted.borrow_mut();
                let wants = std::mem::replace(&mut *list, noted);
                for w in &wants {
                    if !list.contains(w) {
                        list.push(*w);
                    }
                }
                wants
            };
            // Nothing is learnt where the context couldn't be read.
            let learn = |cx: &Ctx, learnt: WantedEquation| {
                let (Some(k), Some(at)) = (memo_key, &context) else {
                    return;
                };
                let mut memo = cx.e.decl.wanted_equation.borrow_mut();
                let all = memo.entry(k).or_default();
                match all.iter_mut().find(|(seen, _)| seen == at) {
                    Some((_, old)) => *old = learnt,
                    None => all.push((at.clone(), learnt)),
                }
            };
            let again = match outcome {
                Ok(term) => {
                    let mut learnt = learnt;
                    learnt.named.push(scope);
                    learn(cx, learnt);
                    return Ok(term);
                }
                Err(again) if crate::undo::fatal(&again) => return Err(again),
                Err(again) => again,
            };
            retry.restore(cx);
            // Named, the equation took the first error away and the arms
            // failed elsewhere: worth saying, since naming it by hand would
            // do the same. The same error again means the equation didn't
            // help (SW-1538), and a motive that fails with it named would
            // fail named by hand too.
            let elsewhere = again.did_not_apply != Some(DidNotApply::MatchMotive)
                && (again.code != e.code || primary_span(&again) != primary_span(&e));
            learn(
                cx,
                WantedEquation {
                    failed: Some((elsewhere, wants)),
                    ..learnt
                },
            );
            let note = elsewhere
                .then(|| equation_wanted_note(cx, &cx.names, exprs, &wanted))
                .flatten();
            let last = arms(cx, exprs, None, not_found);
            take_wanted(cx, &unnamed);
            last.map_err(|e| with_wanted_note(note, e))
        }
        other => other,
    }
}

/// `e`, from a `match`'s arms checked the first way after the retry with
/// its equations failed, with `note` ([`equation_wanted_note`]), unless `e`
/// already says to name them (SW-1538's notes).
fn with_wanted_note(note: Option<String>, e: Diagnostic) -> Diagnostic {
    let says_so = |e: &Diagnostic| e.notes.iter().any(|n| n.contains("`match h: … with`"));
    match note {
        Some(note) if !crate::undo::fatal(&e) && !says_so(&e) => e.with_note(note),
        _ => e,
    }
}

/// [`crate::state::Decl::wanted_equation`]: by a `match`'s span and its
/// first unnamed scrutinee's, for each context ([`wanted_context`]) it met.
pub(crate) type WantedMemo = stitchwort_core::collections::HashMap<
    (stitchwort_syntax::Span, stitchwort_syntax::Span),
    Vec<(WantedContext, WantedEquation)>,
>;

/// [`crate::state::Decl::auto_equation`]: by a `match`'s span and its first
/// unnamed scrutinee's, for each context ([`wanted_context`], `None` where
/// it couldn't be read) it met.
pub(crate) type AutoMemo = stitchwort_core::collections::HashMap<
    (stitchwort_syntax::Span, stitchwort_syntax::Span),
    Vec<(WantedContext, AutoEquation)>,
>;

/// `STITCHWORT_TRACE_MATCH`: the key and the outcome of [`with_hidden_equation`]'s
/// two memo look-ups (`context` is `None` where the memos weren't asked).
fn trace_memo_lookup(
    context: &Option<Option<WantedContext>>,
    wanted: Option<&WantedEquation>,
    auto: Option<&AutoEquation>,
) {
    let key = match context {
        None => {
            crate::trace::match_line("memo: not looked up (this `match` is new here)");
            return;
        }
        Some(None) => {
            crate::trace::match_line("memo: context unreadable, never stored or looked up: miss");
            return;
        }
        Some(Some(c)) => c.written.replace('\n', "; "),
    };
    let wanted = match wanted {
        None => "miss".to_string(),
        Some(w) => format!(
            "hit (named in {} contexts, {})",
            w.named.len(),
            match &w.failed {
                None => "no failed retry".to_string(),
                Some((elsewhere, wants)) => format!(
                    "retry failed, elsewhere={elsewhere}, wants {} equations",
                    wants.len()
                ),
            }
        ),
    };
    let auto = match auto {
        None => "miss".to_string(),
        Some(AutoEquation::Kept) => "hit (kept)".to_string(),
        Some(AutoEquation::Failed(w)) => format!("hit (failed, wants {} equations)", w.len()),
    };
    crate::trace::match_line(&format!("memo key: {key}"));
    crate::trace::match_line(&format!("  WantedMemo: {wanted}"));
    crate::trace::match_line(&format!("  AutoMemo: {auto}"));
}

/// How checking a `match`'s arms with its equation bound went, for an
/// `[auto]` argument made in them that wanted it ([`with_hidden_equation`]).
#[derive(Clone)]
pub(crate) enum AutoEquation {
    /// Kept: checked again in that context, the arms go straight to it,
    /// whichever enclosing equations are in scope (one more doesn't take a
    /// proof away).
    Kept,
    /// Not kept, while the enclosing unnamed scrutinees listed had no
    /// equation in scope: tried again only in a context that has all of
    /// them (and so not at all if there were none), as
    /// [`WantedEquation::failed`]. An argument that wants an enclosing
    /// `match`'s equation as well as this one's is proved once the
    /// enclosing one is checked with its own.
    Failed(Vec<stitchwort_syntax::Span>),
}

/// What [`with_hidden_equation`] learnt, in a declaration, about a `match`
/// whose arms failed wanting its equation, and were checked again with it.
/// The contexts below are the spans of the enclosing scrutinees with an
/// equation in scope ([`equations_in_scope`]): what an enclosing `match`'s
/// retry changes.
#[derive(Clone, Default)]
pub(crate) struct WantedEquation {
    /// The contexts in which the arms checked with the equation: checked
    /// in one again, they go straight to that.
    named: Vec<Vec<stitchwort_syntax::Span>>,
    /// If the last retry failed: whether it failed elsewhere (for the
    /// note), and the enclosing unnamed scrutinees whose equations it
    /// wanted. It is made again only in a context that has all of those
    /// (and so not at all if there were none): only an equation the
    /// failure wanted is taken to change its outcome. That keeps a chain of
    /// `match`es whose innermost arm wants every equation to a number of
    /// checks quadratic in its depth, where retrying in each new context
    /// would be exponential.
    failed: Option<(bool, Vec<stitchwort_syntax::Span>)>,
}

/// The spans of the enclosing scrutinees whose equations are in scope, a
/// named `match`'s or one checked again with its equation.
fn equations_in_scope(cx: &Ctx) -> Vec<stitchwort_syntax::Span> {
    (cx.scrutinees.iter())
        .chain(&cx.unread_scrutinees)
        .filter(|s| s.4.is_some())
        .map(|s| s.2)
        .collect()
}

/// The goal and the hypotheses a `match` is checked against, as
/// [`wanted_context`] reads them: the memos' key within a `match`.
///
/// Two contexts are the same only if they are written alike and their
/// terms are alike ([`stitchwort_core::value::same_term`]): the text alone
/// leaves out hidden arguments and which of two like-named types or
/// variables is meant, so contexts differing only there shared an entry,
/// and one's answer could reject the other (SW-6991). The text stays in
/// the key for the names a term leaves out (the hypotheses', and binders'
/// that a later `intro` may take), so the key is never coarser than the
/// text alone was.
#[derive(Clone)]
pub(crate) struct WantedContext {
    written: String,
    /// The goal, then each hypothesis's type, with the enclosing hidden
    /// equations that they don't mention taken out of their contexts.
    terms: Vec<Term>,
}

impl WantedContext {
    /// Whether a term in it mentions a definition numbered `defs` or up.
    pub(crate) fn mentions_from(&self, defs: usize) -> bool {
        (self.terms.iter()).any(|t| crate::lift::defs(t).any(|id| id.0 >= defs))
    }
}

impl PartialEq for WantedContext {
    fn eq(&self, other: &Self) -> bool {
        self.written == other.written
            && self.terms.len() == other.terms.len()
            && (self.terms.iter().zip(&other.terms))
                .all(|(a, b)| stitchwort_core::value::same_term(a, b))
    }
}

/// The goal and the hypotheses a `match` is checked against (`goal`, read
/// back at level `base`, where its scrutinees are bound), written out by
/// name and kept as terms ([`WantedContext`]):
/// [`crate::state::Decl::wanted_equation`]'s key within a `match`.
/// An enclosing `match`'s hidden equation is left out, since
/// [`equations_in_scope`] tells those contexts apart: it isn't written,
/// and it is dropped from each term's context unless the term mentions it,
/// so the rest doesn't move with it. `None` if a type can't be read
/// within [`crate::check::READ_STEPS`], or the read fails: then nothing is
/// learnt or looked up.
///
/// Each hypothesis's type is read back in the whole context, not at its
/// own level: a split substitutes a later variable's value into earlier
/// types (as [`crate::arm_display`] does), so a type may mention variables
/// bound after it.
fn wanted_context(cx: &Ctx, base: usize, goal: &Term) -> Option<WantedContext> {
    let g = cx.g();
    let names = &cx.names[..base.min(cx.names.len())];
    let level = cx.level();
    let tested: Vec<usize> = (cx.names.iter().enumerate())
        .filter(|(_, n)| &***n == TESTED)
        .map(|(l, _)| l)
        .collect();
    // `term`, in a context of `size`, without the hidden equations it
    // doesn't mention: outermost first, each removal leaving the variables
    // bound after it where they were.
    let without_tested = |term: Term, size: usize| -> stitchwort_core::budget::Result<Term> {
        let mut term = term;
        for &l in tested.iter().filter(|&&l| l < size) {
            if let Some(dropped) = term.drop_vars(&g, size - 1 - l, 1)? {
                term = dropped;
            }
        }
        Ok(term)
    };
    let mut written = pretty::term(&g, names, goal);
    let mut terms = Vec::with_capacity(names.len() + 1);
    match without_tested(goal.clone(), names.len()) {
        Ok(goal) => terms.push(goal),
        Err(_) => {
            crate::undo::recovered(cx);
            return None;
        }
    }
    for (name, ty) in names.iter().zip(cx.types.iter()) {
        if &**name == TESTED {
            continue;
        }
        let read =
            crate::check::within_read_steps(&g, || crate::check::quote_folded(&g, level, ty));
        let ty = match read {
            Ok(read) => read?,
            Err(_) => {
                crate::undo::recovered(cx);
                return None;
            }
        };
        written.push_str(&format!("\n{name}: {}", pretty::term(&g, &cx.names, &ty)));
        match without_tested(ty, level) {
            Ok(ty) => terms.push(ty),
            Err(_) => {
                crate::undo::recovered(cx);
                return None;
            }
        }
    }
    Some(WantedContext { written, terms })
}

/// `exprs`, each unnamed one named [`TESTED`] for [`with_hidden_equation`]'s
/// retry ([`Scrut::hidden_equation`]).
fn named_scrutinees(exprs: &[Scrut]) -> Vec<Scrut> {
    (exprs.iter())
        .map(|s| {
            let mut s = s.clone();
            if s.name.is_none() {
                s.name = Some(ast::Name {
                    text: TESTED.into(),
                    span: s.span,
                });
                s.hidden_equation = true;
            }
            s
        })
        .collect()
}

/// The metavariables of the `[auto]` obligations outstanding.
fn obligation_metas(cx: &Ctx) -> HashSet<usize> {
    (cx.e.attempt.obligations.borrow().iter())
        .filter_map(|ob| match ob.meta.spine().0 {
            Term::Meta(m) => Some(*m),
            _ => None,
        })
        .collect()
}

/// For [`with_hidden_equation`]: the span of an `[auto]` call made since
/// `before` (the obligations outstanding then) mentions one of the
/// scrutinees of `exprs` at `spans` (a `match`'s, bound at level `base`,
/// `normals` as its occurrence test computed them) and can't be proved now,
/// if there is one.
/// Only an obligation still unsolved, not an interface's instance, and with
/// its goal and the types of its context settled
/// ([`crate::Elaborator::settle`]), is judged:
/// one whose proof may yet change by the end of the declaration is left to
/// it, as today. The goal is searched as written first, and computed only
/// within [`crate::check::READ_STEPS`] and only for a scrutinee whose normal
/// form the `match` has. The proofs are all undone at the end, so nothing here
/// shows in the terms, and an error here only means the test didn't fire.
///
/// With `named` (the arms were checked with every scrutinee named), a call
/// that still can't be proved is recorded in
/// [`crate::state::Decl::auto_equation_failed`] with the error the proof
/// ended in, which [`crate::auto::prove`] may report in place of the first
/// way's.
fn auto_wants_equation(
    cx: &mut Ctx,
    exprs: &[Scrut],
    spans: &[stitchwort_syntax::Span],
    (base, normals, before): (usize, &[Option<Term>], &HashSet<usize>),
    named: bool,
) -> Result<Option<stitchwort_syntax::Span>> {
    let made: Vec<crate::auto::Obligation> = (cx.e.attempt.obligations.borrow().iter())
        .filter(|ob| matches!(ob.meta.spine().0, Term::Meta(m) if !before.contains(m)))
        .cloned()
        .collect();
    let before = crate::undo::Snapshot::take(cx);
    let found = made_wants_equation(cx, exprs, spans, (base, normals), named, made);
    if !matches!(&found, Err(e) if crate::undo::fatal(e)) {
        before.restore(cx);
    }
    found
}

/// [`auto_wants_equation`] of the obligations `made`, in order, keeping each
/// proof found: the next may be about a term that holds it. Data found isn't
/// kept: a later line may fix another value.
fn made_wants_equation(
    cx: &mut Ctx,
    exprs: &[Scrut],
    spans: &[stitchwort_syntax::Span],
    (base, normals): (usize, &[Option<Term>]),
    named: bool,
    made: Vec<crate::auto::Obligation>,
) -> Result<Option<stitchwort_syntax::Span>> {
    let Some(made) = or_skip(cx, cx.e.judgeable(made, false))? else {
        return Ok(None);
    };
    let mut tried = HashSet::default();
    for ob in made {
        let level = ob.env.len();
        let call_span = ob.span;
        let instance = crate::interfaces::interface_goal(cx.e, &ob.goal);
        if level < base || !matches!(or_skip(cx, instance)?, Some(None)) {
            continue;
        }
        let mut ocx = ob.context(cx.e);
        let g = ocx.g();
        let open = (|| -> Result<bool> {
            let placeholder = stitchwort_core::value::force(&g, ocx.eval(&ob.meta)?)?;
            Ok(!matches!(placeholder, Value::Neutral(Head::Meta(_), _))
                || !cx.e.settle(&ocx, [&ob.goal], &mut tried)?)
        })();
        if or_skip(&ocx, open)? != Some(false) {
            continue;
        }
        let written = |v: &Value| -> Result<Option<Term>> {
            Ok(crate::check::within_read_steps(&g, || {
                crate::check::quote_folded(&g, level, v)
            })?)
        };
        let Some(Some(goal_written)) = or_skip(&ocx, written(&ob.goal))? else {
            continue;
        };
        let mut goal_unfolded: Option<Option<Term>> = None;
        let mut mentioned = false;
        for (s, normal) in exprs.iter().zip(normals) {
            if !spans.contains(&s.span) {
                continue;
            }
            let needle = (|| written(&ocx.eval(&s.term.shift(&g, level - base, 0)?)?))();
            if or_skip(&ocx, needle)?
                .flatten()
                .is_some_and(|n| occurs(&n, &goal_written))
            {
                mentioned = true;
                break;
            }
            let Some(normal) = normal else {
                continue;
            };
            let goal = goal_unfolded.get_or_insert_with(|| {
                let read = (|| -> Result<Option<Term>> {
                    Ok(crate::check::within_read_steps(&g, || {
                        quote_unfolded(&g, level, &ob.goal)
                    })?)
                })();
                or_skip(&ocx, read).ok().flatten().flatten()
            });
            if let (Some(goal), Ok(normal)) = (goal, normal.shift(&g, level - base, 0))
                && occurs(&normal, goal)
            {
                mentioned = true;
                break;
            }
        }
        // About something else, it may need the equation all the same: asked
        // only in the second check, and only where it can't be proved without.
        if !mentioned && (named || cx.e.decl.further.check() != crate::further::Check::Second) {
            continue;
        }
        let settled = cx.e.settle(&ocx, ocx.types.iter(), &mut tried);
        if or_skip(&ocx, settled)? != Some(true) {
            continue;
        }
        if !mentioned {
            let kept = ob.is_proof(&ocx);
            let failed = match ob.prove_in(&mut ocx, kept) {
                Err(e) if crate::undo::fatal(&e) => return Err(e),
                Ok(None) => false,
                Ok(Some(_)) | Err(_) => {
                    crate::undo::recovered(&ocx);
                    true
                }
            };
            if failed && kept && ob.wants_equation_of(&mut ocx, spans)? {
                return Ok(Some(call_span));
            }
            continue;
        }
        // Marked first, so that an error the proof ends in doesn't suggest
        // naming the `match`.
        if named {
            (cx.e.decl.auto_equation_failed.borrow_mut()).insert(call_span, None);
        }
        let kept = ob.is_proof(&ocx);
        match ob.prove_in(&mut ocx, kept) {
            Ok(None) => {
                if named {
                    cx.e.decl
                        .auto_equation_failed
                        .borrow_mut()
                        .remove(&call_span);
                }
            }
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Ok(Some(e)) | Err(e) => {
                crate::undo::recovered(&ocx);
                if named {
                    (cx.e.decl.auto_equation_failed.borrow_mut()).insert(call_span, Some(e));
                }
                return Ok(Some(call_span));
            }
        }
    }
    Ok(None)
}

/// `Some` of what `result` holds, or `None` for an error that only means
/// [`auto_wants_equation`]'s test can't tell, after which the budget is
/// usable again ([`crate::undo::recovered`]). A fatal error is passed on.
fn or_skip<T>(cx: &Ctx, result: Result<T>) -> Result<Option<T>> {
    match result {
        Ok(v) => Ok(Some(v)),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => {
            crate::undo::recovered(cx);
            Ok(None)
        }
    }
}

fn primary_span(d: &Diagnostic) -> Option<stitchwort_syntax::Span> {
    d.labels.first().map(|l| l.span)
}

/// The note for a `match` whose arms failed without the equations of its
/// unnamed scrutinees at `wanted`, and failed elsewhere with them
/// ([`with_hidden_equation`]): naming them keeps what they fixed, written
/// with `names`, the `match`'s context's. `None` where errors are only
/// tested.
fn equation_wanted_note(
    cx: &Ctx,
    names: &[Name],
    exprs: &[Scrut],
    wanted: &[stitchwort_syntax::Span],
) -> Option<String> {
    if cx.e.only_tested() {
        return None;
    }
    let g = cx.g();
    let equations: Vec<String> = (exprs.iter())
        .filter(|s| wanted.contains(&s.span))
        .map(|s| format!("`{} = …`", pretty::term(&g, names, &s.term)))
        .collect();
    let (which, it, these) = match equations.len() {
        0 => return None,
        1 => ("equation", "it", equations[0].clone()),
        _ => ("equations", "them", equations.join(", ")),
    };
    Some(format!(
        "an arm needed this `match`'s {which} ({these}): checked again with {it}, the arms \
         fail elsewhere instead. Name {it}, `match h: … with`, so that the arms have {it}"
    ))
}

/// The generalisation as written, for when the goal or a variable's type is
/// too large to read back unfolded (`cause`), so that the usual occurrence
/// test can't run and the `match` would fail with `E-RESOURCE`: the
/// scrutinees found as written are abstracted without the checks against
/// the usual test (`as_written`, stage 4 of goal-as-written.md, D2479), and
/// `W-MATCH-UNCONFIRMED` says so. If nothing is found as written, a written
/// `match` leaves its arms the goal as it is, and the same warning says so
/// unless there is nothing to find; for a split `cases` makes, or if the
/// motive doesn't check, `cause` is the error.
///
/// That is sound because nothing rests on those checks: the motive is
/// type-checked now and the helper's type and its uses by the kernel. What
/// can differ from what the usual test would have done, could it run, is
/// only which hypotheses are refined: a copy of the scrutinee hidden inside
/// a call stays unrefined, so an arm that needed it fails with its own
/// error. Nothing false can be accepted.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn unconfirmed_now(
    cx: &mut Ctx,
    columns: Vec<Column>,
    mut exprs: Vec<Scrut>,
    alts: &[Alt],
    absurd: &[Vec<Pattern>],
    span: stitchwort_syntax::Span,
    kind: MatchKind,
    goal: &Value,
    base: usize,
    skip: Option<Skip>,
    cause: Diagnostic,
    // Whether to say so (`W-MATCH-UNCONFIRMED`); both callers pass true.
    warn: bool,
) -> Result<Term> {
    // What `cause` noted as too large, and the definition it was unfolding,
    // for its report if it is returned: reading back on this path can note
    // others.
    let noted = cx.g().machine.budget.take_too_large();
    let ran_out_in = cx.g().machine.budget.take_ran_out_in();
    let argument_note = (crate::undo::fatal(&cause))
        .then(|| number_argument_note(cx, &exprs))
        .flatten();
    let fail = |cx: &Ctx, cause: Diagnostic| {
        cx.g().machine.budget.set_too_large(noted);
        cx.g().machine.budget.set_ran_out_in(ran_out_in);
        let note = argument_note;
        Err(match note {
            Some(note) => cause.with_note(note),
            None => cause,
        })
    };
    let Some(written) = as_written::unconfirmed(cx, &exprs, goal, base, skip, span)? else {
        return fail(cx, cause);
    };
    // Where the motive so made is ill-formed, the usual ways of binding.
    let bound = match bind_unconfirmed(cx, &exprs, &written, base, span)? {
        None if skip.is_none() => unconfirmed_usual(cx, &mut exprs, &written, base, span)?,
        bound => bound,
    };
    let Some(bound) = bound else {
        as_written::report(as_written::Outcome::Unchecked, span);
        // Without the late search another way of reading may find one that binds.
        if written.late {
            crate::unfold_path::count_late(1);
        }
        return fail(cx, cause);
    };
    crate::undo::recovered(cx);
    as_written::report(written.outcome, span);
    if written.late {
        crate::unfold_path::note_late(cx);
    }
    if warn {
        let at = exprs_span(&exprs, span);
        match written.outcome {
            as_written::Outcome::Complete | as_written::Outcome::Absent => {}
            as_written::Outcome::Unfound => {
                warn_once(cx, at, as_written::unfound_warning(at));
            }
            _ => warn_unconfirmed(cx, at),
        }
    }
    let normals = vec![None; exprs.len()];
    in_arms(
        cx,
        &columns,
        &exprs,
        alts,
        absurd,
        span,
        kind,
        base,
        bound,
        false,
        &normals,
        Vec::new(),
        true,
    )
}

/// [`unconfirmed_now`]'s binding where the motive made from `written` is
/// ill-formed: the usual ways of binding ([`bind_usual`]), with the goal and
/// the copied types as `written` found them in place of what they compute
/// to. The test of an `if` needs them: the decision's proofs, which the
/// branches hold, have to be carried along (a handler's `if invoice.state !=
/// Draft`, SW-8550). `None`, with everything undone, where none of them
/// gives a motive that checks now.
#[inline(never)]
fn unconfirmed_usual(
    cx: &mut Ctx,
    exprs: &mut Vec<Scrut>,
    written: &as_written::Written,
    base: usize,
    span: stitchwort_syntax::Span,
) -> Result<Option<Box<Bound>>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let mut named = exprs.clone();
    let mut budget = as_written::opened_budget(cx);
    let g = cx.g();
    let bound = g.machine.budget.limited(&mut budget, || {
        crate::undo::attempt(cx, |cx| {
            let scrutinees = (named.iter())
                .map(|s| cx.quote_folded(&cx.eval(&s.term)?))
                .collect::<Result<Vec<_>>>()?;
            let occurrences: Vec<Option<&Term>> = scrutinees.iter().map(Some).collect();
            let copied: Vec<usize> = written.copied.iter().map(|(l, _)| *l).collect();
            let mut type_terms = vec![Term::Refl; base];
            for &l in &copied {
                type_terms[l] = cx.quote_folded(&cx.types[l])?;
            }
            let today = as_written::Today {
                occurrences: &occurrences,
                copied: &copied,
                type_terms: &type_terms,
                goal_term: &written.target,
                goal_exact: true,
                needs_goal: &std::cell::Cell::new(false),
                goal_folded: None,
                untouched: &[],
                shown: true,
            };
            let (bound, later) = bind_usual(cx, &mut named, &today, base, None, span)?;
            Ok((!later).then_some(bound))
        })
    });
    match bound {
        Ok(Some(Some(Some(bound)))) => {
            *exprs = named;
            Ok(Some(Box::new(bound)))
        }
        Err(e) if crate::undo::fatal(&e) && !crate::undo::recoverable(cx, &e) => Err(e),
        _ => {
            snapshot.restore(cx);
            Ok(None)
        }
    }
}

/// The scrutinees bound as `written`, a generalisation the usual test had no
/// part in, says, if its motive checks: `None`, with nothing bound, if not.
///
/// The motive check has its own budget: a goal too large to read back can be
/// as slow to compare, and the `match` would otherwise fail at once. More
/// where every copy is known to be found: such a goal may hold the whole of
/// a program, computed. Where it runs out it is made once more with the
/// motive's calls as written: one that steps at once (`mixing 64 token`) is
/// otherwise computed to write the motive down, however large (SW-8518).
#[inline(never)]
fn bind_unconfirmed(
    cx: &mut Ctx,
    exprs: &[Scrut],
    written: &as_written::Written,
    base: usize,
    span: stitchwort_syntax::Span,
) -> Result<Option<Box<Bound>>> {
    let today = as_written::Today {
        occurrences: &[],
        copied: &[],
        type_terms: &[],
        goal_term: &Term::Refl,
        goal_exact: true,
        needs_goal: &std::cell::Cell::new(false),
        goal_folded: None,
        untouched: &[],
        shown: true,
    };
    let budget = match written.outcome {
        as_written::Outcome::Complete => crate::rewrite::search_budget(cx),
        _ => crate::rewrite::UNCONFIRMED_BUDGET,
    };
    let bind = |cx: &mut Ctx| {
        let snapshot = crate::undo::Snapshot::take(cx);
        let mut budget = budget;
        let g = cx.g();
        let bound = g.machine.budget.limited(&mut budget, || {
            crate::undo::attempt(cx, |cx| {
                let bound = bind_generalised(cx, exprs, &today, Some(written), base, None)?;
                let checks = motive_checks_now(cx, base, &bound.extra, &bound.motive, span)?;
                Ok(checks.then_some(Box::new(bound)))
            })
        });
        if !matches!(bound, Ok(Some(Some(Some(_))))) {
            snapshot.restore(cx);
        }
        bound
    };
    let bound = match bind(cx) {
        Ok(None) => crate::check::written_first(|| bind(cx)),
        bound => bound,
    };
    match bound {
        Ok(bound) => Ok(bound.flatten().flatten()),
        Err(e) if crate::undo::fatal(&e) && !crate::undo::recoverable(cx, &e) => Err(e),
        Err(_) => Ok(None),
    }
}

/// [`generalised_split`] in a case whose goal and hypotheses are too large to
/// read back unfolded: of what they compute to but for the calls that can't
/// hold the scrutinee ([`as_written::computed`]), as a written `match` there
/// is made ([`unconfirmed_now`]), if that has at most `most` nodes. A copy of the
/// scrutinee can't be missed, so there is nothing to warn of (SW-8535). Else, in
/// a further try, as they are written ([`as_written::opened`]). `None`,
/// before any alternative is checked, where neither can be done.
///
/// Nested splits stand on this frame too, as on [`generalised_split`]'s.
#[inline(never)]
pub(crate) fn generalised_large_split(
    cx: &mut Ctx,
    to_split: Box<ToSplit>,
    skip: Skip,
    span: stitchwort_syntax::Span,
    goal: &Value,
    most: u64,
) -> Result<Option<Term>> {
    let Some(mut split) = large_split_ready(cx, to_split, skip, span, goal, most)? else {
        return Ok(None);
    };
    let term = case_phase(&cx.g(), "the arms' goals", || {
        let arms = enter_large_split(cx, &mut split, span)?;
        let body = check_arms(cx, &arms);
        case_phase(&cx.g(), "the split's helper", || leave_arms(cx, arms, body))
    });
    cx.reset(split.mark);
    term.map(Some)
}

/// What [`generalised_large_split`] keeps across its alternatives' checks.
struct LargeSplit {
    mark: crate::check::Mark,
    base: usize,
    columns: Vec<Column>,
    exprs: Vec<Scrut>,
    alts: Vec<Alt>,
    bound: Option<Box<Bound>>,
}

/// [`generalised_large_split`]'s scrutinee, reading and binding: `None`, with
/// the context put back, where they can't be made.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn large_split_ready(
    cx: &mut Ctx,
    to_split: Box<ToSplit>,
    skip: Skip,
    span: stitchwort_syntax::Span,
    goal: &Value,
    most: u64,
) -> Result<Option<Box<LargeSplit>>> {
    let ToSplit {
        term,
        ty,
        name,
        alts,
    } = *to_split;
    let base = cx.level();
    let mark = cx.mark();
    let ready = (|| {
        let exprs = one_scrutinee(cx, term, ty, span, name, true)?;
        let computed = as_written::computed(cx, &exprs, goal, base, Some(skip), most)?;
        let written = match computed {
            Some(written) => written,
            None => match as_written::opened(cx, &exprs, goal, base, Some(skip), span)? {
                Some(written) => written,
                None => return Ok(None),
            },
        };
        let bound = bind_unconfirmed(cx, &exprs, &written, base, span)?;
        crate::undo::recovered(cx);
        Ok(bound.map(|bound| {
            Box::new(LargeSplit {
                mark,
                base,
                columns: vec![Column::Expr(0)],
                exprs,
                alts,
                bound: Some(bound),
            })
        }))
    })();
    if !matches!(ready, Ok(Some(_))) {
        cx.reset(mark);
    }
    ready
}

/// [`enter_arms`] of [`generalised_large_split`]'s alternatives.
#[inline(never)]
fn enter_large_split<'s>(
    cx: &mut Ctx,
    split: &'s mut LargeSplit,
    span: stitchwort_syntax::Span,
) -> Result<Box<Arms<'s>>> {
    let bound = split.bound.take().expect("bound once");
    let split = &*split;
    enter_arms(
        cx,
        Header {
            columns: &split.columns,
            exprs: &split.exprs,
            alts: &split.alts,
            absurd: &[],
            span,
            kind: MatchKind::Match,
            base: split.base,
        },
        bound,
        false,
        &[None],
        Vec::new(),
        true,
    )
}

/// A generalised `match`'s alternatives checked against its motive, and
/// its helper drafted: the rest of [`generalised_now`] once the
/// generalisation is chosen.
///
/// Every nested `match` and `cases` split stands on this frame, so all
/// that lives across the alternatives' checks is in [`Arms`], boxed
/// (SW-6814).
#[allow(clippy::too_many_arguments)]
fn in_arms(
    cx: &mut Ctx,
    columns: &[Column],
    exprs: &[Scrut],
    alts: &[Alt],
    absurd: &[Vec<Pattern>],
    span: stitchwort_syntax::Span,
    kind: MatchKind,
    base: usize,
    bound: Box<Bound>,
    motive_later: bool,
    normals: &[Option<Term>],
    not_found: Vec<(usize, Diagnostic)>,
    // Refined as written (`unconfirmed_now`).
    as_written: bool,
) -> Result<Term> {
    let arms = enter_arms(
        cx,
        Header {
            columns,
            exprs,
            alts,
            absurd,
            span,
            kind,
            base,
        },
        bound,
        motive_later,
        normals,
        not_found,
        as_written,
    )?;
    let body = check_arms(cx, &arms);
    case_phase(&cx.g(), "the split's helper", || leave_arms(cx, arms, body))
}

/// What a generalised `match` is, for [`in_arms`].
#[derive(Clone, Copy)]
struct Header<'a> {
    columns: &'a [Column],
    exprs: &'a [Scrut],
    alts: &'a [Alt],
    absurd: &'a [Vec<Pattern>],
    span: stitchwort_syntax::Span,
    kind: MatchKind,
    base: usize,
}

/// What [`enter_arms`] set up for [`in_arms`]' alternatives, and what
/// [`leave_arms`] needs after them.
struct Arms<'a> {
    header: Header<'a>,
    extra: Vec<Term>,
    equations: Vec<(usize, usize)>,
    depth: usize,
    motive: Value,
    motive_later: bool,
    not_found: Vec<(usize, Diagnostic)>,
    as_written: bool,
    /// The levels of the columns.
    levels: Vec<usize>,
    compiled: Compiled<'a>,
    /// How many scrutinees were noted before this `match`'s.
    known: usize,
    /// How many of `Ctx::unread_scrutinees` were noted before this
    /// `match`'s.
    unread: usize,
    /// How many of `Ctx::uncomputed_scrutinees` were noted before this
    /// `match`'s.
    uncomputed: usize,
    /// How many of `Ctx::stated` were noted before this `match`'s.
    stated: usize,
    /// What `arm_display::note_scrutinees` noted.
    shown: usize,
    /// How many proofs `Decl::taken_proofs` held before this `match`'s.
    taken_before: usize,
    saved_statement: Option<Rc<crate::check::Statement>>,
}

/// [`in_arms`]' alternatives, checked against the motive, with the
/// warnings for arms never reached.
fn check_arms(cx: &mut Ctx, arms: &Arms) -> Result<Term> {
    let Header { alts, kind, .. } = arms.header;
    in_alternatives(cx, kind, alts, &arms.levels, |cx| {
        let reach = crate::families::enter_reach(cx);
        let body = check_tree_here(cx, &arms.compiled.tree, &arms.motive);
        arms_checked(cx, arms, reach, body)
    })
}

/// [`check_arms`] once the arms are checked, out of line.
#[inline(never)]
fn arms_checked(
    cx: &mut Ctx,
    arms: &Arms,
    reach: Box<crate::families::OuterReach>,
    body: Result<Term>,
) -> Result<Term> {
    // The level is what it was before the arms, unless they failed, and then
    // nothing is compiled again.
    let recheck = (arms.compiled).recheck(&arms.levels, arms.header.span, cx.level(), &arms.motive);
    let body = crate::families::leave_reach(cx, reach, arms.as_written, &recheck, body);
    cx.scrutinees.truncate(arms.known);
    cx.unread_scrutinees.truncate(arms.unread);
    cx.uncomputed_scrutinees.truncate(arms.uncomputed);
    cx.stated.truncate(arms.stated);
    body
}

/// [`in_arms`] before the alternatives: the case tree, the scrutinees
/// noted, and the statement the arms are checked against. Out of line,
/// as is [`leave_arms`], so that the frame nested `match`es stand on stays
/// small (SW-6782).
#[allow(clippy::too_many_arguments, clippy::boxed_local)]
#[inline(never)]
fn enter_arms<'a>(
    cx: &mut Ctx,
    header: Header<'a>,
    bound: Box<Bound>,
    motive_later: bool,
    normals: &[Option<Term>],
    not_found: Vec<(usize, Diagnostic)>,
    as_written: bool,
) -> Result<Box<Arms<'a>>> {
    let Header {
        columns,
        exprs,
        alts,
        absurd,
        span,
        kind,
        base,
    } = header;
    let Bound {
        extra,
        equations,
        depth,
        motive,
        copies,
        taken,
        ..
    } = *bound;
    let levels: Vec<usize> = columns
        .iter()
        .map(|c| match c {
            Column::Var(_, x) => cx.lookup(&x.text).expect("looked up before"),
            Column::Expr(i) => base + i,
        })
        .collect();
    let compiled = compile(cx, alts, absurd, &levels, span, kind)?;
    // While the alternatives are checked, a mismatch that still contains a
    // scrutinee says why (`Ctx::mismatch`).
    let known = cx.scrutinees.len();
    cx.scrutinees.extend(
        exprs
            .iter()
            .enumerate()
            .zip(normals)
            .filter_map(|((i, s), normal)| {
                let normal = normal.as_ref()?;
                let equation = equations.iter().find(|&&(j, _)| j == i).map(|&(_, l)| l);
                (!matches!(normal.strip_loc(), Term::Var(_)))
                    .then(|| (base, normal.clone(), s.span, base + i, equation))
            }),
    );
    // Those left uncomputed, as elaborated: read back only if an arm fails
    // (`Ctx::note_equation_wanted`, `Ctx::refined_again`). Not one the
    // source names: rewriting along its equation would change what such a
    // `match` checks to on its first check, so only the hidden-equation
    // retry's are kept ([`Scrut::hidden_equation`]), not the
    // decision-transport retry's, for the same reason.
    let unread = cx.unread_scrutinees.len();
    cx.unread_scrutinees.extend(
        exprs
            .iter()
            .enumerate()
            .zip(normals)
            .filter(|((_, s), normal)| {
                normal.is_none()
                    && !matches!(s.term.strip_loc(), Term::Var(_))
                    && (s.name.is_none() || s.hidden_equation)
            })
            .map(|((i, s), _)| {
                let equation = equations.iter().find(|&&(j, _)| j == i).map(|&(_, l)| l);
                (base, s.term.clone(), s.span, base + i, equation)
            }),
    );
    let uncomputed = cx.uncomputed_scrutinees.len();
    let stated = cx.stated.len();
    for &(i, equation) in &equations {
        let s = &exprs[i];
        if as_written && normals[i].is_none() && !s.hidden_equation {
            (cx.uncomputed_scrutinees).push((
                base,
                s.term.clone(),
                s.span,
                base + i,
                Some(equation),
            ));
        }
        if let Some(prop) = &exprs[i].stated {
            cx.stated.push(crate::check::Stated {
                prop: prop.clone(),
                base,
                matched: base + i,
                equation,
            });
        }
    }
    let shown =
        crate::arm_display::note_scrutinees(cx, exprs.iter().map(|s| &s.term), base, &equations);
    // While the alternatives are checked, a goal shown writes each proof
    // taken out of it as it was written (`h n`), not as the variable
    // standing for it (SW-6899).
    let taken_before = cx.e.decl.taken_proofs.borrow().len();
    cx.e.decl.taken_proofs.borrow_mut().extend(taken);
    // The arms of a `match` on the statement are checked against its motive:
    // the statement with each scrutinee written in it replaced by the
    // variable standing for it, which an arm's pattern then fills in
    // (`pick (n == 0) < 2` is `pick True < 2` in the `True` arm, where it
    // computes to `True = True`).
    let saved_statement = cx.statement.clone();
    if cx.statement_arms
        && let Some(outer) = &saved_statement
        && let Some(term) = written_motive(cx, outer, exprs, base, &copies)
    {
        cx.statement = Some(Rc::new(crate::check::Statement {
            term: Rc::new(term),
            level: cx.level(),
            at: outer.at,
            outer: Some(outer.clone()),
        }));
    }
    Ok(Box::new(Arms {
        header,
        extra,
        equations,
        depth,
        motive,
        motive_later,
        not_found,
        as_written,
        levels,
        compiled,
        known,
        unread,
        uncomputed,
        stated,
        shown,
        taken_before,
        saved_statement,
    }))
}

/// Whether the bodies of `alts` write the variable `name` (or a field of it).
fn arms_mention(alts: &[Alt], name: &str) -> bool {
    (alts.iter().filter_map(|alt| alt.body.as_ref()))
        .any(|body| crate::lint::mentions_variable(body, name))
}

/// [`in_arms`] after the alternatives: the context put back, the warnings
/// for scrutinees not found, and the `match`'s term.
#[inline(never)]
fn leave_arms(cx: &mut Ctx, arms: Box<Arms>, body: Result<Term>) -> Result<Term> {
    let Arms {
        header:
            Header {
                columns,
                exprs,
                alts,
                span,
                kind,
                base,
                ..
            },
        extra,
        equations,
        depth,
        motive,
        motive_later,
        not_found,
        levels,
        compiled,
        shown,
        taken_before,
        saved_statement,
        ..
    } = *arms;
    drop(compiled);
    cx.statement = saved_statement;
    crate::arm_display::forget_scrutinees(cx, shown);
    cx.e.decl.taken_proofs.borrow_mut().truncate(taken_before);
    let motive = &motive;
    let equations = &equations[..];
    // A pattern `let` is a `match` the compiler makes, not one written in the
    // source: its names are bound by the arms whether the goal changes or not.
    // When one of them (or a later statement) fails, every enclosing `let`
    // would otherwise repeat the warning, one per `let` for one error
    // (SW-3742). The error is the one to report.
    let mut body = body;
    if !not_found.is_empty() && !matches!(kind, MatchKind::Let | MatchKind::ClauseArgument) {
        if body.is_err() {
            let column = one_by_one::column_of(columns, not_found[0].0);
            cx.e.decl.unfound.set(column.map(|column| (span, column)));
        }
        // If the alternatives failed, whether they use an equation isn't
        // known; the failure is then likely to be this (SW-1485).
        // A `_` in one is an unknown applied to all it may use, the equation
        // too, so where it is solved what counts is its solution. One still
        // open may yet be solved with the equation.
        let used = body
            .as_ref()
            .ok()
            .map(|body| match cx.e.zonk_keeping(body, depth, &|_| true) {
                Ok(solved) => free_levels(&solved, depth),
                Err(_) => free_levels(body, depth),
            });
        // What the arms use of the equations beside what a `?` may: a hole
        // stands for a proof that may use all in scope.
        let written = (body.as_ref().ok())
            .map(|body| free_levels_outside_goals(cx, body, depth))
            .unwrap_or_default();
        let mut warnings = cx.e.attempt.lambda_warnings.borrow_mut();
        // The expressions warned about, here or on an earlier try.
        let mut unfound = Vec::new();
        for (i, warning) in not_found {
            // One without a name has no equation to be unused, so is given
            // only when its arms fail: a pass there is a case split for
            // evidence.
            let unused = if exprs[i]
                .name
                .as_ref()
                .is_none_or(|n| n.text == crate::decreasing::FOUND || n.text == TESTED)
            {
                body.is_err()
            } else {
                // An arm still to be written may use the equation yet. But what
                // its goal shows is what it is written by, and that has the
                // expression where the arm's pattern is expected.
                let used = match warning.kind {
                    stitchwort_syntax::Kind::MatchLeftAsWritten if body.is_ok() => Some(&written),
                    _ => used.as_ref(),
                };
                (equations.iter())
                    .any(|&(j, level)| j == i && used.is_none_or(|used| !used.contains(&level)))
            };
            // Failing arms that write the equation's name can't be checked
            // for using it, and the failure is then about what they do
            // with it, not about the `match` (SW-1614).
            let unused = unused
                && !(body.is_err()
                    && exprs[i]
                        .name
                        .as_ref()
                        .is_some_and(|n| arms_mention(alts, &n.text)));
            let span = warning.labels.first().map(|l| l.span);
            let warned = (warnings.iter())
                .any(|w| w.code == warning.code && w.labels.first().map(|l| l.span) == span);
            if unused {
                unfound.push(exprs[i].span);
            }
            if unused && !warned {
                warnings.push(warning);
            }
        }
        drop(warnings);
        // This `match`'s own missing cases, reported with a hypothesis left
        // unrefined: one it rules out isn't dropped, so the case may be
        // impossible, and the error says so in place of offering to add it
        // (SW-7839).
        body = match body {
            Err(d)
                if !unfound.is_empty()
                    && d.missing_data().is_some()
                    && d.primary_span() == Some(span) =>
            {
                let mut d = d.with_missing_unrefined().with_note(
                    "see to the warning below first: this `match` didn't find one of its \
                     expressions, so its hypotheses are unchanged and a case listed here \
                     may be impossible",
                );
                for at in unfound {
                    d = d.with_label(at, "not found: see the warning");
                }
                Err(d)
            }
            body => body,
        };
    }
    let body = body?;
    let eqs = (0..levels.len())
        .map(|c| {
            let i = match columns[c] {
                Column::Expr(i) => i,
                Column::Var(..) => return None,
            };
            equations.iter().find(|&&(j, _)| j == i).map(|&(_, l)| l)
        })
        .collect();
    lift::draft_with(
        cx,
        base,
        extra,
        body,
        motive,
        span,
        motive_later,
        Some((levels, eqs)),
    )
}

/// The goal read back folded (calls as calls, [`Ctx::quote_folded`]), in the
/// `match`'s context, when the usual occurrence test refines nothing in it:
/// no scrutinee occurs in its unfolded form `goal_term`, and it mentions no
/// copied variable either way. The arms' goal is then the goal itself, so
/// they keep it as the user wrote it (`list.allergens`, not its unfolded
/// body) and their errors and goals print it that way (SW-2554). It is equal
/// by computation to the unfolded goal the usual test would give the arms.
/// `None` otherwise, or if reading it back fails in a way that can be
/// recovered from.
fn unrefined_goal(
    cx: &Ctx,
    occurrences: &[Option<&Term>],
    copied: &[usize],
    goal: &Value,
    goal_term: &Term,
    base: usize,
) -> Result<Option<Term>> {
    let mentions_copy = |t: &Term| free_levels(t, base).iter().any(|l| copied.contains(l));
    if any_occurs(occurrences, goal_term) || mentions_copy(goal_term) {
        return Ok(None);
    }
    match cx.quote_folded(goal) {
        Ok(folded) => Ok((!mentions_copy(&folded)).then_some(folded)),
        Err(e) if crate::undo::recoverable(cx, &e) => {
            crate::undo::recovered(cx);
            Ok(None)
        }
        Err(e) => Err(e),
    }
}

/// A generalised `match`'s variables bound and its motive made: the
/// arguments its helper is passed, the equations `h : e = s` (scrutinee
/// index, level), and the motive, in `depth` variables.
struct Bound {
    extra: Vec<Term>,
    equations: Vec<(usize, usize)>,
    /// Each copied variable's level, with its copy's.
    copies: Vec<(usize, usize)>,
    depth: usize,
    motive: Value,
    /// Whether the motive is the goal as given, read back folded
    /// ([`unrefined_goal`]): nothing in it was generalised.
    as_given: bool,
    /// The proofs taken out of the goal, for showing them as written in a
    /// goal at an arm ([`TakenProof`]).
    taken: Vec<TakenProof>,
}

/// The names of the first `n` variables in scope, for `STITCHWORT_TRACE_MATCH`
/// (a variable the context doesn't name is `x<level>`).
fn trace_names(cx: &Ctx, n: usize) -> Vec<Name> {
    (0..n)
        .map(|i| {
            cx.names
                .get(i)
                .cloned()
                .unwrap_or_else(|| format!("x{i}").into())
        })
        .collect()
}

/// `STITCHWORT_TRACE_MATCH`: an attempt's header, with its scrutinees.
#[cold]
fn trace_attempt(cx: &Ctx, exprs: &[Scrut], base: usize) {
    let g = cx.g();
    let names = trace_names(cx, base);
    let shown: Vec<String> = (exprs.iter())
        .map(|s| {
            let term = crate::trace::match_term(&g, &names, &[], &s.term);
            match &s.name {
                Some(h) => format!("{term} (as {})", h.text),
                None => term,
            }
        })
        .collect();
    crate::trace::match_attempt(&shown);
}

/// `STITCHWORT_TRACE_MATCH`: a proof taken out of the goal, how it is
/// known, where it stands, and the type its variable gets (`expected`, in
/// the variables bound so far).
#[cold]
fn trace_taken(cx: &Ctx, p: &Taken, expected: &Term, base: usize) {
    let g = cx.g();
    let names = trace_names(cx, base);
    let under: Vec<Name> = p.binders.iter().map(|(x, ..)| x.clone()).collect();
    let how = match p.by_place {
        Some(Place::Call(f)) => match g.env.get_def(f) {
            Some(def) => format!("by its place, in a call of `{}`", def.name()),
            None => "by its place".to_string(),
        },
        Some(Place::Field(d, _)) => format!("by its place, in a value of `{}`", g.data(d).name()),
        None => "by its term".to_string(),
    };
    let closed = match under.is_empty() {
        true => String::new(),
        false => format!(", closed over {} binder(s)", under.len()),
    };
    crate::trace::match_line(&format!(
        "takes out proof {} (argument {}, known {how}{closed}): variable of type {}",
        crate::trace::match_term(&g, &names, &under, &p.at),
        p.position() + 1,
        crate::trace::match_term(&g, &trace_names(cx, cx.level()), &[], expected),
    ));
}

/// `STITCHWORT_TRACE_MATCH`: a term the generalisation replaced as a
/// decision's proofs carried along (`kind`: `transported` or `decided
/// if`).
#[cold]
fn trace_carried(
    g: &Ev,
    kind: &str,
    (base, depth): (usize, usize),
    under: usize,
    t: &Term,
    to: &Term,
) {
    let names = |n: usize| -> Vec<Name> { (0..n).map(|i| format!("x{i}").into()).collect() };
    crate::trace::match_line(&format!(
        "{kind}: {} => {}",
        crate::trace::match_term(g, &names(base + under), &[], t),
        crate::trace::match_term(g, &names(depth + under), &[], to),
    ));
}

/// Binds the scrutinees' variables, then the copies, then the equations,
/// and makes the motive: from `written` if given (`as_written`), else by
/// the usual occurrence test (`today`).
fn bind_generalised(
    cx: &mut Ctx,
    exprs: &[Scrut],
    today: &as_written::Today,
    written: Option<&as_written::Written>,
    base: usize,
    transport: Option<Transport>,
) -> Result<Bound> {
    bind_generalised_with(cx, exprs, today, written, base, transport, &[])
}

/// [`bind_generalised`], with the proofs `taken` out of the goal and the
/// copies' types as variables of their own: each bound after the scrutinees
/// and among the copies, after what its type mentions, and passed as
/// written.
fn bind_generalised_with(
    cx: &mut Ctx,
    exprs: &[Scrut],
    today: &as_written::Today,
    written: Option<&as_written::Written>,
    base: usize,
    transport: Option<Transport>,
    taken: &[Taken],
) -> Result<Bound> {
    let g = cx.g();
    let e = exprs.len();
    let tracing = crate::trace::match_on();
    if tracing {
        trace_attempt(cx, exprs, base);
    }
    let mut extra = Vec::new();
    for s in exprs {
        cx.bind_hidden(scrutinee_name(s), s.ty.clone());
        if let Some(l) = s.alias {
            cx.rebind(l, cx.level() - 1);
        }
        extra.push(s.term.clone());
    }
    // The equations `h : e = s`, about the original expression: after the
    // copies, unless a decision's proofs are carried along them, which the
    // copies' types may then mention.
    let mut equations = Vec::new();
    let bind_equations =
        |cx: &mut Ctx, equations: &mut Vec<(usize, usize)>, extra: &mut Vec<Term>| {
            for (i, s) in exprs.iter().enumerate() {
                if let Some(h) = &s.name {
                    let depth = cx.level();
                    equations.push((i, depth));
                    let shift = |t: &Term| t.shift(&g, depth - base, 0);
                    let eq = Term::Eq(
                        Some(Rc::new(shift(&s.ty_term)?)),
                        Rc::new(shift(&s.term)?),
                        Rc::new(Term::Var(depth - 1 - (base + i))),
                    );
                    let value = cx.eval(&eq)?;
                    cx.bind(&h.text, value);
                    extra.push(Term::Refl);
                }
            }
            Result::Ok(())
        };
    let transport = match transport {
        Some(mut t) => {
            bind_equations(cx, &mut equations, &mut extra)?;
            t.equations = (0..e)
                .map(|i| equations.iter().find(|&&(j, _)| j == i).map(|&(_, l)| l))
                .collect();
            Some(t)
        }
        None => None,
    };
    let copied: Vec<usize> = match written {
        Some(w) => w.copied.iter().map(|(l, _)| *l).collect(),
        None => today.copied.to_vec(),
    };
    // Each copy's type as it will be bound: as written, it is in the
    // `match`'s context and its scrutinees' variables (`today` has no
    // types then).
    let mentions = |i: usize| match written {
        Some(w) => free_levels(&w.copied[i].1, base + e),
        None => free_levels(&today.type_terms[copied[i]], base),
    };
    let mut copies = HashMap::default();
    // The copies of the hypotheses that the types and the goal keep.
    let mut unused: Vec<(usize, usize)> = Vec::new();
    let mut proofs: Vec<(&Taken, usize)> = Vec::new();
    // The proofs taken out, as they were written, for showing them so in a
    // goal at an arm. Only those bound outside the goal's binders: one
    // closed over them is applied to the binders where it is used.
    let mut shown: Vec<TakenProof> = Vec::new();
    // The copies (`Ok`, by position in `copied`) and the proofs taken out
    // (`Err`, by position in `taken`), each after what its type mentions.
    let order: Vec<std::result::Result<usize, usize>> = match taken {
        [] => dependency_order(&copied, mentions)
            .into_iter()
            .map(Ok)
            .collect(),
        _ => taken_order(&copied, today.type_terms, taken, base),
    };
    for item in order {
        let depth = cx.level();
        let i = match item {
            Ok(i) => i,
            Err(j) => {
                let generalise = Generalise {
                    base,
                    depth,
                    exprs: today.occurrences,
                    copies: &copies,
                    transport: None,
                    proofs: &proofs,
                    inside_if: false,
                };
                let ty = taken[j].expected(&g, &generalise)?;
                if tracing {
                    trace_taken(cx, &taken[j], &ty, base);
                }
                let value = cx.eval(&ty)?;
                cx.bind_hidden(TAKEN.into(), value);
                proofs.push((&taken[j], depth));
                if taken[j].binders.is_empty() {
                    shown.push(TakenProof {
                        level: depth,
                        term: taken[j].at.clone(),
                        vars: base,
                    });
                }
                extra.push(taken[j].passed());
                continue;
            }
        };
        let l = copied[i];
        let ty = match written {
            Some(w) => as_written::moved(&g, &w.copied[i].1, base, e, depth, &copies)?,
            None => Generalise {
                base,
                depth,
                exprs: today.occurrences,
                copies: &copies,
                transport: transport.as_ref(),
                proofs: &proofs,
                inside_if: false,
            }
            .apply(&g, &today.type_terms[l])?,
        };
        let value = cx.eval(&ty)?;
        cx.bind_hidden(cx.names[l].clone(), value);
        cx.rebind(l, depth);
        if (transport.as_ref()).is_some_and(|t| t.kept_proofs.contains(&l)) {
            unused.push((l, depth));
        } else {
            copies.insert(l, depth);
        }
        extra.push(Term::Var(base - 1 - l));
    }
    if transport.is_none() {
        bind_equations(cx, &mut equations, &mut extra)?;
    }
    let depth = cx.level();
    let goal_term = match (written, today.goal_folded) {
        (Some(w), _) => as_written::moved(&g, &w.goal, base, e, depth, &copies)?,
        (None, Some(folded)) => folded.shift(&g, depth - base, 0)?,
        (None, None) => Generalise {
            base,
            depth,
            exprs: today.occurrences,
            copies: &copies,
            transport: transport.as_ref(),
            proofs: &proofs,
            inside_if: false,
        }
        .apply(&g, today.goal_term)?,
    };
    let motive = cx.eval(&goal_term)?;
    if tracing {
        let names = trace_names(cx, depth);
        crate::trace::match_line(&format!(
            "motive: {}",
            crate::trace::match_value(&g, &names, &motive)
        ));
    }
    let as_given = written.is_none() && (today.goal_folded.is_some() || today.shown);
    let mut copies: Vec<(usize, usize)> = copies.into_iter().chain(unused).collect();
    copies.sort_unstable();
    Ok(Bound {
        extra,
        equations,
        copies,
        depth,
        motive,
        as_given,
        taken: shown,
    })
}

/// The scrutinees' normal forms, for the occurrence test: each as types
/// hold it (evaluated and read back), or `None` if it is larger than
/// everything it is looked for in (the variables' types `type_terms`, the
/// goal `goal`, the scrutinees' types), so occurs in none of them.
///
/// A scrutinee is read back only that far: one whose normal form is huge,
/// like a search bounded by a literal (`search xs 1 10000`), unfolded
/// through 10,000 `if`s each stuck on the unknown `xs`, isn't computed
/// past the size of the largest of them (SW-982). Read-back visits at most
/// as many values as its term has nodes, so one that gives up past `cap`
/// visits had more than `cap` nodes, and a term can only occur in one at
/// least as large.
///
/// One whose normal form takes more than [`crate::check::READ_STEPS`] steps to compute
/// (a proof whose type mentions a graph search, SW-6127) is read as
/// written instead, which is the same value: the test then finds it where
/// a target shows it as the same call, and may miss it where a target
/// holds it computed, as for a variable's type read as written
/// ([`read_type`]).
///
/// With several scrutinees each is read back in full (up to the step cap),
/// since whether one is part of another (which this version can't
/// generalise) is a question about the scrutinees themselves, however
/// large.
///
/// A single scrutinee that [`cannot_occur`] isn't computed at all, and is
/// `None` too. Also returned, for each scrutinee: whether it was left
/// uncomputed with free variables, so that its normal form might have been
/// a variable, which [`not_found`] doesn't warn about. And last, whether one
/// was read as written for want of steps.
fn normals(
    cx: &Ctx,
    exprs: &[Scrut],
    type_terms: &[Term],
    goal: &Term,
    base: usize,
) -> Result<(Vec<Option<Term>>, Vec<bool>, bool)> {
    let g = cx.g();
    let cap = match exprs {
        [_] => (type_terms.iter())
            .chain([goal])
            .chain(exprs.iter().map(|s| &s.ty_term))
            .map(crate::search::size)
            .max()
            .unwrap_or(0) as u64,
        _ => u64::MAX,
    };
    // A type is never `refl`: that is a skipped level's placeholder.
    let targets = || {
        (type_terms.iter())
            .filter(|t| !matches!(t, Term::Refl))
            .chain([goal])
            .chain(exprs.iter().map(|s| &s.ty_term))
    };
    let mut unread = vec![false; exprs.len()];
    let cut = std::cell::Cell::new(false);
    let normals = (exprs.iter().zip(&mut unread))
        .map(|(s, unread)| match &s.normal {
            Some(normal) => Ok(Some(normal.clone())),
            None if exprs.len() == 1 && cannot_occur(&g, s, targets(), base) => {
                *unread = !closed(s, base);
                Ok(None)
            }
            None => (|| {
                let value = cx.eval(&s.term)?;
                let read =
                    crate::check::within_read_steps(&g, || quote_at_most(&g, base, &value, cap))?;
                Ok(match read {
                    Some(normal) => normal,
                    None => {
                        cut.set(true);
                        Some(stitchwort_core::value::quote_as_written(&g, base, &value)?)
                    }
                })
            })()
            .map_err(|d| in_scrutinee(d, s.span)),
        })
        .collect::<Result<_>>()?;
    Ok((normals, unread, cut.get()))
}

/// Whether `s` has no free variables or unknowns (an unknown's solution
/// may mention variables).
fn closed(s: &Scrut, base: usize) -> bool {
    free_levels(&s.term, base).is_empty()
        && !s.term.subterms().any(|(t, _)| matches!(t, Term::Meta(_)))
}

/// Whether `s`'s normal form can be seen, without computing it, to occur in
/// none of `targets` (read back, in a context of `base` variables), so
/// that [`normals`] needn't run it: a `match` in `main` on a long handled
/// computation would otherwise run it at check time (SW-1096,
/// docs/proposals/match-generalisation-evaluation.md).
///
/// It does if `s`'s type is a data type `D` and the targets hold only
/// variables, data types, sorts, Π, λ, applications, `=`, annotations and
/// definitions whose types end in a sort or in a data type other than `D`.
/// The normal form, of type `D`, is neither a type nor a function, nor a
/// redex. So a subterm of a target that equals it would be headed by a
/// definition whose type ends in `D`, or by a variable free in both. There
/// is no such variable if `s` has no free variables or unknowns, or if the
/// targets have no free variables.
fn cannot_occur<'a>(
    g: &Ev,
    s: &Scrut,
    mut targets: impl Iterator<Item = &'a Term>,
    base: usize,
) -> bool {
    let Term::Data(d, _) = s.ty_term.strip_loc() else {
        return false;
    };
    let closed = closed(s, base);
    let other = |f: &DefId| {
        let Some(def) = g.env.get_def(*f) else {
            return false;
        };
        let mut ty = def.ty().strip_loc();
        while let Term::Pi(_, _, _, b, _) = ty {
            ty = b.strip_loc();
        }
        match ty {
            Term::Sort(_) => true,
            Term::Data(e, _) => e != d,
            _ => false,
        }
    };
    targets.all(|t| {
        t.subterms().all(|(t, under)| match t {
            Term::Var(ix) => closed || *ix < under,
            Term::Def(f) => other(f),
            Term::Data(..)
            | Term::Sort(_)
            | Term::Pi(..)
            | Term::Lam(..)
            | Term::App(..)
            | Term::Ann(..)
            | Term::Eq(..)
            | Term::Loc(..) => true,
            _ => false,
        })
    })
}

/// For a `match` that ran out of resources generalising: the first call in
/// a scrutinee given a number (a literal of 2 or more, or a definition that
/// is one), suggesting a variable in its place. A call such as `settle
/// plan 1000` is computed that many rounds deep when the hypotheses that
/// mention it are read back, and a lemma for any number isn't (AoC 2020 day
/// 11, SW-1477).
fn number_argument_note(cx: &Ctx, exprs: &[Scrut]) -> Option<String> {
    let g = cx.g();
    // The number as the note shows it, and as it says to use it.
    let number = |arg: &Term| -> Option<(String, String)> {
        let literal = |t: &Term| match t.strip_loc() {
            Term::Nat(n) if **n >= 2u32.into() => Some(n.to_string()),
            _ => None,
        };
        match arg.strip_loc() {
            Term::Def(id) => {
                let def = g.def(*id);
                let value = literal(def.computing_body()?)?;
                let name = format!("`{}`", crate::scope::display(def.name()));
                Some((format!("{name} ({value})"), name))
            }
            arg => literal(arg).map(|n| (format!("`{n}`"), format!("`{n}`"))),
        }
    };
    let (call, (shown, used)) = exprs
        .iter()
        .flat_map(|scrut| scrut.term.subterms())
        .find_map(|(t, _)| {
            let (Term::Def(head), args) = t.spine() else {
                return None;
            };
            let n = args.iter().find_map(|a| number(a))?;
            Some((crate::scope::display(g.def(*head).name()).to_string(), n))
        })?;
    Some(format!(
        "`{call}` is called here with the number {shown}, so it is computed in full: make \
         the number a variable, stating a lemma for any `n`, and use the lemma with {used}"
    ))
}

/// `d`, if it is running out of resources with nothing saying where, said
/// to have happened computing the scrutinee at `span`.
fn in_scrutinee(d: Diagnostic, span: stitchwort_syntax::Span) -> Diagnostic {
    ran_out_at(d, span, "while computing what this `match` matches on")
}

/// `d`, if it is running out of resources with nothing saying where,
/// labelled `label` at `span`.
fn ran_out_at(d: Diagnostic, span: stitchwort_syntax::Span, label: &str) -> Diagnostic {
    if crate::undo::fatal(&d) && d.labels.is_empty() {
        d.with_label(span, label)
    } else {
        d
    }
}

/// The warnings for the named expression scrutinees that occur neither in
/// the goal nor in a hypothesis, by index: such a `match` replaces nothing,
/// so every alternative has the goal unchanged. Each is given only if the
/// alternatives don't use its equation either, and only in a proof, whose
/// goal is a proposition. The label shows the expression and the note the
/// goal as written (`goal_folded`, [`unrefined_goal`]), the forms the arms
/// see, not the unfolded ones the occurrence test compared, which print a
/// definition's body for each call in them (SW-2554). None is given if the
/// goal holds an unknown, or for one left uncomputed with free variables
/// (`unread`): its normal form might have been a variable, which this
/// never warns about.
///
/// With `mixed`, `goal_normal` is the goal read with calls kept folded
/// ([`mixed_goal`]), which answers whether an expression is found; `None`
/// where a warning needs the goal read back unfolded, to say whether it
/// holds an unknown or to print it.
#[allow(clippy::too_many_arguments)]
fn not_found(
    cx: &Ctx,
    exprs: &[Scrut],
    normals: &[Option<Term>],
    unread: &[bool],
    copied: &[usize],
    type_terms: &[Term],
    goal: &Value,
    goal_normal: &Term,
    mixed: Option<&MixedGoal>,
    goal_folded: Option<&Term>,
) -> Result<Option<Vec<(usize, Diagnostic)>>> {
    let g = cx.g();
    let mut out = Vec::new();
    // A goal holding an unknown may still be filled in with the expression,
    // as a failed first try at a call's arguments shows. One in a kept call
    // might not survive its unfolding.
    let unsettled = goal_normal
        .subterms()
        .any(|(t, _)| matches!(t, Term::Meta(_)));
    if mixed.is_some() && unsettled {
        return Ok(None);
    }
    // Whether the goal is a proposition is worked out for a stuck call or an
    // applied variable (`rule.Keeps step`) only once something isn't found.
    let mut proposition = crate::patlet::proposition(cx, goal)?;
    if unsettled || !proposition && !crate::patlet::stuck(cx, goal)? {
        return Ok(Some(out));
    }
    // Every goal shown below is the one as written, so a mixed one is never
    // printed: but for these notes, which show the unfolded goal.
    let has_lambda = |t: &Term| t.subterms().any(|(t, _)| matches!(t, Term::Lam(..)));
    for (((i, s), normal), &unread) in exprs.iter().enumerate().zip(normals).zip(unread) {
        // A proof, whose type is a proposition, is never expected in the
        // goal: splitting it is why it is matched.
        if crate::patlet::proposition(cx, &s.ty)? {
            continue;
        }
        // One larger than every type and the goal occurs in none of them.
        let found = |t: &Term| normal.as_ref().is_some_and(|n| occurs(n, t));
        if unread
            || normal
                .as_ref()
                .is_some_and(|n| matches!(n.strip_loc(), Term::Var(_)))
            || copied.iter().any(|&l| found(&type_terms[l]))
            || found(goal_normal)
        {
            continue;
        }
        if !proposition {
            proposition = crate::patlet::stuck_proposition(cx, goal)?;
            if !proposition {
                return Ok(Some(out));
            }
        }
        if mixed.is_some_and(|m| m.hidden_unknown)
            || mixed.is_some()
                && (goal_folded.is_none_or(has_lambda)
                    || normal.is_some()
                        && goal_folded.is_some_and(|folded| occurs(&s.term, folded)))
        {
            return Ok(None);
        }
        let names = cx.shown_names(false);
        // Without the goal as written, the goal shown is the computed one, so
        // the expression is shown computed too.
        let shown_term = match (goal_folded, normal) {
            (None, Some(normal)) => normal,
            _ => &s.term,
        };
        let shown = pretty::term_for_message_in(&g, cx.e, &names, shown_term);
        let goal_shown_term = goal_folded.unwrap_or(goal_normal);
        let goal_shown = pretty::term_for_message_in(&g, cx.e, &names, goal_shown_term);
        // `f x` and `y => f x y` are different terms to the search. Said
        // only of a lambda the goal shows.
        let eta = lambda_applies_head(goal_shown_term, &s.term)
            && has_lambda(goal_normal)
            && !normal.as_ref().is_some_and(has_lambda);
        // Whether a note says why, in this `match`'s own case.
        let mut advised = false;
        let mut warning = Diagnostic::warning(
            "W-MATCH-NOT-FOUND",
            "this `match` didn't find its expression in the goal, so every arm has the goal \
             unchanged",
        )
        .with_label(s.span, format!("looked for `{shown}`"))
        .with_note(format!("in the goal `{goal_shown}`"));
        // The expression is in the goal as written, but not once both are
        // computed (`isBig 20` in `pick (isBig 20) = 1`, which computes to
        // `1 = 1`): show the computed forms, which say why.
        if let Some(normal) = normal
            && goal_folded.is_some_and(|folded| occurs(&s.term, folded))
        {
            advised = true;
            warning = warning.with_kind(stitchwort_syntax::Kind::MatchLeftAsWritten);
            let normal_shown = pretty::term_for_message_in(&g, cx.e, &names, normal);
            let goal_normal_shown = pretty::term_for_message_in(&g, cx.e, &names, goal_normal);
            warning = warning.with_note(format!(
                "computed, the expression is `{normal_shown}` and the goal \
                 `{goal_normal_shown}`, which doesn't contain it"
            ));
            if let Some(name) = &s.name
                && name.text != crate::decreasing::FOUND
                && name.text != TESTED
            {
                warning = warning.with_note(format!(
                    "`{name}` says what it is in each arm: `rewrite {name}` there puts that in \
                     its place",
                    name = name.text
                ));
            }
        }
        warning = warning.with_generic_note(
            "only the expression's own term is found in what the goal computes to, not another \
             equal to it: write the expression as the goal shows it (or `rewrite` the goal to \
             the form you want, or bind it with a `let` before the `match`)",
        );
        if eta {
            advised = true;
            warning = warning.with_note(
                "the goal has a function written as a lambda: a function given without its \
                 argument (`f x`) is not the same term as `y => f x y`, so write the lambda",
            );
        }
        if let Some(note) = unsplit_match_note(&goal_shown) {
            warning = warning.with_note(note);
        }
        if let Some(note) = in_field_note(cx, s, normal.as_ref(), &shown, goal) {
            advised = true;
            warning = warning.with_note(note);
        }
        // Every expression is looked for before any is decided, so one that
        // is only in an arm of the program's `match` on another is out of
        // reach here, and within it once that other is decided (SW-7751).
        let other = exprs.iter().zip(normals).enumerate().find(|(j, (_, n))| {
            *j != i
                && n.as_ref().is_some_and(|n| {
                    occurs(n, goal_normal) || copied.iter().any(|&l| occurs(n, &type_terms[l]))
                })
        });
        if let Some((_, (other, _))) = other {
            advised = true;
            let other = pretty::term_for_message_in(&g, cx.e, &names, &other.term);
            let this = pretty::term_for_message_in(&g, cx.e, &names, &s.term);
            warning = warning.with_note(format!(
                "a `match` on several expressions looks for all of them before deciding any, \
                 and this one found `{other}`. If `{this}` only appears once `{other}` is \
                 decided (the program tests it in an arm of its `match` or `let … else` on \
                 `{other}`), nest the two: `match` on `{other}` alone, and on `{this}` inside \
                 its arm. Or leave the splitting to `cases`, which takes the decisions in \
                 the program's order"
            ));
        }
        if !advised {
            warning = warning.with_kind(stitchwort_syntax::Kind::MatchNotFound);
        }
        out.push((i, warning));
    }
    Ok(Some(out))
}

/// The most premises of a goal [`in_field_note`] looks at.
const FIELD_NOTE_PREMISES: usize = 8;

/// For a search that found nothing: if the expression (`normal`, computed;
/// `shown` as printed) is in the type of a field of a record hypothesis,
/// says which, and to bind the field with a `let` before the `match`. A
/// hypothesis `held: Holds x` shows only the record's parameters, so what
/// its fields state (`none: half x = None`) is in no type the search reads
/// until the field has a name of its own (SW-8035). Looked for in the
/// hypotheses in scope, latest first, and then in the goal's premises still
/// to be introduced, outermost first. `None` where no field holds it, and
/// for a record whose fields can't be taken out (a proposition's).
fn in_field_note(
    cx: &Ctx,
    s: &Scrut,
    normal: Option<&Term>,
    shown: &str,
    goal: &Value,
) -> Option<String> {
    use stitchwort_core::value::{apply, apply_icit, eval, force};
    let g = cx.g();
    let base = cx.level();
    let computed_cell: std::cell::Cell<Option<Term>> = std::cell::Cell::new(None);
    // The first field of `h`, of type `ty`, whose type holds the
    // expression; types are read with `depth` variables in scope.
    let field = |h: &Value, ty: &Value, depth: usize| -> Result<Option<String>> {
        let Value::Data(d, params) = force(&g, ty.clone())? else {
            return Ok(None);
        };
        let Some(record) = cx.e.tables.records.get(&d) else {
            return Ok(None);
        };
        let computed = &computed_cell;
        let data = g.data(d);
        // Not computed for the search where nothing it reads could hold
        // the expression ([`cannot_occur`]).
        let computed = match (normal, computed.take()) {
            (Some(normal), _) => normal.clone(),
            (None, Some(computed)) => computed,
            (None, None) => quote_internal(&g, base, &cx.eval(&s.term)?)?,
        };
        let needle = computed.shift(&g, depth - base, 0)?;
        computed_cell.set(Some(computed));
        let mut env: Vec<Value> = params.iter().cloned().collect();
        for (i, (name, field_ty)) in data.ctors()[0].fields.iter().enumerate() {
            let ty = eval(&g, &env, field_ty)?;
            if occurs(&needle, &quote_internal(&g, depth, &ty)?) {
                return Ok(Some(name.to_string()));
            }
            // A field with no projection of its own (a proof's, which
            // nothing computes with) has no value to read later types at.
            let Some(projection) = record.projections.get(i).copied().flatten() else {
                return Ok(None);
            };
            let mut value = eval(&g, &[], &Term::Def(projection))?;
            for p in params.iter() {
                value = apply_icit(&g, value, p.clone(), stitchwort_core::Icit::Implicit)?;
            }
            env.push(apply(&g, value, h.clone())?);
        }
        Ok(None)
    };
    let find = || -> Result<Option<String>> {
        for l in (0..base).rev() {
            let Some(name) = cx.name_of_level(l) else {
                continue;
            };
            if let Some(field) = field(&cx.env[l], &cx.types[l], base)? {
                return Ok(Some(format!(
                    "`{shown}` is in the field `{field}` of `{name}`, whose type shows only the \
                     record's parameters: bind the field before the `match`, `let {field} := \
                     {name}.{field}`, and the `match` finds it there"
                )));
            }
        }
        let mut rest = goal.clone();
        for depth in base..base + FIELD_NOTE_PREMISES {
            let Value::Pi(name, _, dom, cod, _) = force(&g, rest)? else {
                break;
            };
            // Only read back for the occurrence test, which no proof mark
            // changes.
            let h = Value::var_unmarked(depth);
            if let Some(field) = field(&h, &dom, depth + 1)? {
                // A premise written `A → B` has no name to use.
                let name = match &*name {
                    "" | "_" => "h",
                    name => name,
                };
                return Ok(Some(format!(
                    "`{shown}` is in the field `{field}` of a hypothesis still to be \
                     introduced, whose type shows only the record's parameters: introduce it \
                     and bind the field before the `match`, `{name} => let {field} := \
                     {name}.{field}`, and the `match` finds it there"
                )));
            }
            rest = cod.apply(&g, h)?;
        }
        Ok(None)
    };
    crate::check::within_read_work(&g, find).ok()??
}

/// Whether `goal` has a lambda whose body applies the head function of the
/// searched `expr`: the only place an eta-expanded form of the expression
/// (`y => f x y` for `f x`) could be hiding. A lambda that never mentions
/// that function (the predicate of an `∃`, say) can't be why the search
/// failed.
fn lambda_applies_head(goal: &Term, expr: &Term) -> bool {
    let Term::Def(id) = expr.spine().0 else {
        return false;
    };
    goal.subterms().any(|(t, _)| {
        matches!(t.strip_loc(), Term::Lam(..))
            && t.subterms().any(|(u, _)| {
                matches!(u.strip_loc(), Term::App(..))
                    && matches!(u.spine().0, Term::Def(other) if other == id)
            })
    })
}

/// For a search that found nothing in `goal_shown`, a printed goal: when it
/// holds a lifted `match` stuck on its test (`(match t with …)`), says that
/// the arms are out of the search's reach. The helper is a definition, so
/// only its test and the values it is passed are in the goal: a term written
/// in an arm (an inner `if`), or one an earlier `rewrite` would have changed
/// there, is in neither (SW-7025). A `(match …)` printed without its test is
/// one that doesn't compute for another reason, with its own note.
pub(crate) fn unsplit_match_note(goal_shown: &str) -> Option<&'static str> {
    let at = goal_shown.find("(match ")?;
    (!goal_shown[at..].starts_with("(match …)") && goal_shown[at..].contains(" with …)")).then_some(
        "the goal holds a `(match … with …)` whose test isn't known, so it hasn't computed to \
         one arm: the search looks at its test and the values it is passed, never inside its \
         arms, and an earlier `rewrite` doesn't change the arms either; `match` on its test \
         first, and look for the term in the arm",
    )
}

/// A `match` whose goal held an unknown applied to a variable one of its
/// scrutinees uses, which wasn't found in the goal ([`goal_unknowns`]). If
/// its arms solve one of those unknowns, an arm chose the goal: in
/// `List.countNone xs _ (x m => match 10 ≤ x with …)` the goal is
/// `?p x = False`, and the first arm's `byComputing` makes `?p x` be
/// `False`, a predicate nobody wrote (SW-5233).
struct ChosenGoal {
    /// Each unknown, applied as the goal applies it.
    applied: Vec<(usize, Term)>,
    at: stitchwort_syntax::Span,
    shown: String,
    goal_shown: String,
    base: usize,
}

impl ChosenGoal {
    /// Adds the warning, once however often the `match` is elaborated, if
    /// the arms solved one of the unknowns.
    fn warn_if_solved(&self, cx: &mut Ctx) -> Result<()> {
        let g = cx.g();
        let Some((_, applied)) = (self.applied.iter()).find(|(m, _)| g.meta_solution(*m).is_some())
        else {
            return Ok(());
        };
        // The arms ran under the scrutinees' own variables, which may still
        // be bound: the unknown, as the goal applied it, is read under them.
        let level = cx.level();
        let Some(by) = level.checked_sub(self.base) else {
            return Ok(());
        };
        let Ok(applied) = applied.shift(&g, by, 0) else {
            return Ok(());
        };
        let Ok(value) = cx.eval(&applied) else {
            return Ok(());
        };
        let Ok(chosen) = quote_internal(&g, level, &value) else {
            return Ok(());
        };
        let names = cx.shown_names(false);
        let show = |t: &Term| pretty::term_for_message_in(&g, cx.e, &names, t);
        let warning = Diagnostic::warning(
            "W-MATCH-NOT-FOUND",
            "this `match`'s goal wasn't known yet when it was checked, so an arm chose it",
        )
        .with_label(self.at, format!("looked for `{}`", self.shown))
        .with_note(format!(
            "the goal was `{}`; an arm made `{}` be `{}`",
            self.goal_shown,
            show(&applied),
            show(&chosen)
        ))
        .with_generic_note(
            "a `match` in a lambda passed to a lemma sees only as much of the goal as the \
             lemma's other arguments fix: write out the argument left to be inferred (the \
             predicate, say), or move the `match` into a lemma of its own",
        );
        let mut warnings = cx.e.attempt.lambda_warnings.borrow_mut();
        if !(warnings.iter())
            .any(|w| w.code == warning.code && w.labels.first().map(|l| l.span) == Some(self.at))
        {
            warnings.push(warning);
        }
        Ok(())
    }
}

/// [`ChosenGoal`] for a `match` in a proof (a proposition goal) whose goal
/// holds an unknown applied to a variable that a scrutinee not found in the
/// goal uses: the case [`not_found`] passes over, since the unknown might
/// still be filled in with the expression. `None` otherwise.
#[allow(clippy::too_many_arguments)]
fn goal_unknowns(
    cx: &Ctx,
    exprs: &[Scrut],
    normals: &[Option<Term>],
    unread: &[bool],
    copied: &[usize],
    type_terms: &[Term],
    goal: &Value,
    goal_term: &Term,
    base: usize,
) -> Result<Option<ChosenGoal>> {
    if !goal_term
        .subterms()
        .any(|(t, _)| matches!(t, Term::Meta(_)))
    {
        return Ok(None);
    }
    let g = cx.g();
    // Each unknown a call's argument stands for (not an instance), with the
    // levels of the variables it is applied to beyond those in scope where
    // it was made: `x` in `?p x`, the lambda's own variable. Under a binder
    // in the goal its arguments aren't the `match`'s variables.
    let store = cx.metas();
    let mut applied: Vec<(usize, &Term, Vec<usize>)> = Vec::new();
    for (t, under) in goal_term.subterms() {
        if under != 0 || !matches!(t.strip_loc(), Term::App(..)) {
            continue;
        }
        let (head, args) = t.spine();
        if let Term::Meta(m) = head
            && g.meta_solution(*m).is_none()
            && store.meta_instance(*m).is_none()
            && let Some(context) = store.meta_context(*m)
            && !applied.iter().any(|(n, ..)| n == m)
        {
            let levels = (args.iter().skip(context))
                .filter_map(|a| match a.strip_loc() {
                    Term::Var(ix) => base.checked_sub(1 + ix),
                    _ => None,
                })
                .collect::<Vec<_>>();
            if !levels.is_empty() {
                applied.push((*m, t, levels));
            }
        }
    }
    if applied.is_empty() || !crate::patlet::proposition(cx, goal)? {
        return Ok(None);
    }
    for ((s, normal), &unread) in exprs.iter().zip(normals).zip(unread) {
        // Without a normal form, it was seen not to occur anywhere
        // without computing it ([`normals`]): as written, it uses the
        // same variables.
        let term = normal.as_ref().unwrap_or(&s.term);
        let found = |t: &Term| normal.as_ref().is_some_and(|n| occurs(n, t));
        if unread
            || matches!(term.strip_loc(), Term::Var(_))
            || copied.iter().any(|&l| found(&type_terms[l]))
            || found(goal_term)
        {
            continue;
        }
        let uses = free_levels(term, base);
        let applied: Vec<(usize, Term)> = (applied.iter())
            .filter(|(_, _, levels)| levels.iter().any(|l| uses.contains(l)))
            .map(|&(m, t, _)| (m, t.clone()))
            .collect();
        if applied.is_empty() {
            continue;
        }
        let names = cx.shown_names(false);
        let show = |t: &Term| pretty::term_for_message_in(&g, cx.e, &names, t);
        return Ok(Some(ChosenGoal {
            applied,
            at: s.span,
            shown: show(term),
            goal_shown: show(goal_term),
            base,
        }));
    }
    Ok(None)
}

fn scrutinee_name(_: &Scrut) -> Name {
    "s".into()
}

/// Checks the helper's type before its alternatives (§4.4, rule 3): a
/// motive is never accepted just because each alternative happened to
/// check. Whether it is left for when the helper is lifted
/// ([`check_motive_when_lifted`]): the type can't be built yet because the
/// expected type holds an unknown that isn't the queue's, which the
/// alternatives may solve ([`blocker`]), or a `let` in scope holds an auto
/// argument not proved yet. Nothing the occurrence test reads is unknown
/// here: it waited for it (asserted), but for a look at what the
/// alternatives say, which is undone ([`WaitingMatch::ask_alternatives`]).
///
/// A motive that is the goal itself ([`Bound::as_given`]) is read back
/// folded, as the helper's type will hold it ([`lift::draft_with`]): its
/// unfolded form is a type too (computing keeps types), and can be far
/// larger to build and check. `Float.ofIntMonotone`'s `match lt: Int.less i
/// j`, whose goal compares two `Float.ofInt`s, read back 448,201 nodes and
/// checked them for 7.6 M steps (SW-4600).
fn check_motive(
    cx: &Ctx,
    base: usize,
    bound: &Bound,
    span: stitchwort_syntax::Span,
) -> Result<bool> {
    let motive = &bound.motive;
    let goal = match bound.as_given {
        true => cx.quote_folded(motive)?,
        false => cx.quote_or_written(motive)?,
    };
    let draft = motive_draft(cx, base, &bound.extra, goal, span);
    match cx.e.lifted_type(&draft) {
        Ok(ty) => motive_holds(cx.e, &ty, span).map(|()| false),
        Err(d) if crate::undo::fatal(&d) => Err(d),
        Err(d) if d.kind.is_unfinished() && cx.e.decl.last_check.stops(span) => Err(d),
        Err(d) => {
            if crate::trace::match_on() {
                crate::trace::match_line(&format!(
                    "motive can't be built yet, checked when lifted: {}",
                    d.message
                ));
            }
            debug_assert!(
                cx.e.decl.last_check.is_asking() || unknown_left_for_lifting(cx, &draft)?,
                "a generalised `match` met an unknown it should have waited for (D2090)"
            );
            crate::queue::note_motive_later(cx.e);
            Ok(true)
        }
    }
}

/// The draft of a generalised `match`'s helper that uses every variable
/// the `match` added, with motive `goal`: its type is the whole motive (the
/// body is only looked at for the variables it mentions).
fn motive_draft(
    cx: &Ctx,
    base: usize,
    extra: &[Term],
    goal: Term,
    span: stitchwort_syntax::Span,
) -> Draft {
    Draft {
        meta: usize::MAX,
        span,
        env: cx.env.clone(),
        types: cx.types.clone(),
        names: cx.names.clone(),
        base,
        extra: extra.to_vec(),
        body: uses_all(base, cx.level()),
        goal,
        kinds: cx.kinds.clone(),
        lets: cx.lets.clone(),
        order: cx.order.clone(),
        local: None,
        in_body: false,
        update: None,
        motive_later: false,
        columns: None,
        unfolding: None,
        proof: false,
        in_scope: Vec::new(),
        decision: false,
    }
}

/// Whether the motive of a generalisation as written (`as_written`) checks
/// now, as the helper's type will hold it: read back folded, as
/// [`lift::draft_with`] reads it. `false` if it is ill-formed, or can't be
/// built yet (an unknown is left for lifting): either way the caller falls
/// back to the usual motive, which [`check_motive`] then checks as before.
/// An error only where the body is checked with its `match`es finished first
/// ([`crate::last_check`]).
fn motive_checks_now(
    cx: &Ctx,
    base: usize,
    extra: &[Term],
    motive: &Value,
    span: stitchwort_syntax::Span,
) -> Result<bool> {
    let g = cx.g();
    let written = case_phase(&g, "motive: write", || {
        let draft = motive_draft(cx, base, extra, cx.quote_folded(motive)?, span);
        Result::Ok(cx.e.lifted_type(&draft))
    })?;
    let ty = match written {
        Ok(ty) => ty,
        Err(d) if crate::undo::fatal(&d) => return Err(d),
        Err(d) if d.kind.is_unfinished() && cx.e.decl.last_check.stops(span) => {
            return Err(d);
        }
        Err(d) => {
            if crate::trace::match_on() {
                crate::trace::match_line(&format!("motive can't be built: {}", d.message));
            }
            return Ok(false);
        }
    };
    match case_phase(&g, "motive: check", || motive_holds(cx.e, &ty, span)) {
        Ok(()) => Ok(true),
        Err(d) if crate::undo::fatal(&d) => Err(d),
        Err(_) => Ok(false),
    }
}

/// The body of a helper that uses every variable from `base` to `depth`:
/// its type is then the whole motive (the body is only looked at for the
/// variables it mentions).
fn uses_all(base: usize, depth: usize) -> Term {
    let mut uses = Term::Refl;
    for level in base..depth {
        uses = Term::app(uses, Term::Var(depth - 1 - level));
    }
    uses
}

/// Whether what [`check_motive`] couldn't build the helper's type from is
/// what it leaves for lifting: no variable's type holds an unsolved
/// unknown that isn't frozen ([`blocker`] waited for those), and the
/// expected type or a `let`'s value does, frozen or not (an auto argument
/// the obligations will prove, which the occurrence test doesn't read, or a
/// `match` not yet lifted).
fn unknown_left_for_lifting(cx: &Ctx, draft: &Draft) -> Result<bool> {
    let g = cx.g();
    let depth = draft.env.len();
    let unsolved = |m: usize| g.meta_solution(m).is_none() && !cx.metas().meta_frozen(m);
    for ty in &draft.types {
        if first_meta(&quote_unfolded(&g, depth, ty)?, &unsolved).is_some() {
            return Ok(false);
        }
    }
    // A frozen unknown counts here: an inner `match` in the goal that has no
    // definition to lift into yet (`Map.insertNewEq`'s motive holds the
    // `match` of its `p`) makes the helper's type unbuildable too, and the
    // motive is checked when that `match` is lifted.
    let pending = |m: usize| g.meta_solution(m).is_none();
    let goal = cx.e.zonk_keeping(&draft.goal, depth, &|_| true)?;
    if first_meta(&goal, &pending).is_some() {
        return Ok(true);
    }
    for (l, def) in draft.lets.iter().enumerate() {
        if let Some(def) = def {
            let value = cx.e.zonk_keeping(&def.value, l, &|_| true)?;
            if first_meta(&value, &pending).is_some() {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// The motive check left for when the `match` of `d` is lifted
/// ([`Draft::motive_later`]): its type with every variable the `match`
/// added, now that what its alternatives worked out is known.
pub(crate) fn check_motive_when_lifted(e: &crate::Elaborator, d: &Draft) -> Result<()> {
    let draft = Draft {
        meta: usize::MAX,
        span: d.span,
        env: d.env.clone(),
        types: d.types.clone(),
        names: d.names.clone(),
        base: d.base,
        extra: d.extra.clone(),
        body: uses_all(d.base, d.env.len()),
        goal: d.goal.clone(),
        kinds: d.kinds.clone(),
        lets: d.lets.clone(),
        order: d.order.clone(),
        local: None,
        in_body: false,
        update: None,
        motive_later: false,
        columns: None,
        unfolding: None,
        proof: false,
        in_scope: Vec::new(),
        decision: false,
    };
    let ty = (e.lifted_type(&draft)).map_err(|error| lift::needed_by(error, d.span))?;
    match motive_holds(e, &ty, d.span) {
        Err(error) if !crate::undo::fatal(&error) => {
            e.decl.last_check.note_refused(d.span);
            match argument_note_when_lifted(e, d)? {
                Some(note) => Err(error.with_note(note)),
                None => Err(error),
            }
        }
        result => result,
    }
}

/// The note [`ill_typed_place`] gives, for a motive that was checked when
/// its `match` was lifted: an argument in the goal or a copy's type that
/// the generalisation leaves as it is while changing the type its place
/// expects, when it is data. What is generalised is what mentions a
/// variable the `match` added (level `base` or above). Proofs aren't
/// taken out here (too late to rebind), so only data is named.
fn argument_note_when_lifted(e: &crate::Elaborator, d: &Draft) -> Result<Option<String>> {
    // `ty` is the type the argument's place expects now that the scrutinee
    // is a variable (the goal read back is the generalised one), not the
    // argument's own type.
    let note = |found: IllTypedArgument| match found {
        IllTypedArgument::Data {
            argument,
            function,
            ty,
        } => Some(format!(
            "`{argument}`, an argument of `{function}`, is data, and the generalisation \
             changes the type its place expects to `{ty}`, but data isn't taken out as a \
             variable: what the arms prove would no longer be about it. Match on both in a \
             helper that takes each as a parameter, or state the lemma with it as one"
        )),
        IllTypedArgument::Proof { .. } => None,
    };
    let at = |depth: usize| {
        Ctx::from_parts(
            e,
            d.env[..depth].to_vec(),
            d.types[..depth].to_vec(),
            d.names[..depth].to_vec(),
            d.span,
        )
    };
    // Each added variable's type, in the context before it.
    for l in d.base..d.env.len() {
        let cx = at(l);
        let ty = cx.quote_or_written(&d.types[l])?;
        let changes = |a: &Term| free_levels(a, l).iter().any(|&x| x >= d.base);
        if let Some(n) = ill_typed_argument(&cx, [&ty], &changes, false)?.and_then(note) {
            return Ok(Some(n));
        }
    }
    let depth = d.env.len();
    let cx = at(depth);
    let changes = |a: &Term| free_levels(a, depth).iter().any(|&l| l >= d.base);
    Ok(ill_typed_argument(&cx, [&d.goal], &changes, false)?.and_then(note))
}

/// Checks `ty`, a generalised `match`'s helper's type with every variable it
/// added: [`check_motive`]'s error if it is ill-formed.
///
/// Checked with calls glued, the elaborator's default: the check only
/// accepts or rejects, and unglued, evaluating a variable's type
/// such as `Graph.Reachable (Graph.fromNeighbours next (0 ..< 10000)) [0]
/// value` builds the graph (97 M steps, SW-6127).
fn motive_holds(e: &crate::Elaborator, ty: &Term, span: stitchwort_syntax::Span) -> Result<()> {
    let g = &e.ev();
    let mut kcx = kernel::Ctx::new(g, span);
    match kernel::check_type(&mut kcx, ty) {
        Ok(_) => {
            if crate::trace::match_on() {
                crate::trace::match_line("motive accepted: the helper's type is well-formed");
            }
            Ok(())
        }
        Err(d) if crate::undo::fatal(&d) => Err(d),
        Err(d) => {
            if crate::trace::match_on() {
                crate::trace::match_line(&format!(
                    "motive ill-formed: {}{}",
                    d.message,
                    d.labels
                        .first()
                        .map_or(String::new(), |l| format!(" ({})", l.message))
                ));
            }
            let error = motive_error(
                span,
                "generalising this `match`'s scrutinee makes its type ill-formed",
            )
            .with_note(format!(
                "checking the type it would have: {}",
                // The label is where the kernel says what it expected and
                // what it found.
                d.labels.first().map_or(d.message.clone(), |l| format!(
                    "{} ({})",
                    d.message, l.message
                ))
            ));
            let error = match crate::equation_notes::branch_note(e, &[ty]) {
                Some(note) => error.with_note(note),
                None => error,
            };
            Err(match crate::equation_notes::induct_note(e, ty) {
                Some(note) => error.with_note(note),
                None => error,
            })
        }
    }
}

/// The free variables of `term` (in `depth` variables), by level.
pub(crate) fn free_levels(term: &Term, depth: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for (t, under) in term.subterms() {
        if let Term::Var(ix) | Term::Case(ix, ..) | Term::NumCase(ix, ..) = t
            && *ix >= under
        {
            out.push(depth - 1 - (ix - under));
        }
    }
    out
}

/// [`free_levels`] of `term`, solved as far as it is, but for the variables that
/// only the open goals in it are given.
fn free_levels_outside_goals(cx: &Ctx, term: &Term, depth: usize) -> Vec<usize> {
    let solved = cx.e.zonk_keeping(term, depth, &|_| true);
    let term = solved.as_ref().unwrap_or(term);
    let mut all = free_levels(term, depth);
    for (t, under) in term.subterms() {
        let Term::App(function, given, _) = t else {
            continue;
        };
        let mut head = function.strip_loc();
        while let Term::App(function, ..) = head {
            head = function.strip_loc();
        }
        if matches!(head, Term::Meta(m) if cx.e.is_goal(*m)) {
            for level in free_levels(given, depth + under) {
                if let Some(at) = all.iter().position(|l| *l == level) {
                    all.swap_remove(at);
                }
            }
        }
    }
    all
}

/// Whether `needle` (a term in some context) occurs in `hay` (in the same
/// context), by the occurrence test.
pub(crate) fn occurs(needle: &Term, hay: &Term) -> bool {
    hay.subterms()
        .any(|(t, under)| same_shifted(needle, t, under, 0))
}

fn any_occurs(needles: &[Option<&Term>], hay: &Term) -> bool {
    needles.iter().flatten().any(|n| occurs(n, hay))
}

/// The occurrence test (§4.4): the same term, looking through source
/// locations and binder names only. No definitions are unfolded and no
/// metavariable is solved; an unsolved metavariable is only the same as
/// itself, applied to the same arguments.
pub(crate) fn same(a: &Term, b: &Term) -> bool {
    same_shifted(a, b, 0, 0)
}

/// [`same`]`(&a.shift(by, 0), b)`, without making the shifted copy of `a`
/// (`cutoff` counts the binders of `a` passed so far).
pub(crate) fn same_shifted(a: &Term, b: &Term, by: usize, cutoff: usize) -> bool {
    same_in(None, a, b, by, cutoff)
}

/// [`same_shifted`] up to proofs, as the kernel compares (rule I,
/// docs/core.md "Proof irrelevance"): below a head that already matched,
/// two arguments at a proof position are taken as the same without being
/// looked at. The proof positions a term shows are a constructor's proof
/// fields, a data type's proof parameters and a definition's parameters
/// whose type is a proposition (the marks on its type's binders, which
/// the kernel derived). Nothing is skipped at the root: a needle that is a
/// proof would otherwise match every proof
/// (docs/proposals/full-proof-irrelevance-audit.md, finding E). Nor is an
/// argument that mentions an unknown, which unification may still have to
/// solve.
///
/// For comparisons where the head fixes the types of the arguments
/// compared: `rewrite`'s searches, which match a pattern against a
/// candidate, and `unify::refold`, whose `let` forms are only those
/// `unify::worth_folding` keeps.
pub(crate) fn same_shifted_but_proofs(
    g: &Ev,
    a: &Term,
    b: &Term,
    by: usize,
    cutoff: usize,
) -> bool {
    same_in(Some(g), a, b, by, cutoff)
}

/// Whether two arguments at a proof position may be taken as the same
/// without being compared ([`same_shifted_but_proofs`]).
fn proofs_skipped(g: Option<&Ev>, x: &Term, y: &Term) -> bool {
    let unknown = |t: &Term| t.subterms().any(|(t, _)| matches!(t, Term::Meta(_)));
    g.is_some() && !unknown(x) && !unknown(y)
}

/// Whether parameter `k` of definition `def` is a proof: the mark on the
/// `k`th binder of its type, as far as the type is written as function
/// types.
pub(crate) fn proof_parameter(def: &stitchwort_core::globals::Def, k: usize) -> bool {
    let mut ty = def.ty().strip_loc();
    for _ in 0..k {
        match ty {
            Term::Pi(_, _, _, cod, _) => ty = cod.strip_loc(),
            _ => return false,
        }
    }
    matches!(ty, Term::Pi(_, _, _, _, mark) if mark.is_proof())
}

/// [`same_shifted`], or with `g` [`same_shifted_but_proofs`]. A work list of
/// the pairs still to compare, not recursion: a goal read back unfolded can
/// nest a thousand levels deep (`1000 * c` is a sum of a thousand), past
/// the playground's stack (SW-6774). Each pair is `a`'s part, `b`'s part,
/// and the binders of `a` passed.
///
/// Most comparisons (`unify::refold` tries every `let` form at every
/// sub-term) fail at the outermost node, so that is compared first,
/// without allocating; and whether a pair at a proof position may be
/// skipped, which scans both for unknowns, is decided only when the pair
/// is reached, so a comparison that fails earlier never scans. The answer
/// is the same: it's whether every pair reached is the same, and which
/// pairs are reached doesn't depend on the order they're compared in.
fn same_in(g: Option<&Ev>, a: &Term, b: &Term, by: usize, cutoff: usize) -> bool {
    use Term::*;
    if Shape::of(a) != Shape::of(b) {
        return false;
    }
    // Each pair also says whether it's at a proof position, where it may be
    // skipped ([`proofs_skipped`]).
    let mut pending: Vec<(&Term, &Term, usize, bool)> = vec![(a, b, cutoff, false)];
    while let Some((a, b, cutoff, proof)) = pending.pop() {
        if proof && proofs_skipped(g, a, b) {
            continue;
        }
        let same = match (a.strip_loc(), b.strip_loc()) {
            (Var(x), Var(y)) => (if *x >= cutoff { x + by } else { *x }) == *y,
            (Def(x), Def(y)) => x == y,
            (Nat(x), Nat(y)) => x == y,
            (Chars(x), Chars(y)) => x.as_slice() == y.as_slice(),
            (Sort(x), Sort(y)) => x == y,
            (Refl, Refl) => true,
            (Meta(x), Meta(y)) => x == y,
            (Data(d, xs), Data(e, ys)) => {
                d == e
                    && push_args(g, &mut pending, xs, ys, cutoff, &|k| {
                        g.is_some_and(|g| proof_param(g, *d, k))
                    })
            }
            (Ctor(d, c, xs), Ctor(e, k, ys)) => {
                d == e
                    && c == k
                    && push_args(g, &mut pending, xs, ys, cutoff, &|i| {
                        g.is_some_and(|g| proof_field(g, *d, *c, i))
                    })
            }
            (Pi(_, i, a1, b1, _), Pi(_, j, a2, b2, _)) => {
                pending.push((b1, b2, cutoff + 1, false));
                pending.push((a1, a2, cutoff, false));
                i == j
            }
            (Lam(_, i, b1, _), Lam(_, j, b2, _)) => {
                pending.push((b1, b2, cutoff + 1, false));
                i == j
            }
            // Whole spines at once, so that an argument's position under a
            // definition is known: its parameters whose type is a
            // proposition are proof positions.
            (App(..), App(..)) if g.is_some() => {
                let (h1, xs) = spine(a);
                let (h2, ys) = spine(b);
                let def = match h1 {
                    Term::Def(f) => g.and_then(|g| g.env.get_def(*f)),
                    _ => None,
                };
                let fits =
                    xs.len() == ys.len() && xs.iter().zip(&ys).all(|((_, i), (_, j))| i == j);
                if fits {
                    for (k, ((x, _), (y, _))) in xs.iter().zip(&ys).enumerate().rev() {
                        let proof = def.is_some_and(|d| proof_parameter(d, k));
                        pending.push((x, y, cutoff, proof));
                    }
                    pending.push((h1, h2, cutoff, false));
                }
                fits
            }
            (App(f1, a1, i), App(f2, a2, j)) => {
                pending.push((a1, a2, cutoff, false));
                pending.push((f1, f2, cutoff, false));
                i == j
            }
            (Ann(e1, t1), Ann(e2, t2)) => {
                pending.push((t1, t2, cutoff, false));
                pending.push((e1, e2, cutoff, false));
                true
            }
            (Eq(t1, a1, b1), Eq(t2, a2, b2)) => {
                pending.push((b1, b2, cutoff, false));
                pending.push((a1, a2, cutoff, false));
                match (t1, t2) {
                    (Some(t1), Some(t2)) => {
                        pending.push((t1, t2, cutoff, false));
                        true
                    }
                    (None, None) => true,
                    _ => false,
                }
            }
            (J(m1, b1, p1, _), J(m2, b2, p2, _)) => {
                pending.push((p1, p2, cutoff, false));
                pending.push((b1, b2, cutoff, false));
                pending.push((m1, m2, cutoff, false));
                true
            }
            (Proj(d1, i1, t1), Proj(d2, i2, t2)) => {
                pending.push((t1, t2, cutoff, false));
                d1 == d2 && i1 == i2
            }
            (Let(_, t1, v1, b1, _, _), Let(_, t2, v2, b2, _, _)) => {
                pending.push((b1, b2, cutoff + 1, false));
                pending.push((v1, v2, cutoff, false));
                pending.push((t1, t2, cutoff, false));
                true
            }
            (Quot(f1, xs, _, _), Quot(f2, ys, _, _)) => {
                f1 == f2 && push_args(g, &mut pending, xs, ys, cutoff, &|_| false)
            }
            // As in `same`.
            (
                Var(_) | Def(_) | Data(..) | Ctor(..) | Nat(_) | Chars(_) | Sort(_) | Pi(..)
                | Lam(..) | App(..) | Ann(..) | Let(..) | Case(..) | NumCase(..) | Eq(..) | Refl
                | J(..) | Proj(..) | Quot(..) | Loc(..) | Meta(_),
                _,
            ) => false,
        };
        if !same {
            return false;
        }
    }
    true
}

/// The outermost node of a term as [`same_in`] compares it, through
/// locations: two terms of different shapes are never the same, in either
/// comparison. Each arm of `same_in` needs the same variant, equal
/// definitions, data types, constructors, fields and quotient forms, as
/// many arguments, and for an application the same head (a variable's is
/// left out: it's compared shifted) and as many arguments, which the
/// application arms compare whether whole spines or one node at a time;
/// `match`es are never the same as anything ([`Shape::Never`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Shape {
    Def(DefId),
    Data(DataId, usize),
    Ctor(DataId, usize, usize),
    Proj(DataId, usize),
    Quot(stitchwort_core::term::QuotForm, usize),
    Meta(usize),
    /// An application: its head's shape, and how many arguments.
    App(AppHead, usize),
    /// A `match`, the same as nothing, not even another of this shape.
    Never,
    /// Any other node: its variant.
    Other(std::mem::Discriminant<Term>),
}

/// An application's head, in [`Shape::App`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum AppHead {
    Def(DefId),
    Proj(DataId, usize),
    Other(std::mem::Discriminant<Term>),
}

impl Shape {
    pub(crate) fn of(t: &Term) -> Shape {
        match t.strip_loc() {
            Term::Def(f) => Shape::Def(*f),
            Term::Data(d, xs) => Shape::Data(*d, xs.len()),
            Term::Ctor(d, c, xs) => Shape::Ctor(*d, *c, xs.len()),
            Term::Proj(d, i, _) => Shape::Proj(*d, *i),
            Term::Quot(f, xs, _, _) => Shape::Quot(*f, xs.len()),
            Term::Meta(m) => Shape::Meta(*m),
            Term::Case(..) | Term::NumCase(..) => Shape::Never,
            Term::App(..) => {
                let mut head = t.strip_loc();
                let mut n = 0;
                while let Term::App(f, _, _) = head {
                    n += 1;
                    head = f.strip_loc();
                }
                let head = match head {
                    Term::Def(f) => AppHead::Def(*f),
                    Term::Proj(d, i, _) => AppHead::Proj(*d, *i),
                    h => AppHead::Other(std::mem::discriminant(h)),
                };
                Shape::App(head, n)
            }
            t => Shape::Other(std::mem::discriminant(t)),
        }
    }
}

/// Queues the pairs of arguments `xs` and `ys` for [`same_in`], first
/// argument on top, marking those at a proof position (`proof`), which
/// may be skipped; `false` if there are not as many of each.
fn push_args<'t>(
    g: Option<&Ev>,
    pending: &mut Vec<(&'t Term, &'t Term, usize, bool)>,
    xs: &'t [Rc<Term>],
    ys: &'t [Rc<Term>],
    cutoff: usize,
    proof: &dyn Fn(usize) -> bool,
) -> bool {
    if xs.len() != ys.len() {
        return false;
    }
    for (k, (x, y)) in xs.iter().zip(ys).enumerate().rev() {
        pending.push((x, y, cutoff, g.is_some() && proof(k)));
    }
    true
}

/// An application's head and its arguments, in order, through locations.
pub(crate) fn spine(t: &Term) -> (&Term, Vec<(&Term, stitchwort_core::Icit)>) {
    let mut args = Vec::new();
    let mut head = t.strip_loc();
    while let Term::App(f, x, icit) = head {
        args.push((&**x, *icit));
        head = f.strip_loc();
    }
    args.reverse();
    (head, args)
}

/// The positions of `copied` (levels, in increasing order) in an order where
/// each comes after the others its type mentions: the order of the levels,
/// but for a type that mentions a variable bound after it (a split's
/// equation names the fields bound after it), which waits for that one's
/// copy. Its copy would otherwise mention the variable itself, not its
/// copy, and be ill-typed. `mentions(i)` is the levels free in the type of
/// copy `i`.
fn dependency_order(copied: &[usize], mentions: impl Fn(usize) -> Vec<usize>) -> Vec<usize> {
    let mut left: Vec<usize> = (0..copied.len()).collect();
    let mut order = Vec::with_capacity(copied.len());
    while !left.is_empty() {
        let ready = left
            .iter()
            .position(|&i| {
                mentions(i)
                    .iter()
                    .all(|f| *f == copied[i] || left.iter().all(|&j| copied[j] != *f))
            })
            // A cycle can't be ordered: the levels' order, as before.
            .unwrap_or(0);
        order.push(left.remove(ready));
    }
    order
}

/// The name of a proof taken out of a `match`'s goal ([`proofs_to_take`]).
/// No source can name it.
const TAKEN: &str = "%proof";

/// A proof taken out of a generalised `match`'s goal, recorded so that a
/// goal shown at an arm writes it as it was written (`h n`) rather than by
/// the compiler-made name of the variable standing for it (`proof`):
/// display only (SW-6899).
pub(crate) struct TakenProof {
    /// The level of the variable standing for the proof.
    pub(crate) level: usize,
    /// The proof where it was written, in the context of the variables
    /// before the `match`'s scrutinees.
    pub(crate) term: Term,
    /// How many variables are in scope there.
    pub(crate) vars: usize,
}

/// A proof written in a generalised `match`'s goal, or in a copied
/// variable's type, that the generalisation would leave at a place whose
/// expected type it changes (`(f n).get (h n)`, generalising `f n`): taken
/// out as a variable of the changed type, which the helper is passed `proof`
/// for. Proofs only: any two proofs of a proposition are the same to the
/// kernel (docs/core.md, rule I), so the goal with the variable is the goal
/// with `proof`, refined (docs/proposals/match-generalise-proofs.md §3).
///
/// A proof that mentions variables the goal binds with `∀` is closed over
/// them: taken out as `p: ∀ (k: Nat) => …`, passed as `k => proof`, and
/// used as `p k` (§2.1).
struct Taken {
    /// The proof where it is written: under `binders`, in the `match`'s
    /// context and theirs.
    at: Term,
    /// The goal's binders it is closed over, outermost first: each `∀`'s
    /// name, icity and domain, the domain in the context of the `match`'s
    /// and the binders before it. Empty when it mentions none, and is then
    /// read in the `match`'s context.
    binders: Vec<(Name, stitchwort_core::Icit, Term)>,
    /// The type of the definition it is an argument of (closed), or of the
    /// constructor it is a field of, as a function of the type's parameters
    /// and the fields.
    head_ty: Term,
    /// The arguments before it, in the same context as `at`.
    before: Vec<Term>,
    /// The definition it is an argument of, when the proof is known by its
    /// place there rather than by its term: a `byComputing` (`Refl`) says
    /// nothing of what it proves, so two of them are the same proof only at
    /// the same position (the same call, with the same arguments before it).
    /// A named `match`'s helper is passed one for its equation, `test =
    /// test`, which generalising `test` makes `test = s`, while a `byComputing`
    /// elsewhere in the goal proves something else (SW-7011).
    by_place: Option<Place>,
    /// How many of `before` are the parameters of the type whose
    /// constructor it is a field of, which the term there doesn't hold.
    params: usize,
}

/// What a proof taken out ([`Taken`]) is an argument or a field of.
#[derive(Clone, Copy, PartialEq)]
enum Place {
    Call(stitchwort_core::DefId),
    Field(stitchwort_core::DataId, usize),
}

impl Taken {
    fn under(&self) -> usize {
        self.binders.len()
    }

    /// Its position among the arguments of the call, or the fields.
    fn position(&self) -> usize {
        self.before.len() - self.params
    }

    /// The arguments of `t` (under `under` binders of a term in the
    /// `match`'s context), if it is a call at this proof's place: of its
    /// definition, with its arguments before it and the proof itself there.
    /// Only for a proof known by its place.
    fn place_in<'t>(
        &self,
        t: &'t Term,
        under: usize,
    ) -> Option<Vec<(&'t Term, stitchwort_core::Icit)>> {
        let args = match self.by_place? {
            Place::Call(head) => {
                if !matches!(t.strip_loc(), Term::App(..)) {
                    return None;
                }
                // The head first, before the arguments are collected.
                let mut f = t.strip_loc();
                while let Term::App(g, ..) = f {
                    f = g.strip_loc();
                }
                if !matches!(f, Term::Def(d) if *d == head) {
                    return None;
                }
                spine(t).1
            }
            Place::Field(d, c) => match t.strip_loc() {
                Term::Ctor(e, k, fields) if (*e, *k) == (d, c) => (fields.iter())
                    .map(|a| (&**a, stitchwort_core::Icit::Explicit))
                    .collect(),
                _ => return None,
            },
        };
        let k = self.position();
        let at = |mine: &Term, theirs: &Term| match self.under() {
            0 => same_shifted(mine, theirs, under, 0),
            n => n == under && same(mine, theirs),
        };
        let here = args.len() > k
            && at(&self.at, args[k].0)
            && (self.before[self.params..].iter().zip(&args))
                .all(|(mine, (theirs, _))| at(mine, theirs));
        here.then_some(args)
    }

    /// What the helper is passed for it: the proof closed over its binders,
    /// in the `match`'s context.
    fn passed(&self) -> Term {
        (self.binders.iter().rev()).fold(self.at.clone(), |body, (x, i, _)| {
            Term::Lam(
                x.clone(),
                *i,
                Rc::new(body),
                stitchwort_core::ProofMark::Unknown,
            )
        })
    }

    /// The proof's variable at its place, `ix` (its index there), applied to
    /// the binders it is closed over.
    fn used(&self, ix: usize) -> Term {
        let n = self.under();
        (self.binders.iter().enumerate()).fold(Term::Var(ix), |f, (j, (_, i, _))| {
            Term::App(Rc::new(f), Rc::new(Term::Var(n - 1 - j)), *i)
        })
    }

    /// The type the proof's place expects once the arguments before it are
    /// generalised, the domain of the head's type at its position, closed
    /// over its binders, also generalised.
    fn expected(&self, g: &Ev, generalise: &Generalise) -> Result<Term> {
        let n = self.under();
        let mut ty = self.head_ty.clone();
        for a in &self.before {
            let Term::Pi(_, _, _, cod, _) = ty.strip_loc() else {
                unreachable!("checked by `proofs_to_take`")
            };
            ty = cod.instantiate(g, &generalise.apply_under(g, a, n)?)?;
        }
        let mut ty = match ty.strip_loc() {
            Term::Pi(_, _, dom, _, _) => (**dom).clone(),
            _ => unreachable!("checked by `proofs_to_take`"),
        };
        for (j, (x, i, dom)) in self.binders.iter().enumerate().rev() {
            let dom = generalise.apply_under(g, dom, j)?;
            ty = Term::Pi(
                x.clone(),
                *i,
                Rc::new(dom),
                Rc::new(ty),
                stitchwort_core::ProofMark::Unknown,
            );
        }
        Ok(ty)
    }

    /// Whether `t`, under `under` binders of a term in the `match`'s
    /// context, mentions this proof (one closed over no binders).
    fn in_term(&self, t: &Term, under: usize) -> bool {
        self.binders.is_empty()
            && (t.subterms()).any(|(s, inner)| match self.by_place {
                Some(_) => self.place_in(s, under + inner).is_some(),
                None => same_shifted(&self.at, s, under + inner, 0),
            })
    }
}

/// The binders of a goal a subterm is under, innermost first: each `∀`'s
/// name, icity and domain, `None` for any other binder (a lambda's, a
/// `let`'s, a case's fields).
#[derive(Clone, Default)]
struct GoalBinders<'t>(Option<Rc<(Option<GoalBinder<'t>>, GoalBinders<'t>)>>);

type GoalBinder<'t> = (&'t Name, stitchwort_core::Icit, &'t Term);

impl<'t> GoalBinders<'t> {
    fn with(&self, binder: Option<GoalBinder<'t>>) -> GoalBinders<'t> {
        GoalBinders(Some(Rc::new((binder, self.clone()))))
    }

    /// The `n` innermost, outermost first, if they are all `∀`s.
    fn foralls(&self, n: usize) -> Option<Vec<GoalBinder<'t>>> {
        let mut out = Vec::with_capacity(n);
        let mut node = self;
        for _ in 0..n {
            let (binder, outer) = &**node.0.as_ref()?;
            out.push((*binder)?);
            node = outer;
        }
        out.reverse();
        Some(out)
    }
}

/// Calls `f` on each subterm of `term` with the binders it is under within
/// `term`, outermost first. A work list, not recursion: a goal read back
/// unfolded can nest a thousand levels deep (SW-6774).
fn each_under_binders<'t>(
    term: &'t Term,
    mut f: impl FnMut(&'t Term, usize, &GoalBinders<'t>) -> Result<()>,
) -> Result<()> {
    let mut pending: Vec<(&'t Term, usize, GoalBinders<'t>)> =
        vec![(term, 0, GoalBinders::default())];
    while let Some((t, under, binders)) = pending.pop() {
        f(t, under, &binders)?;
        let first = pending.len();
        match t {
            Term::Pi(x, i, a, b, _) => {
                pending.push((a, under, binders.clone()));
                pending.push((b, under + 1, binders.with(Some((x, *i, a)))));
            }
            _ => t.for_each_child(|child, inner| {
                let mut bs = binders.clone();
                for _ in 0..inner {
                    bs = bs.with(None);
                }
                pending.push((child, under + inner, bs));
            }),
        }
        pending[first..].reverse();
    }
    Ok(())
}

/// The proofs a generalised `match` takes out as variables when its usual
/// motive is ill-formed ([`bind_usual`]'s last attempt), from its goal and
/// its copied variables' types, outermost first: each argument at a proof
/// position of a definition (a parameter whose type is a proposition) whose
/// earlier arguments the generalisation changes, so its expected type may
/// change too. One that, with the arguments before it, mentions a variable
/// the goal binds is closed over the binders it is under, if they are all
/// `∀`s, and left alone otherwise (it can't be bound outside them).
///
/// With `by_place`, a `byComputing` is known by its place
/// ([`Taken::by_place`]); without, by its term, so that every
/// `byComputing` stands for the first one taken.
///
/// With `fields`, also each proof in a field of a constructor's value that is
/// an argument of a definition or a side of an equation, or a field of such a
/// value, where the parameters or the fields before it change (SW-8720): a
/// record passed whole to a `match`'s helper, which uses one of its
/// functions, brings its laws with it, and they are about the function as it
/// was.
fn proofs_to_take(
    g: &Ev,
    today: &as_written::Today,
    base: usize,
    by_place: bool,
    fields: bool,
) -> Result<Vec<Taken>> {
    let copied = today.copied;
    let mut found: Vec<Taken> = Vec::new();
    let goal = today.goal_folded.is_none().then_some(today.goal_term);
    let targets = (copied.iter().map(|&l| &today.type_terms[l])).chain(goal);
    for target in targets {
        each_under_binders(target, |t, under, binders| {
            // The proof last in `args`, if the generalisation changes one
            // before it.
            let mut consider =
                |args: &[&Term], params: usize, place: Place, head_ty: &Term| -> Result<()> {
                    // In the `match`'s context if nothing bound in the goal is
                    // mentioned; else closed over the binders it is under.
                    let outside = (args.iter())
                        .map(|a| outside_binders(g, a, under))
                        .collect::<Result<Option<Vec<Term>>>>()?;
                    let (mut args, closed) = match outside {
                        Some(outside) => (outside, Vec::new()),
                        None => match binders.foralls(under) {
                            Some(foralls) => (args.iter().map(|a| (*a).clone()).collect(), foralls),
                            None => return Ok(()),
                        },
                    };
                    let n = closed.len();
                    let proof = args.pop().expect("the proof is last");
                    let changes = |a: &Term| {
                        (a.subterms()).any(|(s, inner)| {
                            (today.occurrences.iter().flatten())
                                .any(|o| same_shifted(o, s, n + inner, 0))
                        }) || free_levels(a, base + n).iter().any(|l| copied.contains(l))
                            || found.iter().any(|p| p.in_term(a, n))
                    };
                    if !args.iter().any(changes) {
                        return Ok(());
                    }
                    let by_place =
                        (by_place && matches!(proof.strip_loc(), Term::Refl)).then_some(place);
                    let taken = Taken {
                        at: proof,
                        binders: (closed.into_iter())
                            .map(|(x, i, d)| (x.clone(), i, d.clone()))
                            .collect(),
                        head_ty: head_ty.clone(),
                        before: args,
                        by_place,
                        params,
                    };
                    let seen = found.iter().any(|p| match by_place {
                        Some(_) => {
                            (p.by_place == by_place
                                && p.under() == n
                                && same(&p.at, &taken.at)
                                && p.before.len() == taken.before.len()
                                && (p.before.iter().zip(&taken.before)).all(|(a, b)| same(a, b)))
                                || (n == 0
                                    && p.under() == 0
                                    && p.by_place.is_none()
                                    && taken.in_term(&p.at, 0))
                        }
                        None => {
                            (p.under() == n && same(&p.at, &taken.at))
                                || (n == 0 && p.under() == 0 && occurs(&taken.at, &p.at))
                        }
                    });
                    if !seen {
                        found.push(taken);
                    }
                    Ok(())
                };
            // Values of constructors, each with the type its place expects.
            let mut values: Vec<(Term, &Term)> = Vec::new();
            match t.strip_loc() {
                Term::App(..) => {
                    let (head, args) = spine(t);
                    let Term::Def(f) = head else { return Ok(()) };
                    let Some(def) = g.env.get_def(*f) else {
                        return Ok(());
                    };
                    let args: Vec<&Term> = args.into_iter().map(|(a, _)| a).collect();
                    for k in 0..args.len() {
                        if proof_parameter(def, k) {
                            consider(&args[..=k], 0, Place::Call(*f), def.ty())?;
                        }
                    }
                    if fields && args.iter().any(|a| matches!(a.strip_loc(), Term::Ctor(..))) {
                        let mut ty = def.ty().clone();
                        for a in args {
                            let Term::Pi(_, _, dom, cod, _) = ty.strip_loc() else {
                                break;
                            };
                            if matches!(a.strip_loc(), Term::Ctor(..)) {
                                values.push(((**dom).clone(), a));
                            }
                            ty = cod.instantiate(g, a)?;
                        }
                    }
                }
                Term::Eq(Some(ty), a, b) if fields => {
                    values.extend([a, b].map(|side| ((**ty).clone(), &**side)));
                }
                _ => {}
            }
            while let Some((ty, value)) = values.pop() {
                let (Term::Data(d, of), Term::Ctor(e, c, args)) =
                    (ty.strip_loc(), value.strip_loc())
                else {
                    continue;
                };
                if d != e {
                    continue;
                }
                let data = g.data(*d);
                let ctor = &data.ctors()[*c];
                let params = data.params().len();
                let head_ty = (data.params().iter().chain(&ctor.fields).rev()).fold(
                    Term::Data(*d, Vec::new()),
                    |cod, (x, dom)| {
                        Term::Pi(
                            x.clone(),
                            stitchwort_core::Icit::Explicit,
                            Rc::new(dom.clone()),
                            Rc::new(cod),
                            stitchwort_core::ProofMark::Unknown,
                        )
                    },
                );
                let all: Vec<&Term> = (of.iter().take(params).chain(args)).map(|a| &**a).collect();
                let mut ty = head_ty.clone();
                for (k, a) in all.iter().enumerate() {
                    let Term::Pi(_, _, dom, cod, _) = ty.strip_loc() else {
                        break;
                    };
                    if let Some(i) = k.checked_sub(params) {
                        if proof_field(g, *d, *c, i) {
                            consider(&all[..=k], params, Place::Field(*d, *c), &head_ty)?;
                        } else if matches!(a.strip_loc(), Term::Ctor(..)) {
                            values.push(((**dom).clone(), &args[i]));
                        }
                    }
                    ty = cod.instantiate(g, a)?;
                }
            }
            Ok(())
        })?;
    }
    Ok(found)
}

/// `a`, under `under` binders of a term in some context, as a term in that
/// context, if it mentions none of them.
fn outside_binders(g: &Ev, a: &Term, under: usize) -> Result<Option<Term>> {
    if (0..under).any(|ix| a.mentions(ix)) {
        return Ok(None);
    }
    let mut a = a.clone();
    for _ in 0..under {
        // Variable 0 isn't mentioned: this only lowers the others.
        a = a.instantiate_var(g, 0)?;
    }
    Ok(Some(a))
}

/// The order [`bind_generalised_with`] binds the copies (`Ok`, positions in
/// `copied`) and the proofs taken out (`Err`, positions in `taken`) in: the
/// proofs first, then the copies, each after the others its type mentions
/// ([`dependency_order`] for copies alone).
fn taken_order(
    copied: &[usize],
    type_terms: &[Term],
    taken: &[Taken],
    base: usize,
) -> Vec<std::result::Result<usize, usize>> {
    let items: Vec<std::result::Result<usize, usize>> = (0..taken.len())
        .map(Err)
        .chain((0..copied.len()).map(Ok))
        .collect();
    // What each item's type mentions: copies by level, proofs by position.
    let needs = |item: std::result::Result<usize, usize>| -> (Vec<usize>, Vec<usize>) {
        // Each term the item's type is made from, with the binders it is
        // under.
        let terms: Vec<(&Term, usize)> = match item {
            Ok(i) => vec![(&type_terms[copied[i]], 0)],
            Err(j) => {
                let n = taken[j].under();
                (taken[j].before.iter().map(|a| (a, n)))
                    .chain(
                        taken[j]
                            .binders
                            .iter()
                            .enumerate()
                            .map(|(k, (_, _, d))| (d, k)),
                    )
                    .collect()
            }
        };
        let own = |l: &usize| matches!(item, Ok(i) if copied[i] == *l);
        let levels = (terms.iter())
            .flat_map(|(t, n)| free_levels(t, base + n))
            .filter(|l| copied.contains(l) && !own(l))
            .collect();
        let proofs = (0..taken.len())
            .filter(|&p| Err(p) != item && terms.iter().any(|(t, n)| taken[p].in_term(t, *n)))
            .collect();
        (levels, proofs)
    };
    let mut left = items;
    let mut order = Vec::with_capacity(left.len());
    while !left.is_empty() {
        let ready = (left.iter())
            .position(|&item| {
                let (levels, proofs) = needs(item);
                levels.iter().all(|l| {
                    let i = copied.iter().position(|c| c == l).expect("copied");
                    !left.contains(&Ok(i))
                }) && proofs.iter().all(|p| !left.contains(&Err(*p)))
            })
            // A cycle can't be ordered: the first left, as before.
            .unwrap_or(0);
        order.push(left.remove(ready));
    }
    order
}

/// Why a generalised `match`'s motive is still ill-formed with the proofs
/// taken out ([`with_proofs_taken`]), as a note: the first argument of a
/// definition, in the goal or a copied variable's type, that the
/// generalisation leaves as it is while changing the type its place
/// expects. Either data, which is never taken out (what the arms prove
/// would no longer be about it), or a proof that mentions a variable bound
/// inside the goal. `None` if there is none, or the context isn't the
/// `match`'s.
fn ill_typed_place(cx: &Ctx, today: &as_written::Today, base: usize) -> Result<Option<String>> {
    if cx.level() != base {
        return Ok(None);
    }
    let copied = today.copied;
    let changes = |a: &Term| {
        any_occurs(today.occurrences, a) || free_levels(a, base).iter().any(|l| copied.contains(l))
    };
    let goal = today.goal_folded.is_none().then_some(today.goal_term);
    let targets = (copied.iter().map(|&l| &today.type_terms[l])).chain(goal);
    Ok(
        ill_typed_argument(cx, targets, &changes, true)?.map(|found| match found {
            IllTypedArgument::Proof { position, function } => format!(
                "argument {position} of `{function}` is a proof whose type the generalisation \
                 changes, but it mentions a variable bound inside the goal other than by `∀` \
                 (by a function, a `let` or a `match`), so it can't be taken out as a \
                 variable: state the lemma with that proof as a parameter"
            ),
            IllTypedArgument::Data {
                argument,
                function,
                ty,
            } => format!(
                "`{argument}`, an argument of `{function}`, has type `{ty}`, which the \
                 generalisation changes, but it is data, not a proof, so it isn't taken out \
                 as a variable: what the arms prove would no longer be about it. Match on \
                 both in a helper that takes each as a parameter, or state the lemma with it \
                 as one"
            ),
        }),
    )
}

/// An argument of a definition's call that something being generalised or
/// rewritten leaves as it is while changing the type its place expects
/// ([`ill_typed_argument`]), shown for a note.
pub(crate) enum IllTypedArgument {
    /// A proof that mentions a variable bound inside the goal other than by
    /// `∀`: `position` counts from 1.
    Proof { position: usize, function: String },
    /// Data, which is never carried or taken out: what the result says
    /// would no longer be about it.
    Data {
        argument: String,
        function: String,
        ty: String,
    },
}

/// The first argument of a definition's call in `targets` (terms in `cx`'s
/// context) that the change leaves as it is while
/// changing the type its place expects: a data argument whose parameter's
/// type has a changed earlier argument in it, or, if `proofs`, a proof that
/// mentions a variable bound inside the goal. `changes` says whether a term
/// is one the change touches. `None` if there is none.
pub(crate) fn ill_typed_argument<'t>(
    cx: &Ctx,
    targets: impl IntoIterator<Item = &'t Term>,
    changes: &dyn Fn(&Term) -> bool,
    proofs: bool,
) -> Result<Option<IllTypedArgument>> {
    let g = cx.g();
    let mut found = None;
    for target in targets {
        each_under_binders(target, |t, under, binders| {
            if found.is_some() || !matches!(t.strip_loc(), Term::App(..)) {
                return Ok(());
            }
            let (head, args) = spine(t);
            let Term::Def(f) = head else { return Ok(()) };
            let Some(def) = g.env.get_def(*f) else {
                return Ok(());
            };
            let mut ty = def.ty().clone();
            let mut before_change = false;
            for (k, (a, _)) in args.iter().enumerate() {
                let (dom, cod, mark) = match ty.strip_loc() {
                    Term::Pi(_, _, dom, cod, mark) => (dom.clone(), cod.clone(), *mark),
                    _ => break,
                };
                let Some(a) = outside_binders(&g, a, under)? else {
                    // Mentions a variable bound in the goal: a proof whose
                    // place changes is taken out only closed over `∀`s.
                    if proofs
                        && before_change
                        && mark.is_proof()
                        && changes(&dom)
                        && binders.foralls(under).is_none()
                    {
                        found = Some(IllTypedArgument::Proof {
                            position: k + 1,
                            function: cx.show_term(&Term::Def(*f)),
                        });
                    }
                    break;
                };
                let a_changes = changes(&a);
                // A function here is a branch, not data the arms prove things
                // about.
                let branch = matches!(a.strip_loc(), Term::Lam(..));
                if before_change && !a_changes && !mark.is_proof() && !branch && changes(&dom) {
                    found = Some(IllTypedArgument::Data {
                        argument: cx.show_term(&a),
                        function: cx.show_term(&Term::Def(*f)),
                        ty: cx.show_term(&dom),
                    });
                    break;
                }
                before_change |= a_changes;
                ty = cod.instantiate(&g, &a)?;
            }
            Ok(())
        })?;
    }
    Ok(found)
}

/// Replaces occurrences of the scrutinees by their variables and copied
/// variables by their copies, in a term in the `match`'s context (`base`
/// variables), giving a term in `depth` variables. Scrutinee `i` is the
/// variable at level `base + i`.
struct Generalise<'a> {
    base: usize,
    depth: usize,
    /// `None` for a scrutinee that occurs nowhere ([`normals`]).
    exprs: &'a [Option<&'a Term>],
    copies: &'a HashMap<usize, usize>,
    /// Set when a decision's test is generalised with its proofs carried
    /// along ([`Transport`]).
    transport: Option<&'a Transport>,
    /// The proofs taken out so far ([`proofs_to_take`]), each with the level
    /// of the variable standing for it.
    proofs: &'a [(&'a Taken, usize)],
    /// Inside an `if` generalised by [`Generalise::kept_if`], where a
    /// scrutinee is replaced only in a decision's test.
    inside_if: bool,
}

/// A `Bool` scrutinee that is a decision's whole test, generalised with the
/// decision's proofs carried along the `match`'s equation where the
/// decision occurs (`crate::carry`): an `if` on `a && b`, on `x ∈ xs`, or
/// on `d.holds` while the goal mentions `d.sound`.
pub(crate) struct Transport {
    carry: crate::carry::Carry,
    /// [`crate::carry::elim_helper`].
    elim_helper: Option<stitchwort_core::DefId>,
    /// Each scrutinee's equation's level, if it is carried along.
    equations: Vec<Option<usize>>,
    /// Whether an `if`'s proposition stays as it is where the test in it
    /// would be generalised ([`Generalise::kept_if`]).
    keeps_proposition: bool,
    /// Whether a decision's record in such an `if` whose test only mentions
    /// the scrutinee has its proofs carried too ([`Generalise::kept_decision`]).
    carries_joined: bool,
    /// The levels of the hypotheses the generalised terms keep in place of
    /// their copies ([`with_proposition_kept`]).
    kept_proofs: Vec<usize>,
}

impl Transport {
    fn new(cx: &Ctx) -> Result<Transport> {
        Ok(Transport {
            carry: crate::carry::Carry::new(cx)?,
            elim_helper: crate::carry::elim_helper(&cx.g()),
            equations: Vec::new(),
            keeps_proposition: false,
            carries_joined: false,
            kept_proofs: Vec::new(),
        })
    }

    /// [`Transport::new`], for an `if h: s = True` whose branch uses `h` at
    /// a type that computes to `s = True` without being written so (a field
    /// `fits: value ≤ 10` given `h: n ≤ 10`): the `if`'s proposition is
    /// left as it is ([`Generalise::kept_if`]), so `h` keeps its type, and
    /// the decision's carried proofs are the ones that fit it.
    fn keeping_proposition(cx: &Ctx) -> Result<Transport> {
        Ok(Transport {
            keeps_proposition: true,
            ..Transport::new(cx)?
        })
    }

    /// [`Transport::new`], carrying `d.sound a` and `d.complete a` written
    /// as calls of the accessors too ([`crate::carry::Carry::with_calls`]).
    fn with_calls(cx: &Ctx) -> Result<Transport> {
        Ok(Transport {
            carry: crate::carry::Carry::with_calls(cx)?,
            ..Transport::new(cx)?
        })
    }
}

impl Generalise<'_> {
    fn apply(&self, g: &Ev, term: &Term) -> Result<Term> {
        self.apply_under(g, term, 0)
    }

    fn apply_under(&self, g: &Ev, term: &Term, under: usize) -> Result<Term> {
        g.machine.budget.nesting(crate::check::PASS)?;
        let fatal = std::cell::RefCell::new(None);
        let hook = |t: &Term, under: usize| {
            if let Some(found) = self.kept_if(g, t, under) {
                return found.ok();
            }
            if self.inside_if {
                return self.kept_decision(g, t, under).and_then(Result::ok);
            }
            // Outermost first: a proof taken out takes what it holds with it.
            for (p, l) in self.proofs {
                if p.by_place.is_some() {
                    continue;
                }
                let at = match p.under() {
                    0 => same_shifted(&p.at, t, under, 0),
                    n => n == under && same(&p.at, t),
                };
                if at {
                    return Some(p.used(self.depth + under - 1 - l));
                }
            }
            if let Some(found) = self.transported(g, t, under) {
                let found = found.ok();
                if let Some(to) = &found
                    && crate::trace::match_on()
                {
                    let at = (self.base, self.depth);
                    trace_carried(g, "transported", at, under, t, to);
                }
                return found;
            }
            if let Some(found) = self.decided_if(g, t, under) {
                let found = found.ok();
                if let Some(to) = &found
                    && crate::trace::match_on()
                {
                    let at = (self.base, self.depth);
                    trace_carried(g, "decided if", at, under, t, to);
                }
                return found;
            }
            let scrutinee = self.exprs.iter().enumerate().find_map(|(i, e)| {
                e.is_some_and(|e| same_shifted(e, t, under, 0))
                    .then(|| Term::Var(self.depth + under - 1 - (self.base + i)))
            });
            if scrutinee.is_some() {
                return scrutinee;
            }
            // A `byComputing` known by its place stands for a whole call, so
            // it comes last: a scrutinee or a decided `if` that is such a
            // call is that first.
            for (p, _) in self.proofs {
                if p.by_place.is_none() {
                    continue;
                }
                if let Some(args) = p.place_in(t, under) {
                    return match self.at_place(g, p, t, &args, under) {
                        Ok(found) => Some(found),
                        Err(e) if crate::undo::fatal(&e) => {
                            *fatal.borrow_mut() = Some(e);
                            Some(Term::Refl)
                        }
                        Err(_) => None,
                    };
                }
            }
            None
        };
        let out = lift::replace_with_under(g, term, self.base, under, &|l| self.var(l), &hook)?;
        match fatal.into_inner() {
            Some(e) => Err(e),
            None => Ok(out),
        }
    }

    fn var(&self, l: usize) -> Result<Term> {
        let new = self.copies.get(&l).copied().unwrap_or(l);
        Ok(Term::Var(self.depth - 1 - new))
    }

    /// `t`, a call at the place of `p` (a proof known by its place) with
    /// arguments `args`, generalised: each argument that is a proof taken
    /// out by its place is that proof's variable, the others generalised.
    fn at_place(
        &self,
        g: &Ev,
        p: &Taken,
        t: &Term,
        args: &[(&Term, stitchwort_core::Icit)],
        under: usize,
    ) -> Result<Term> {
        let mut out = Vec::with_capacity(args.len());
        for (j, (a, icit)) in args.iter().enumerate() {
            // Every place of the call that is a proof taken out, not only
            // `p`'s: `f a byComputing byComputing` has two.
            let proof = (self.proofs.iter()).find(|(q, _)| {
                q.by_place == p.by_place && q.position() == j && q.place_in(t, under).is_some()
            });
            let a = match proof {
                Some((q, lq)) => q.used(self.depth + under - 1 - lq),
                None => self.apply_under(g, a, under)?,
            };
            out.push((Rc::new(a), *icit));
        }
        Ok(match p.by_place {
            Some(Place::Field(d, c)) => Term::Ctor(d, c, out.into_iter().map(|(a, _)| a).collect()),
            _ => (out.into_iter()).fold(spine(t).0.clone(), |f, (a, icit)| {
                Term::App(Rc::new(f), a, icit)
            }),
        })
    }

    /// An `if` on a decision that is a scrutinee, computed to the helper
    /// `Decidable.elim` computes to (`elim.%match1 p a d y n t e`, with `t`
    /// the decision's test and `e: d.holds = t`): with the decision's
    /// variable `X` for `d`, `X.holds` for `t` and `byComputing` for `e`, so that
    /// it still type-checks, and computes once `X` is a constructor.
    fn decided_if(&self, g: &Ev, t: &Term, under: usize) -> Option<Result<Term>> {
        let tr = self.transport?;
        let helper = tr.elim_helper?;
        let (head, args) = t.spine();
        if !matches!(head.strip_loc(), Term::Def(id) if *id == helper) || args.len() != 7 {
            return None;
        }
        let i = self.exprs.iter().position(|e| {
            e.is_some_and(|e| {
                matches!(e.strip_loc(), Term::Ctor(d, 0, _) if *d == tr.carry.decidable)
                    && same_shifted(e, args[2], under, 0)
            })
        })?;
        Some((|| {
            let x = Term::Var(self.depth + under - 1 - (self.base + i));
            let mut icits = Vec::new();
            let mut node = t.strip_loc();
            while let Term::App(f, _, icit) = node {
                icits.push(*icit);
                node = f.strip_loc();
            }
            icits.reverse();
            let mut out = head.clone();
            for (k, (a, icit)) in args.iter().zip(icits).enumerate() {
                let a = match k {
                    2 => x.clone(),
                    5 => Term::Proj(tr.carry.decidable, 0, Rc::new(x.clone())),
                    6 => Term::Refl,
                    _ => self.apply_under(g, a, under)?,
                };
                out = Term::App(Rc::new(out), Rc::new(a), icit);
            }
            Ok(out)
        })())
    }

    /// This generaliser inside an `if` ([`Generalise::kept_if`]), or outside.
    fn inside(&self, inside_if: bool) -> Generalise<'_> {
        Generalise {
            base: self.base,
            depth: self.depth,
            exprs: self.exprs,
            copies: self.copies,
            transport: self.transport,
            proofs: self.proofs,
            inside_if,
        }
    }

    /// An `if` computed to `elim.%match1 p a d y n t e` (as in
    /// [`Generalise::decided_if`]), under [`Transport::keeping_proposition`]:
    /// a scrutinee is replaced in `t`, and in `d` only where it is tested
    /// ([`Generalise::kept_decision`]); `p`, the branches and everything else
    /// keep it. With `p` the test's own equation `s = True`, or a
    /// conjunction with it, the usual generalisation makes it `X = True`,
    /// and a branch that uses its proof where `s = True` is wanted (a field
    /// whose type only computes to it) is then ill-typed. Kept, the
    /// decision's carried proofs (`sound: X = True → s = True`) are the ones
    /// `p` asks for.
    fn kept_if(&self, g: &Ev, t: &Term, under: usize) -> Option<Result<Term>> {
        let tr = self.transport.filter(|tr| tr.keeps_proposition)?;
        let helper = tr.elim_helper?;
        let (head, args) = t.spine_icit();
        if !matches!(head.strip_loc(), Term::Def(id) if *id == helper) || args.len() != 7 {
            return None;
        }
        Some((|| {
            let mut out = head.clone();
            for (k, (a, icit)) in args.iter().enumerate() {
                // Only the decision, and where its record can't be built
                // the decision is generalised as the other arguments are.
                let kept = match k {
                    2 => self.kept_call(g, tr, a, under),
                    _ => None,
                };
                let a = match kept {
                    Some(Ok(decision)) => decision,
                    Some(Err(e)) if crate::undo::fatal(&e) => return Err(e),
                    Some(Err(_)) | None => self.inside(k != 5).apply_under(g, a, under)?,
                };
                out = Term::App(Rc::new(out), Rc::new(a), *icit);
            }
            Ok(out)
        })())
    }

    /// The decision `d` of an `if` generalised by [`Generalise::kept_if`]
    /// that isn't a record built in place but a call a scrutinee is inside
    /// (`Bool.decEq (isSmall n) True`, for `if h: isSmall n`, split on
    /// `isSmall n`): the record of its test with the scrutinee replaced,
    /// and its proofs, as they are, carried along the test's equation
    /// `d.holds[s] = d.holds[X]`, made from the scrutinee's. So it still
    /// decides the `if`'s proposition, which keeps the scrutinee.
    ///
    /// `None` with two scrutinees inside the decision: the proofs would
    /// have to be carried along both equations at once, and along one the
    /// record's test (every scrutinee replaced) isn't the equation's right
    /// side. The decision is then generalised as usual.
    fn kept_call(&self, g: &Ev, tr: &Transport, d: &Term, under: usize) -> Option<Result<Term>> {
        if matches!(d.strip_loc(), Term::Ctor(..)) {
            return None;
        }
        let field = |k| Term::Proj(tr.carry.decidable, k, Rc::new(d.clone()));
        self.carried_whole(g, tr, d, [&field(0), &field(1), &field(2)], under)
    }

    /// The record of a decision whose fields are `holds`, `sound` and
    /// `complete`, with the one scrutinee inside `within` (the decision, or its
    /// test) replaced in its test, and its proofs, as they are, carried along
    /// the test's equation ([`Generalise::kept_call`]).
    fn carried_whole(
        &self,
        g: &Ev,
        tr: &Transport,
        within: &Term,
        [holds, sound, complete]: [&Term; 3],
        under: usize,
    ) -> Option<Result<Term>> {
        let mut inside = self.exprs.iter().enumerate().filter_map(|(i, e)| {
            let e = (*e)?;
            (within.subterms())
                .any(|(t, u)| same_shifted(e, t, under + u, 0))
                .then_some(i)
        });
        let (i, None) = (inside.next()?, inside.next()) else {
            return None;
        };
        let level = (*tr.equations.get(i)?)?;
        Some((|| {
            let e = self.exprs[i].expect("found above");
            let var = |l| self.var(l);
            let s = lift::replace_with_under(g, holds, self.base, under, &var, &|_, _| None)?;
            let x = self.inside(false).apply_under(g, holds, under)?;
            let inner = under + 2;
            let ty = lift::replace_with_under(
                g,
                &holds.shift(g, 2, 0)?,
                self.base,
                inner,
                &var,
                &|t, u| same_shifted(e, t, u, 0).then(|| Term::Var(u - inner + 1)),
            )?;
            let c = Term::Var(self.depth + under - 1 - level);
            let c = tr.carry.along(g, &s, ty, &c)?;
            // The proofs are about the test as it was: nothing in them is
            // generalised.
            let as_they_are = Generalise {
                exprs: &[],
                transport: None,
                proofs: &[],
                ..self.inside(false)
            };
            let met = crate::carry::Met::Record(sound, complete);
            tr.carry.carried(g, met, &s, &c, x, &|part| {
                as_they_are.apply_under(g, part, under)
            })
        })())
    }

    /// A decision's record inside an `if` generalised by
    /// [`Generalise::kept_if`]: with its proofs, as they are, carried where
    /// its test is a scrutinee; otherwise its test generalised as usual, and its proofs
    /// as the rest of the `if` is, so that the proposition a lemma in them
    /// is about (`Decidable.andThenSound [p] [q] d e`) stays the `if`'s.
    /// Where one of the decisions joined there is a call the scrutinee is
    /// inside (`Bool.decEq (isSmall n) True`), the lemma is about the test as
    /// it was: with [`Transport::carries_joined`] the proofs are carried whole.
    fn kept_decision(&self, g: &Ev, t: &Term, under: usize) -> Option<Result<Term>> {
        let tr = self.transport?;
        let Term::Ctor(d, 0, fields) = t.strip_loc() else {
            return None;
        };
        if *d != tr.carry.decidable || fields.len() != 3 {
            return None;
        }
        // Carried, the proofs are about the test as it was: nothing in them
        // is generalised.
        let as_they_are = Generalise {
            exprs: &[],
            transport: None,
            proofs: &[],
            ..self.inside(false)
        };
        if let Some(found) = self.transported_with(g, t, under, &as_they_are) {
            return Some(found);
        }
        if tr.carries_joined {
            let parts = [&*fields[0], &*fields[1], &*fields[2]];
            if let Some(found) = self.carried_whole(g, tr, &fields[0], parts, under) {
                return Some(found);
            }
        }
        Some((|| {
            let holds = self.inside(false).apply_under(g, &fields[0], under)?;
            let sound = self.apply_under(g, &fields[1], under)?;
            let complete = self.apply_under(g, &fields[2], under)?;
            let fields = vec![Rc::new(holds), Rc::new(sound), Rc::new(complete)];
            Ok(Term::Ctor(*d, 0, fields))
        })())
    }

    /// A record whose test mentions a scrutinee, a decision's test, without
    /// being it (`Decidable.not d`'s, `Bool.not d.holds`, split on
    /// `d.holds`):
    /// its proofs, generalised by `parts`, carried along the test's own
    /// equation, `t[s] = t[X]`, made from the scrutinee's.
    fn transported_inside(
        &self,
        g: &Ev,
        tr: &Transport,
        met: &crate::carry::Met,
        holds: &Term,
        under: usize,
        parts: &Generalise,
    ) -> Option<Result<Term>> {
        let crate::carry::Met::Record(sound, complete) = met else {
            return None;
        };
        let (i, level) = self.exprs.iter().enumerate().find_map(|(i, e)| {
            let level = (*tr.equations.get(i)?)?;
            let e = (*e)?;
            // Only a decision's test: a scrutinee of another form (a
            // comparison's `Bool`, `Bool.not d.holds`) is generalised
            // inside the record's proofs' types as well.
            if !matches!(e.strip_loc(), Term::Proj(d, 0, _) if *d == tr.carry.decidable) {
                return None;
            }
            let inside = holds
                .subterms()
                .any(|(t, u)| same_shifted(e, t, under + u, 0));
            (inside && !same_shifted(e, holds, under, 0)).then_some((i, level))
        })?;
        Some((|| {
            let e = self.exprs[i].expect("found above");
            let var = |l| self.var(l);
            let s = lift::replace_with_under(g, holds, self.base, under, &var, &|_, _| None)?;
            let x = self.inside(false).apply_under(g, holds, under)?;
            let inner = under + 2;
            let ty = lift::replace_with_under(
                g,
                &holds.shift(g, 2, 0)?,
                self.base,
                inner,
                &var,
                &|t, u| same_shifted(e, t, u, 0).then(|| Term::Var(u - inner + 1)),
            )?;
            let c = Term::Var(self.depth + under - 1 - level);
            let c = tr.carry.along(g, &s, ty, &c)?;
            let met = crate::carry::Met::Record(sound, complete);
            tr.carry
                .carried(g, met, &s, &c, x, &|part| parts.apply_under(g, part, under))
        })())
    }

    /// `t` with a decision's proofs carried along, if it is one of the
    /// forms that need it and its test is a scrutinee carried along.
    fn transported(&self, g: &Ev, t: &Term, under: usize) -> Option<Result<Term>> {
        self.transported_with(g, t, under, self)
    }

    /// [`Generalise::transported`], with `parts` generalising what the
    /// decision's proofs hold.
    fn transported_with(
        &self,
        g: &Ev,
        t: &Term,
        under: usize,
        parts: &Generalise,
    ) -> Option<Result<Term>> {
        let tr = self.transport?;
        let (met, holds) = tr.carry.met(t)?;
        if let Some(found) = self.transported_inside(g, tr, &met, &holds, under, parts) {
            return Some(found);
        }
        let (i, level) = self.exprs.iter().enumerate().find_map(|(i, e)| {
            let level = (*tr.equations.get(i)?)?;
            e.is_some_and(|e| same_shifted(e, &holds, under, 0))
                .then_some((i, level))
        })?;
        Some((|| {
            let s = self.exprs[i].expect("found above");
            let s = lift::replace_with(g, s, self.base, &|l| self.var(l), &|_, _| None)?;
            let s = s.shift(g, under, 0)?;
            let c = Term::Var(self.depth + under - 1 - level);
            let x = Term::Var(self.depth + under - 1 - (self.base + i));
            tr.carry
                .carried(g, met, &s, &c, x, &|part| parts.apply_under(g, part, under))
        })())
    }
}

/// Statement `outer` as a generalised `match`'s motive, in the context the
/// arms start from: each scrutinee (in the context of the first `base`
/// variables) written in it replaced by the variable standing for it, and
/// each copied variable by its copy (`copies`, level to level), as in the
/// motive itself. Display only (`Ctx::statement`), but the goal display
/// takes a statement that converts to the arm's goal as that goal, and a
/// proof left as the original would convert by rule I while printing as a
/// shadowed name.
fn written_motive(
    cx: &Ctx,
    outer: &crate::check::Statement,
    exprs: &[Scrut],
    base: usize,
    copies: &[(usize, usize)],
) -> Option<Term> {
    let g = cx.g();
    let level = cx.level();
    if outer.level > base {
        return None;
    }
    let at_base = lift::replace_with(
        &g,
        &outer.term,
        outer.level,
        &|l| Ok(Term::Var(base - 1 - l)),
        &|_, _| None,
    )
    .ok()?;
    let hook = |t: &Term, under: usize| {
        let i = exprs
            .iter()
            .position(|s| same_shifted(&s.term, t, under, 0))?;
        Some(Term::Var(level - 1 - (base + i) + under))
    };
    let moved = |l: usize| {
        let l = copies
            .iter()
            .find(|&&(c, _)| c == l)
            .map_or(l, |&(_, to)| to);
        Ok(Term::Var(level - 1 - l))
    };
    lift::replace_with(&g, &at_base, base, &moved, &hook).ok()
}

#[cfg(test)]
mod tests {
    use stitchwort_core::value::{Elim, Head};
    use stitchwort_core::{Icit, Sort};
    use stitchwort_syntax::{SourceMap, Span};

    use super::*;
    use crate::Elaborator;
    use stitchwort_core::ProofMark;

    fn span() -> Span {
        let mut sources = SourceMap::new();
        Span::point(sources.add("test", ""), 0)
    }

    fn ty(n: u32) -> Value {
        Value::Sort(Sort::Type(n))
    }

    fn meta(cx: &Ctx, levels: &[usize], frozen: bool) -> (usize, Value) {
        let m = cx.metas().new_meta(span());
        if frozen {
            cx.metas().freeze_meta(m);
        }
        let spine = levels
            .iter()
            .map(|l| Elim::App(Value::var_unmarked(*l), Icit::Explicit))
            .collect();
        (m, Value::Neutral(Head::Meta(m), spine))
    }

    #[test]
    fn a_frozen_metavariable_is_rigid() {
        let e = Elaborator::new();
        let mut cx = Ctx::new(&e, span());
        cx.bind_hidden("x".into(), ty(0));
        let (p, frozen) = meta(&cx, &[0], true);
        // Against anything else, they differ, and it isn't solved.
        assert!(!cx.unify(&frozen, &ty(0)).unwrap());
        assert!(!cx.unify(&ty(0), &frozen).unwrap());
        assert!(cx.g().meta_solution(p).is_none());
        // Against an ordinary metavariable, that one is solved, from either
        // side.
        let (a, a_value) = meta(&cx, &[0], false);
        assert!(cx.unify(&frozen, &a_value).unwrap());
        assert!(cx.g().meta_solution(a).is_some());
        let (b, b_value) = meta(&cx, &[0], false);
        assert!(cx.unify(&b_value, &frozen).unwrap());
        assert!(cx.g().meta_solution(b).is_some());
        assert!(cx.g().meta_solution(p).is_none());
        // It's equal to itself.
        assert!(cx.unify(&frozen, &frozen).unwrap());
    }

    #[test]
    fn the_occurrence_test_is_syntactic_and_assigns_nothing() {
        let e = Elaborator::new();
        let cx = Ctx::new(&e, span());
        let g = cx.g();
        let m = cx.metas().new_meta(span());
        let unknown = Term::app(Term::Meta(m), Term::Var(0));
        let needle = Term::app(Term::Var(1), Term::Var(0));
        // Source locations don't matter.
        let located = Term::Loc(span(), Rc::new(needle.clone()));
        assert!(same(&needle, &located));
        // An unsolved metavariable is never an occurrence of something else,
        // and looking doesn't solve it.
        assert!(!occurs(&needle, &unknown));
        assert!(g.meta_solution(m).is_none());
        // Under a binder, the needle's variables are shifted.
        let under = Term::Lam(
            "y".into(),
            Icit::Explicit,
            Rc::new(Term::app(Term::Var(2), Term::Var(1))),
            ProofMark::Unknown,
        );
        assert!(occurs(&needle, &under));
        let bound = Term::Lam(
            "y".into(),
            Icit::Explicit,
            Rc::new(needle.clone()),
            ProofMark::Unknown,
        );
        assert!(!occurs(&needle, &bound));
    }

    #[test]
    fn the_occurrence_test_looks_inside_quotients_and_lets() {
        use stitchwort_core::QuotForm;
        let rc = Rc::new;
        // `Quot.mk [#5] [#4] x`, with either erasure flag: a goal that
        // mentions a `Map` has these inside, and `rewrite` compared every
        // such candidate by computing (SW-414).
        let mk = |x: Term, erased: bool| {
            Term::Quot(
                QuotForm::Mk,
                vec![rc(Term::Var(5)), rc(Term::Var(4)), rc(x)],
                erased,
                ProofMark::Unknown,
            )
        };
        assert!(same(&mk(Term::Var(0), false), &mk(Term::Var(0), true)));
        assert!(!same(&mk(Term::Var(0), false), &mk(Term::Var(1), false)));
        // `let x: #3 := v; b`, where `b` is under the `let`'s binder.
        let let_ = |v: Term, b: Term, flag: bool| {
            Term::Let(
                "x".into(),
                rc(Term::Var(3)),
                rc(v),
                rc(b),
                flag,
                ProofMark::Unknown,
            )
        };
        let needle = let_(Term::Var(0), Term::Var(1), false);
        assert!(same(&needle, &let_(Term::Var(0), Term::Var(1), true)));
        assert!(!same(&needle, &let_(Term::Var(0), Term::Var(0), false)));
        // Under one more binder, its free variables are one higher, in the
        // body too, but the `let`'s own variable isn't.
        let shifted = Term::Lam(
            "y".into(),
            Icit::Explicit,
            rc(Term::Let(
                "x".into(),
                rc(Term::Var(4)),
                rc(Term::Var(1)),
                rc(Term::Var(2)),
                false,
                ProofMark::Unknown,
            )),
            ProofMark::Unknown,
        );
        assert!(occurs(&needle, &shifted));
        let own = let_(Term::Var(0), Term::Var(0), false);
        let own_shifted = Term::Lam(
            "y".into(),
            Icit::Explicit,
            rc(Term::Let(
                "x".into(),
                rc(Term::Var(4)),
                rc(Term::Var(1)),
                rc(Term::Var(0)),
                false,
                ProofMark::Unknown,
            )),
            ProofMark::Unknown,
        );
        assert!(occurs(&own, &own_shifted));
    }
}

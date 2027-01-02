//! `arithmetic` (docs/syntax.md, "arithmetic"; docs/proposals/omega.md, milestone 1b):
//! a proof of a linear arithmetic goal about `Nat`s and `Int`s from the facts
//! in scope.
//!
//! ```text
//! omega              -- every arithmetic fact in scope
//! omega [e1, e2]     -- and these, by term
//! ```
//!
//! The proof is an application of a theorem from `Std.Omega`:
//!
//! ```text
//! Std.Omega.prove (MkEnv [atoms] []) [facts] goal cert rfl (Both p1 (… Trivial))
//! Std.Omega.proveEq env facts a b cert1 cert2 rfl rfl proofs      -- for `a = b`
//! Std.Omega.proveIntEq env facts a b cert1 cert2 rfl rfl proofs   -- on `Int`
//! ```
//!
//! where the facts and the goal are syntax trees over numbered atoms, the
//! certificate says how to combine them into something false (found by
//! `omega_search.rs`, untrusted), `byComputing` is the kernel running
//! `Std.Omega.check` on them, and each `p` is a hypothesis or a bridge lemma
//! applied to one. Nothing here is trusted: a mistake is a type error.
//!
//! **Reading** (§6.4, §6.5). A proposition is read after computing it, the
//! way the checker sees it: `a <= b` is `Nat.leq a b = True`. A fact is one
//! of `a <= b` (which `a < b` computes to, as `Succ a <= b`), `a = b` on
//! `Nat`, or `Not (a <= b)`; other forms reach these through proved bridge
//! lemmas, applied in the emitted term: `Nat.leq a b = False`
//! (`Nat.leqFalse`), `(p && q) = True` (`Bool.andLeft`/`andRight`),
//! `Decidable.holds d = True`/`False`, which is how `a <= b` inside `&&`
//! comes out (`d.sound` and `Decidable.refute`), and `And p q`
//! (`And.left`/`right`), and likewise `||` and `not` (`Bool.orFalseLeft`,
//! `Bool.notTrue`, ...). Each is read again until it's arithmetic.
//!
//! `Ord`'s `<=` and `<` at the `Nat` and `Int` instances are read as that
//! instance's relation (`Nat.LessEq`), which the kernel converts to
//! `Nat.leq a b = True`; the proof is used unchanged. A fact given in
//! `arithmetic [...]` that reads as nothing is named in the failure's notes.
//!
//! **Disjunctions** among the facts (`Or p q`, `(p || q) = True`,
//! `(p && q) = False`) are split as Lean's `arithmetic` splits them: only when
//! the goal doesn't follow without them, by proving it in each case with
//! that case's side as a fact, joined by `Or.elim` or `Bool.orElim`, within
//! [`search::Limits::splits`]. A disjunction one of whose sides contradicts
//! the facts at once is taken first and costs no split (unit propagation,
//! [`split_first`]); so does one whose left case closes without a further
//! split, a step along a chain such as a membership in a literal list,
//! `x = a ∨ (x = b ∨ (… ∨ Void))`, whose `Void` reads as the fact `0 = 1`.
//! A disjunctive goal is proved by cases
//! (`Bool.inspect`) on the `Bool` deciding one side.
//!
//! **Quoting** mirrors the computed value's shape, so the tree's meaning
//! computes to exactly the source: a number is `NLit`, `k + x` (what `Succ`
//! makes) is `NSucc` or `NAdd (NLit k)`, a stuck `a + b` is `NAdd`, `x * k`
//! is `MulRight`, and `k * x` is `MulLeft k x`,
//! left folded as the call when `x` is stuck (`native::folds_mul`) and
//! otherwise computed to `x + (x + … + 0)`, whose copies are found by
//! reading them back with calls folded, also when `x` is a sum, so `x` is
//! quoted once. Past [`MUL_LEFT_LIMIT`] a `k * x` is the copies
//! past the limit as sums around `MulLeft limit x`; for a variable `x`, or
//! where those are too many, it is refused, to be read turned round where
//! nothing else is left (`multiples.rs`). `a - b`, `Nat.max a b` and
//! `Nat.min a b` (stage 2) are atoms with an operation fact saying what
//! they are (`FSub`/`FMax`/`FMin`, proved by `byComputing` since the environment
//! holds the atom's own term), whose rows always hold and whose two cases
//! the certificate may split on (`Cases`); `Not (a = b)` facts have cases
//! too (`FNe`). `x * y` and `y * x` are two atoms with the fact
//! `Nat.mulComm x y` between them. `x / k` for a number `k > 0` (as
//! `Nat.divFuel x x k`, which it computes to, or the `Nat.divStep b f x k`
//! that takes a step to when `x` has a number added) is an atom `q` with the
//! facts `q * k <= x` and `x < (q + 1) * k` (`Nat.divFuelLe`,
//! `Nat.divFuelBound`, whose fuel `f + 1` is `x` or a number more,
//! `Nat.leAddLeft`); `x % k` computes to `x - q * k`, a subtraction atom
//! over it. `x / 0`, stuck as `Nat.divFuel f x 0` on the fuel `f`, is an
//! atom with the fact that it is 0 (`Nat.divFuelZero f x`). A call folded by
//! name (a `decreasing` definition's) is read as what it unfolds to when
//! that is arithmetic of the kinds above, so `two 0` is `2`; a call that is
//! stuck, unfolds to something else, or takes more than [`UNFOLD_WORK`]
//! steps stays an atom as written.
//!
//! **`Int`** works the same way over `Int` syntax (`ITerm`), read as `Int`
//! arithmetic computes: `a <= b` is `Int.leq a b = True`, `a < b` is
//! `Int.less a b = True`, `x - y` is `x + Int.neg y`, `n.toInt` and a
//! literal are `OfNat n` (whose inside is quoted as a `Nat` term, so a `Nat`
//! atom there keeps its `0 <= x`), and `n.toInt - 1` is
//! `Int.subNatNatFrom n 1 (1 - n)`, read as `Int.subNatNat n 1` whenever its
//! last argument is what `1 - n` computes to (`(n + 1).toInt - 1` has
//! `0 - n` there). `Int` atoms have no bound. `x / k` and
//! `x % k` for a nonzero number `k` are atoms with the facts
//! `k * (x / k) + x % k = x`, `0 <= x % k` and `x % k < |k|`
//! (`Int.divAddMod`, `Int.modNonneg`, `Int.modLtAbs`). `Int.natAbs t` is a
//! `Nat` atom; if the goal doesn't follow without more about it,
//! [`linear_split`] tries again with the disjunction `Int.natAbsDichotomy t`
//! among the facts, split as any other. A goal that
//! isn't arithmetic is proved by refuting the facts (`Void.impossible`/`Void.absurd`). Anything else is an atom: two
//! subterms are one atom if they're the same term, or if a bounded
//! conversion check says so; an inconclusive check keeps them apart. A
//! metavariable inside an atom is solved by unifying the atom with the first
//! earlier one of the same head that it fits (the goal's are quoted first);
//! if none fits, it stays part of the atom. One in the goal's arithmetic is
//! an error. Atoms and the parts compared here are read back unfolded, or
//! with calls as written where that is too large (`Ctx::quote_or_written`):
//! every fact in scope is quoted, so a hypothesis the goal doesn't need,
//! such as `depthAt k (grow 30 (Leaf x)) = b`, must not run out (SW-5986).
//! A part read back as written is still the same term for the same value,
//! and an atom so read is matched to another by conversion.
//!
//! **Emitting** (§6.8): every fact is a candidate, but only the facts and
//! atoms the certificate uses are written, renumbered. Before returning, the
//! term is checked here the way the kernel will (the checker computes to
//! `True`, and each part's type matches), so a bug is reported as an
//! internal error naming `arithmetic`.

use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::LazyLock;
use stitchwort_core::ProofMark;

use num_bigint::BigUint;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Elim, Head, apply, conv, force, unfold_folded};
use stitchwort_core::{DataId, DefId, Icit, Limits, Name, Term, Value};
use stitchwort_syntax::ast::{self, Expr};
use stitchwort_syntax::{Diagnostic, Span};

use crate::Global;
use crate::check::{Ctx, Result, builtin_ctor, builtin_data, builtin_def};
use crate::omega_search::{self as search, Case, Cert, Failure, Problem, Rat, Row, Source, Step};
use crate::term_util::apps;

mod either;
mod emit;
mod explain;
mod known_tests;
mod library;
mod linear;
mod multiples;
mod one_field;
mod prove;
mod quote;
mod read;
mod remainder;
mod split;
mod unnamed;

use self::either::*;
use self::emit::*;
use self::explain::*;
use self::known_tests::*;
use self::library::*;
use self::linear::*;
use self::multiples::*;
use self::one_field::*;
pub(crate) use self::prove::*;
pub(crate) use self::quote::*;
use self::read::*;
use self::remainder::*;
use self::split::*;
use self::unnamed::*;
pub(crate) use self::unnamed::{proves_with_equations, wants_equations};

/// The largest `k` in `k * x` that is quoted as `MulLeft k x`: `k * x`
/// unfolds `k` times whenever its type is compared, so a larger one is
/// refused where it is folded, and otherwise read as the copies past the
/// limit added to `MulLeft` of the limit, as many sums as the value has
/// (docs/proposals/omega.md, "As built (milestone 1a)", costs).
const MUL_LEFT_LIMIT: u32 = 1000;

/// The library names the emitted proofs use: the pre-pass loads their files
/// wherever `arithmetic` is written (`module.rs`, `free_names`).
pub(crate) const LIBRARY: &[&str] = &[
    "Std.Omega.prove",
    "Std.Omega.proveEq",
    "Std.Omega.proveIntEq",
    "Std.Omega.check",
    "Std.Nat.leqFalse",
    "Std.Nat.leqFalseOfLess",
    "Std.Bool.andLeft",
    "Std.Bool.andRight",
    "Std.Bool.andIntro",
    "Std.Bool.falseOfNotTrue",
    "Std.Bool.inspect",
    "Std.Bool.orElim",
    "Std.Bool.orLeft",
    "Std.Bool.orRight",
    "Std.Bool.orFalseLeft",
    "Std.Bool.orFalseRight",
    "Std.Bool.orFalseIntro",
    "Std.Bool.andFalseElim",
    "Std.Bool.andFalseLeft",
    "Std.Bool.andFalseRight",
    "Std.Bool.notTrue",
    "Std.Bool.notFalse",
    "Std.Bool.notOfFalse",
    "Std.Bool.notOfTrue",
    "Std.Or.elim",
    "Std.Decidable.refute",
    "Std.Decidable.holdsFalse",
    "Std.Decidable.notNotOf",
    "Std.Nat.max",
    "Std.Nat.min",
    "Std.Nat.mulComm",
    "Std.Nat.mulAssoc",
    "Std.Nat.divFuelLe",
    "Std.Nat.divFuelBound",
    "Std.Nat.divFuelZero",
    "Std.Nat.modCases",
    "Std.Nat.leAddLeft",
    "Std.Int.mulComm",
    "Std.Int.mulAssoc",
    "Std.Int.divAddMod",
    "Std.Int.modNonneg",
    "Std.Int.modLtAbs",
    "Std.Int.natAbsDichotomy",
    "Std.Int.toNatCases",
];

pub(crate) static LIBRARY_NAMES: LazyLock<Vec<ast::Name>> = LazyLock::new(|| {
    LIBRARY
        .iter()
        .map(|text| ast::Name {
            text: (*text).to_string(),
            span: Span::NOWHERE,
        })
        .collect()
});

/// `arithmetic` where nothing says what it should prove.
pub(crate) fn no_goal(_cx: &Ctx, expr: &Expr) -> Diagnostic {
    Diagnostic::error("E-ARITHMETIC", "`arithmetic` needs to know what it proves")
        .with_label(expr.span(), "the expected type isn't known here")
        .with_note("give it a type: `(arithmetic: a <= b)`")
}

/// `arithmetic` against the goal `expected`. Outside a split of a `cases`, one
/// that fails while the goal holds an unknown the declaration will still
/// settle waits for it, whole, and tries again, as `rewrite` and `cases`
/// do (`queue::tactic_or_wait`; stage 7, rule 2, in
/// docs/proposals/postponement.md). Inside a split it runs as before, as
/// `cases` does there: the split goes on splitting where an alternative
/// fails.
pub(crate) fn check_omega(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    if cx.cases.is_some() {
        return omega_goal(cx, expr, expected);
    }
    crate::queue::tactic_or_wait(cx, expr, expected, omega_goal)
}

/// A fact listed in `arithmetic [...]` as written, for the shapes that are short
/// and common (names, numbers, applications, dots and operators); `None` for
/// the rest, which a message names by position. The elaborator holds no
/// source text, so this prints the syntax tree.
pub(crate) fn written(expr: &Expr) -> Option<String> {
    fn go(expr: &Expr, nested: bool) -> Option<String> {
        let wrap = |text: String| if nested { format!("({text})") } else { text };
        Some(match expr {
            Expr::Var(name) => name.text.clone(),
            Expr::Num(n, _) => n.to_string(),
            Expr::Field(e, name, _) => format!("{}.{}", go(e, true)?, name.text),
            Expr::App(f, x) => wrap(format!("{} {}", go(f, false)?, go(x, true)?)),
            Expr::Bracketed(e, _) => format!("({})", go(e, false)?),
            Expr::Binary(op, a, b, _) => {
                wrap(format!("{} {} {}", go(a, true)?, op.symbol(), go(b, true)?))
            }
            _ => return None,
        })
    }
    let text = go(expr, false)?;
    (text.chars().count() <= 60).then_some(text)
}

/// [`check_omega`]'s `arithmetic` itself, counted where the goal holds an
/// unknown the declaration will still settle (`queue::counted_search`).
fn omega_goal(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let Expr::Omega { facts, span } = expr else {
        unreachable!("only called on `arithmetic`")
    };
    let mut extra = Vec::new();
    for (i, fact) in facts.iter().enumerate() {
        if cx.e.decl.unlisted.borrow().contains(&fact.span()) {
            continue;
        }
        let (term, ty) = crate::Elaborator::settled_fact(cx, fact)?;
        extra.push(Extra {
            term,
            ty,
            name: format!("listed fact {}", i + 1),
            written: written(fact),
        });
    }
    let lib = Lib::new(cx, *span)?;
    let proof = crate::queue::counted_search(cx, expected, crate::queue::Search::Omega, |cx| {
        let prove = |cx: &mut Ctx| prove_with_chains(cx, &lib, expected, &extra, *span);
        let known = |cx: &mut Ctx| {
            knowing_products(
                cx,
                &lib,
                *span,
                |cx| {
                    let further = |cx: &mut Ctx| reading_further(cx, &lib, *span, prove);
                    taking_apart(cx, &lib, *span, further)
                },
                prove,
            )
        };
        let usual = |cx: &mut Ctx| {
            knowing_tests(cx, *span, facts, &extra, known, |cx, extra| {
                prove_with_chains(cx, &lib, expected, extra, *span)
            })
        };
        turning_multiples(cx, &lib, *span, expected, &extra, usual)
    })
    .or_else(|e| {
        if crate::undo::fatal(&e) {
            return Err(e);
        }
        // The enclosing `match` may check this arm again with its equation.
        cx.note_equation_wanted(&[expected]);
        let tried = with_unnamed_equations(cx, &lib, HINT_TRY, &extra, |cx, extra| {
            prove_with_chains(cx, &lib, expected, extra, *span)
        })?;
        Err(unnamed_note(cx, e, tried))
    })?;
    if extra.len() == facts.len() {
        note_redundant_items(cx, &lib, facts, &extra, &proof, expected, *span);
    }
    Ok(proof)
}

/// `arithmetic` as written: [`prove_reading_records`], and if that fails
/// with a search out of depth for its case splits, once more with chains of
/// them free ([`search::Limits::chains`]). The first try is the search
/// every earlier proof was found by, so a proof it finds stays as it was;
/// only a goal it gives up on is searched the second way. The second try is
/// held to [`HINT_TRY`], so that it never turns "not proved" into "out of
/// resources".
fn prove_with_chains(
    cx: &mut Ctx,
    lib: &Lib,
    expected: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Term> {
    lib.too_deep.set(false);
    let snapshot = crate::undo::Snapshot::take(cx);
    let first = match prove_reading_records(cx, lib, expected, extra, span) {
        Err(e) if !crate::undo::fatal(&e) && lib.too_deep.get() => e,
        settled => return settled,
    };
    // In the `t` of a `cases`, a failure tells it to go on splitting: the
    // second try waits for its last tries, so the cases it proves by
    // splitting keep their proofs.
    if crate::cases::left_to_last_try(cx) {
        return Err(first);
    }
    let tried = within_try(cx, HINT_TRY, |cx| {
        snapshot.restore(cx);
        lib.chains.set(true);
        prove_reading_records(cx, lib, expected, extra, span)
    });
    lib.chains.set(false);
    match tried {
        Some(result) => result,
        None => Err(first),
    }
}

/// `arithmetic` as written: [`prove_goal`] from the hypotheses and the
/// listed facts, and if that fails, once more with the proof fields of the
/// records in scope among the facts (`weight.ok` for a `weight: Weight`),
/// where there are any. The second failure is the one reported, so its
/// model is of values the records allow.
fn prove_reading_records(
    cx: &mut Ctx,
    lib: &Lib,
    expected: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Term> {
    let before = lib.record_fields.replace(false);
    let snapshot = crate::undo::Snapshot::take(cx);
    let result = match prove_goal(cx, lib, expected, extra, span) {
        Err(e) if !crate::undo::fatal(&e) => {
            with_records(cx, lib, expected, extra, span, snapshot, e)
        }
        settled => settled,
    };
    lib.record_fields.set(before);
    result
}

/// What reading the records in scope and searching with their fields may
/// take, for the second try of [`prove_reading_records`]. A record's field
/// can state something costly to compute that the goal has nothing to do
/// with, and a dozen records of a few disjunctions each multiply the
/// searches. The library's proofs that need a record take at most 90,000
/// steps each, for the whole declaration.
const RECORDS_TRY: Limits = Limits {
    work: 500_000,
    stack: 4 * 1024 * 1024,
    size: 100_000,
    frames: 10_000,
    native_frames: 10_000,
};

/// What one retry of [`note_redundant_items`] may take: enough for any
/// search but the largest, for which the hint isn't worth another.
const HINT_TRY: Limits = Limits {
    work: 10_000_000,
    ..RECORDS_TRY
};

/// The limits of one more try of a proof that may take `work` steps.
pub(crate) fn try_limits(work: u64) -> Limits {
    Limits {
        work,
        ..RECORDS_TRY
    }
}

/// The second try of [`prove_reading_records`], after `first`, undone by
/// `snapshot`: within [`RECORDS_TRY`], and `first` again if that isn't
/// enough, so that a record in scope never turns "not proved" into "out of
/// resources", which would stop what tries `arithmetic` among other ways.
fn with_records(
    cx: &mut Ctx,
    lib: &Lib,
    expected: &Value,
    extra: &[Extra],
    span: Span,
    snapshot: crate::undo::Snapshot,
    first: Diagnostic,
) -> Result<Term> {
    let tried = within_try(cx, RECORDS_TRY, |cx| {
        if !records_have_facts(cx, lib)? {
            return Ok(None);
        }
        snapshot.restore(cx);
        lib.record_fields.set(true);
        prove_goal(cx, lib, expected, extra, span).map(Some)
    });
    match tried {
        Some(Ok(Some(proof))) => Ok(proof),
        Some(Ok(None)) => Err(first),
        Some(Err(e)) => Err(e),
        None => Err(first.with_note(
            "`arithmetic` also tried the proof fields of the records in scope, and gave up: that \
             took too much work; name a field it needs (`let ok := weight.ok`) or list it \
             (`arithmetic [weight.ok]`)",
        )),
    }
}

/// `f` within `limits`; `None` if that isn't enough, unless what ran
/// out is the declaration's own (its stack, its time).
pub(crate) fn within_try<T>(
    cx: &mut Ctx,
    limits: Limits,
    f: impl FnOnce(&mut Ctx) -> Result<T>,
) -> Option<Result<T>> {
    let g = cx.g();
    let budget = &g.machine.budget;
    let ran_out_in = budget.take_ran_out_in();
    let result = {
        let _attempt = budget.attempt(limits);
        f(cx)
    };
    budget.set_ran_out_in(ran_out_in);
    match result {
        Err(e) if e.is_resource() && budget.exhausted().is_none() => {
            crate::undo::recovered(cx);
            None
        }
        result => Some(result),
    }
}

/// Whether `item` of an `arithmetic [...]` is written as something
/// `arithmetic` reads from scope without being told: a local's name, or a
/// field of a local that is a record holding data (`weight.ok`,
/// `parcel.weight.ok`; [`Reader::read_record`]). Not a field of a proof
/// (`both.left`) or a function written with a dot (`e.read`): those aren't
/// read, and trying each without them would double their cost.
fn read_from_scope(cx: &Ctx, item: &Expr) -> Result<bool> {
    let mut outer = item;
    let mut first_field = None;
    while let Expr::Field(inner, field, _) = outer {
        first_field = Some(field);
        outer = inner;
    }
    let Expr::Var(root) = outer else {
        return Ok(false);
    };
    let Some(level) = cx.lookup(&root.text) else {
        return Ok(false);
    };
    let Some(field) = first_field else {
        return Ok(true);
    };
    let g = cx.g();
    let Value::Data(d, _) = force(&g, cx.types[level].clone())? else {
        return Ok(false);
    };
    let data = g.data(d);
    Ok(match data.ctors() {
        [ctor] => {
            data.eta()
                && data.sort() != stitchwort_core::Sort::Prop
                && ctor.fields.iter().any(|(name, _)| **name == *field.text)
        }
        _ => false,
    })
}

/// The most items of one `arithmetic [...]` the lint tries dropping one at
/// a time, once dropping all of the plain names together has failed.
const REDUNDANT_ONE_BY_ONE: usize = 3;

/// For `L-ARITHMETIC-REDUNDANT`: which plain names listed in `arithmetic
/// [...]`, and fields of them (items that are a local in scope or a field
/// of one, so a hypothesis or a record's proof field `arithmetic` reads
/// anyway) the tactic proves the goal without. Dropping all of them
/// together is tried first, and so costs one more search at most; only when
/// that fails, and there are at most [`REDUNDANT_ONE_BY_ONE`] of them, is each
/// dropped in turn, on top of the ones already dropped, so that the items
/// found can all go together. Every retry is undone, and is held to
/// [`HINT_TRY`]: whatever a retry meets, it only means the item stays.
///
/// And which of the lemmas' calls listed there the finished `proof` never
/// mentions ([`mentions`]): those are dropped together in one search more, on
/// top of the names. Where the proof mentions them all there is none to pay.
fn note_redundant_items(
    cx: &mut Ctx,
    lib: &Lib,
    facts: &[Expr],
    extra: &[Extra],
    proof: &Term,
    expected: &Value,
    span: Span,
) {
    if !cx.e.records_lint_facts() {
        return;
    }
    let names: Vec<usize> = (0..facts.len())
        .filter(|&i| {
            matches!(
                within_try(cx, HINT_TRY, |cx| read_from_scope(cx, &facts[i])),
                Some(Ok(true))
            )
        })
        .collect();
    let lemmas: Vec<usize> = (0..facts.len())
        .filter(|i| !names.contains(i) && matches!(extra[*i].term.spine().0, Term::Def(_)))
        .collect();
    let unused: Vec<usize> = (lemmas.iter().copied())
        .filter(|&i| !mentions(proof, &extra[i].term))
        .collect();
    if names.is_empty() && lemmas.is_empty() {
        return;
    }
    let without = |cx: &mut Ctx, dropped: &[usize]| -> bool {
        let kept: Vec<Extra> = extra
            .iter()
            .enumerate()
            .filter(|(i, _)| !dropped.contains(i))
            .map(|(_, e)| e.clone())
            .collect();
        let result = crate::undo::only_to_say(cx, |cx| {
            within_try(cx, HINT_TRY, |cx| {
                prove_reading_records(cx, lib, expected, &kept, span)
            })
        });
        matches!(result, Some(Ok(_)))
    };
    let mut redundant: Vec<usize> = Vec::new();
    if !names.is_empty() && without(cx, &names) {
        redundant = names.clone();
    } else if names.len() <= REDUNDANT_ONE_BY_ONE && names.len() > 1 {
        for &i in &names {
            let mut trial = redundant.clone();
            trial.push(i);
            if without(cx, &trial) {
                redundant = trial;
            }
        }
    }
    for &i in &names {
        cx.e.note_lint_arithmetic_item(facts[i].span(), redundant.contains(&i));
    }
    let all: Vec<usize> = redundant.iter().chain(&unused).copied().collect();
    let droppable = !unused.is_empty() && without(cx, &all);
    for &i in &lemmas {
        let unused = droppable && unused.contains(&i);
        cx.e.note_lint_arithmetic_lemma(facts[i].span(), unused);
    }
}

/// Whether `fact`, a call of a lemma, is somewhere in `proof`, made in the
/// same context.
fn mentions(proof: &Term, fact: &Term) -> bool {
    let Term::Def(lemma) = fact.spine().0 else {
        return true;
    };
    proof.subterms().any(|(part, under)| {
        matches!(part.spine().0, Term::Def(d) if d == lemma)
            && crate::matching::same_shifted(fact, part, under, 0)
    })
}

/// `arithmetic` as a step of another tactic (`byFacts`): a proof of `goal`
/// from the facts in scope, if `goal` is arithmetic `arithmetic` reads
/// directly (not any goal by contradiction), and `None` if it isn't, if
/// `arithmetic` can't prove it, or if its library isn't loaded. It reads
/// ranges too if `ranges`: a goal `x ∈ a ..< b`, and what is known not to be
/// in one ([`Further`]). `left` says whether there was one that it didn't
/// read.
pub(crate) fn prove_premise(
    cx: &mut Ctx,
    goal: &Value,
    span: Span,
    ranges: bool,
    left: &mut Left,
) -> Result<Option<Term>> {
    let set = |lib: &mut Lib| reading_ranges(lib, ranges);
    prove_premise_within(cx, goal, span, search::LIMITS, set, &[], left)
}

/// What a try for `auto` or `byFacts` that found no proof has left.
#[derive(Clone, Copy, Default)]
pub(crate) struct Left {
    /// It gave up at one of its limits.
    pub(crate) cut_short: bool,
    /// The goal or a fact is about a range, and wasn't read as its bounds.
    pub(crate) range: bool,
}

fn reading_ranges(lib: &mut Lib, ranges: bool) {
    if ranges {
        lib.further.set(Further::Read);
    }
}

/// [`prove_premise`] for a premise of a `rewrite` rule left unknown
/// (`rewrite.rs`, `discharge`), without what the arms above a catch-all say.
/// `rewrite repeatedly` skips a rule whose premise isn't proved, so proving
/// more premises makes it rewrite more, and a goal that a hypothesis closed as
/// it was left would no longer close. With `arms`, with them: a later try of a
/// `rewrite` that fails for such a premise. `chains` says whether a failure may
/// be followed by [`chains_further`].
pub(crate) fn prove_rule_premise(
    cx: &mut Ctx,
    goal: &Value,
    span: Span,
    arms: bool,
    chains: bool,
) -> Result<Option<Term>> {
    let set = |lib: &mut Lib| {
        lib.arms = arms;
        lib.chains_further = chains;
    };
    let mut left = Left::default();
    prove_premise_within(cx, goal, span, search::LIMITS, set, &[], &mut left)
}

/// The most steps of [`chains_further`]: seven facts `x ≠ 0` take under
/// 100,000.
const CHAINS_TRY: u64 = 2_000_000;

/// `goal` once more, after a search that ran out of depth for its case splits,
/// with chains of them free ([`search::Limits::chains`]), for what tries
/// `arithmetic` among other ways (SW-8016). `arithmetic` as written does so at
/// once ([`prove_with_chains`]); here a failure tells what is around it to go
/// on another way, so it is only where the definition fails without
/// ([`crate::further::Checks::allowed_alone`]). What the failed search did has
/// been undone.
fn chains_further(
    cx: &mut Ctx,
    lib: &Lib,
    goal: &Value,
    facts: &[Extra],
    at: Span,
) -> Result<Option<Term>> {
    if !lib.too_deep.get() {
        return Ok(None);
    }
    let total = crate::known_arms::steps(cx.e);
    let Some(steps) = (cx.e.decl.further).allowed_alone(at, total, CHAINS_TRY) else {
        return Ok(None);
    };
    let snapshot = crate::undo::Snapshot::take(cx);
    let before = cx.g().machine.budget.total_work();
    lib.chains.set(true);
    let tried = within_try(cx, try_limits(steps), |cx| {
        prove_goal(cx, lib, goal, facts, at)
    });
    lib.chains.set(false);
    let took = cx.g().machine.budget.total_work() - before;
    (cx.e.decl.further).tried(at, matches!(tried, Some(Ok(_))), took);
    match tried {
        Some(Ok(proof)) => return Ok(Some(proof)),
        Some(Err(e)) if crate::undo::fatal(&e) => return Err(e),
        Some(Err(_)) => {}
        None => cx.e.decl.further.ran_out(),
    }
    snapshot.restore(cx);
    Ok(None)
}

/// The search limits of `arithmetic` for an `auto` argument: smaller than those
/// of `arithmetic` written out, since `auto` tries it on every goal it can't
/// decide otherwise.
const AUTO_LIMITS: search::Limits = search::Limits {
    rows: 2_000,
    depth: 2,
    splits: 2,
    chains: false,
    settle: false,
    chain: search::CHAIN,
};

/// `arithmetic` for an `auto` argument nothing else proves (`auto.rs`): as
/// [`prove_premise`], within [`AUTO_LIMITS`], and from `facts` too, proofs
/// with their types. It reads ranges if `ranges`, as [`prove_premise`] does.
pub(crate) fn prove_for_auto(
    cx: &mut Ctx,
    goal: &Value,
    span: Span,
    facts: Vec<(Term, Value)>,
    ranges: bool,
    left: &mut Left,
) -> Result<Option<Term>> {
    let facts: Vec<Extra> = (facts.into_iter())
        .map(|(term, ty)| Extra {
            term,
            ty,
            name: "the size of a list's member".to_string(),
            written: None,
        })
        .collect();
    prove_premise_within(
        cx,
        goal,
        span,
        AUTO_LIMITS,
        |lib| {
            lib.auto_goal = Some(goal.clone());
            lib.chains_further = true;
            reading_ranges(lib, ranges);
        },
        &facts,
        left,
    )
}

/// Whether `arithmetic` written out would prove `goal`, which
/// [`prove_for_auto`] gave up on at its limits: for a message, so what it did
/// is undone, and more work than [`HINT_TRY`] is "no".
pub(crate) fn proves_written_out(cx: &mut Ctx, goal: &Value, span: Span) -> Result<bool> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let tried = within_try(cx, HINT_TRY, |cx| {
        prove_premise(cx, goal, span, true, &mut Left::default())
    });
    snapshot.restore(cx);
    match tried {
        Some(proof) => Ok(proof?.is_some()),
        None => Ok(false),
    }
}

fn prove_premise_within(
    cx: &mut Ctx,
    goal: &Value,
    span: Span,
    limits: search::Limits,
    set: impl FnOnce(&mut Lib),
    facts: &[Extra],
    left: &mut Left,
) -> Result<Option<Term>> {
    // One that computes to `a = a`, such as `2 <= 2`.
    if let Value::Eq(_, l, r) = force(&cx.g(), goal.clone())?
        && conv(&cx.g(), cx.level(), &l, &r)?
    {
        return Ok(Some(Term::Refl));
    }
    let Ok(mut lib) = Lib::new(cx, span) else {
        return Ok(None);
    };
    lib.limits = limits;
    set(&mut lib);
    if !is_arithmetic(cx, &lib, goal)? {
        // `Void` is asked for only from a fact about a range.
        if !is_range_member(cx, goal)? && !is_data(cx, goal, lib.void)? {
            return Ok(None);
        }
        if lib.further.get() != Further::Read {
            left.range = true;
            return Ok(None);
        }
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    match prove_goal(cx, &lib, goal, facts, span) {
        Ok(proof) => Ok(Some(proof)),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => {
            left.cut_short = lib.cut_short.get();
            left.range |= lib.range_unread.get();
            snapshot.restore(cx);
            match lib.chains_further {
                true => chains_further(cx, &lib, goal, facts, span),
                false => Ok(None),
            }
        }
    }
}

/// Whether `goal` is of a form that [`prove_for_auto`] tries.
fn is_arithmetic(cx: &Ctx, lib: &Lib, goal: &Value) -> Result<bool> {
    Ok(match force(&cx.g(), goal.clone())? {
        Value::Eq(ty, l, r) if is_data(cx, &ty, lib.bool)? => {
            (is_ctor(cx, &r, lib.tru)? || is_ctor(cx, &r, lib.fls)?)
                && bool_form(cx, lib, &l)?.is_some()
        }
        Value::Eq(ty, _, _) => {
            is_data(cx, &ty, lib.nat)?
                || is_data(cx, &ty, lib.int)?
                || new_type_base(cx, lib, &ty)?.is_some()
        }
        Value::Data(d, params) => {
            (d == lib.and && params.len() == 2)
                || crate::decreasing::lex_parts_of(&cx.g(), d, params.len()).is_some()
        }
        other => {
            negated(cx, lib, &other)?.is_some()
                || match &lib.ranges {
                    Some(ranges) => ranges
                        .parts(cx, &other)?
                        .is_some_and(|(kind, _)| !matches!(kind, RangeKind::Step)),
                    None => false,
                }
        }
    })
}

/// `goal`, a disjunction of what [`prove_for_auto`] tries, as that would prove
/// it, within `steps`: `None` too where it isn't one or ran out.
pub(crate) fn prove_either_for_auto(
    cx: &mut Ctx,
    goal: &Value,
    span: Span,
    steps: u64,
) -> Result<Option<Term>> {
    let Ok(mut lib) = Lib::new(cx, span) else {
        return Ok(None);
    };
    let mut sides = vec![goal.clone()];
    while let Some(side) = sides.pop() {
        match force(&cx.g(), side.clone())? {
            Value::Data(d, params) if d == lib.or => sides.extend(params.iter().cloned()),
            _ if is_arithmetic(cx, &lib, &side)? => {}
            _ => return Ok(None),
        }
    }
    lib.limits = AUTO_LIMITS;
    lib.auto_goal = Some(goal.clone());
    let snapshot = crate::undo::Snapshot::take(cx);
    let tried = within_try(cx, try_limits(steps), |cx| {
        prove_goal(cx, &lib, goal, &[], span)
    });
    match tried {
        Some(Ok(proof)) => return Ok(Some(proof)),
        Some(Err(e)) if crate::undo::fatal(&e) => return Err(e),
        Some(Err(_)) => {}
        None => cx.e.decl.further.ran_out(),
    }
    snapshot.restore(cx);
    Ok(None)
}

/// Whether [`prove_for_auto`], reading ranges, has anything to try for `goal`:
/// not where `arithmetic`'s library isn't loaded.
pub(crate) fn tries_for_auto(cx: &Ctx, goal: &Value, span: Span) -> Result<bool> {
    let Ok(lib) = Lib::new(cx, span) else {
        return Ok(false);
    };
    Ok(
        is_arithmetic(cx, &lib, goal)?
            || is_range_member(cx, goal)?
            || is_data(cx, goal, lib.void)?,
    )
}

/// What is known of a goal that is a membership in a range ([`in_range`]).
pub(crate) struct InRange {
    /// Whether the value is in it, where it is a number.
    pub(crate) holds: Option<bool>,
    /// The value and the range, for a message: `0` and `1 ..= 1000`.
    pub(crate) value: String,
    pub(crate) range: String,
}

/// `goal`, if it is a membership in a range of more numbers than are taken one
/// by one ([`library::WRITTEN_OUT`]). A decision of the disjunction that it
/// computes to is one test for each number, and its cost grows with their
/// cube.
///
/// With `short`, one of fewer too.
pub(crate) fn in_range(cx: &Ctx, goal: &Value, span: Span, short: bool) -> Result<Option<InRange>> {
    if !short && !is_long_disjunction(cx, goal)? {
        return Ok(None);
    }
    let Ok(lib) = Lib::new(cx, span) else {
        return Ok(None);
    };
    let Some(ranges) = &lib.ranges else {
        return Ok(None);
    };
    let Some((_, args)) = ranges.computed_parts(cx, &lib, goal, short)? else {
        return Ok(None);
    };
    let [(_, x), (_, from), (_, to)] = &args[..] else {
        return Ok(None);
    };
    let number =
        |v: &Value| -> Result<Option<i128>> { Ok(whole_number(cx, &lib, v)?.map(|(_, n)| n)) };
    let (Some(first), Some(end)) = (number(from)?, number(to)?) else {
        return Ok(None);
    };
    Ok(Some(InRange {
        holds: number(x)?.map(|n| first <= n && n < end),
        value: cx.show(x),
        range: format!("{first} ..= {}", end - 1),
    }))
}

/// `goal`, a membership in a range, by the proof that `prove` gives of its two
/// bounds: `None` if it isn't one, or there is no such proof.
pub(crate) fn prove_by_bounds(
    cx: &mut Ctx,
    goal: &Value,
    span: Span,
    prove: impl FnOnce(&mut Ctx, &Value) -> Result<Option<Term>>,
) -> Result<Option<Term>> {
    let Ok(lib) = Lib::new(cx, span) else {
        return Ok(None);
    };
    let Some(ranges) = &lib.ranges else {
        return Ok(None);
    };
    let found = match ranges.parts(cx, goal)? {
        None => ranges.named_parts(cx, goal)?,
        found => found,
    };
    let Some((kind, mut args)) = found.filter(|(kind, _)| !matches!(kind, RangeKind::Step)) else {
        return Ok(None);
    };
    let which = ranges.of(kind);
    let (_, ty) = lemma(cx, which, &args)?;
    let Value::Pi(_, _, bounds, _, _) = force(&cx.g(), ty)? else {
        unreachable!("a range lemma takes the bounds")
    };
    let Some(proof) = prove(cx, &bounds)? else {
        return Ok(None);
    };
    args.push((proof, (*bounds).clone()));
    Ok(Some(lemma(cx, which, &args)?.0))
}

/// Whether `goal` computes to a disjunction of more than
/// [`library::WRITTEN_OUT`] propositions.
pub(crate) fn is_long_disjunction(cx: &Ctx, goal: &Value) -> Result<bool> {
    let g = cx.g();
    let or = builtin_data(cx, Builtin::Or)?;
    let mut rest = force(&g, goal.clone())?;
    for _ in 0..=WRITTEN_OUT {
        rest = match &rest {
            Value::Data(d, params) if *d == or && params.len() == 2 => {
                force(&g, params[1].clone())?
            }
            _ => return Ok(false),
        };
    }
    Ok(true)
}

/// Whether `goal`, as written, is `x ∈ xs` with `xs` a range or a name for
/// one.
pub(crate) fn is_range_member(cx: &Ctx, goal: &Value) -> Result<bool> {
    let Value::Call(id, ..) = goal else {
        return Ok(false);
    };
    if !cx.g().env.registry().is_def(Builtin::ListMem, *id) {
        return Ok(false);
    }
    let Some(ranges) = Ranges::new(cx) else {
        return Ok(false);
    };
    let found = match ranges.parts(cx, goal)? {
        None => ranges.named_parts(cx, goal)?,
        found => found,
    };
    Ok(found.is_some_and(|(kind, _)| !matches!(kind, RangeKind::Step)))
}

/// A goal `x ∈ xs` or `x ∉ xs` with `xs` a long range.
pub(crate) struct LongRange {
    /// `x ∈ xs`.
    pub(crate) member: Value,
    pub(crate) refuted: bool,
}

/// `goal`, as written, if it is `x ∈ xs` or `x ∉ xs` with `xs` a range (or a
/// name for one) of so many numbers that taking the membership for the
/// disjunction it computes to, one equation for each, costs far more than
/// its bounds.
pub(crate) fn long_range(cx: &Ctx, goal: &Value) -> Result<Option<LongRange>> {
    let member = match goal {
        Value::Call(id, spine, _) if cx.g().env.registry().is_def(Builtin::Not, *id) => {
            match &stitchwort_core::value::call_args(spine)[..] {
                [(p, _)] => p.clone(),
                _ => return Ok(None),
            }
        }
        Value::Pi(_, Icit::Explicit, dom, cod, _) => {
            let result = cod.apply(&cx.g(), cx.fresh_var(dom))?;
            if !is_data(cx, &result, builtin_data(cx, Builtin::Void)?)? {
                return Ok(None);
            }
            (**dom).clone()
        }
        _ => goal.clone(),
    };
    if !is_range_member(cx, &member)? {
        return Ok(None);
    }
    let refuted = !is_range_member(cx, goal)?;
    Ok(is_long_disjunction(cx, &member)?.then_some(LongRange { member, refuted }))
}

/// `arithmetic` at a case `cases` can't split further (`cases.rs`): a proof of
/// `goal` from the facts in scope, arithmetic or by refuting them, or `None`
/// if `arithmetic` can't find one or its library isn't loaded. Nothing it tried is
/// kept when it fails, but for a note that an enclosing `match`'s equation
/// would have proved it ([`with_unnamed_equations`]).
pub(crate) fn prove_case(cx: &mut Ctx, goal: &Value, span: Span) -> Result<Option<Term>> {
    let Ok(lib) = Lib::new(cx, span) else {
        return Ok(None);
    };
    let snapshot = crate::undo::Snapshot::take(cx);
    match prove_goal(cx, &lib, goal, &[], span) {
        Ok(proof) => Ok(Some(proof)),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => {
            snapshot.restore(cx);
            if let Some(proof) = chains_further(cx, &lib, goal, &[], span)? {
                return Ok(Some(proof));
            }
            with_unnamed_equations(cx, &lib, RECORDS_TRY, &[], |cx, extra| {
                prove_goal(cx, &lib, goal, extra, span)
            })?;
            Ok(None)
        }
    }
}

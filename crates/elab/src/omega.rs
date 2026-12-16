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
//! left folded as the call when `x` is a variable (`native::folds_mul`) and
//! otherwise computed to `x + (x + … + 0)`, whose copies are found by
//! reading them back with calls folded, also when `x` is a sum, so `x` is
//! quoted once. Past [`MUL_LEFT_LIMIT`] a computed `k * x` is the copies
//! past the limit as sums around `MulLeft limit x`, and a folded one is
//! refused. `a - b`, `Nat.max a b` and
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
    "Std.Decidable.toBoolOfNot",
    "Std.Decidable.notNotOf",
    "Std.Nat.max",
    "Std.Nat.min",
    "Std.Nat.mulComm",
    "Std.Nat.divFuelLe",
    "Std.Nat.divFuelBound",
    "Std.Nat.divFuelZero",
    "Std.Nat.leAddLeft",
    "Std.Int.mulComm",
    "Std.Int.divAddMod",
    "Std.Int.modNonneg",
    "Std.Int.modLtAbs",
    "Std.Int.natAbsDichotomy",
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
        prove_goal(cx, &lib, expected, &extra, *span)
    })
    .inspect_err(|_| {
        // The enclosing `match` may check this arm again with its equation.
        cx.note_equation_wanted(&[expected]);
    })?;
    note_redundant_items(cx, &lib, facts, &extra, expected, *span)?;
    Ok(proof)
}

/// The most items of one `arithmetic [...]` the lint tries dropping one at
/// a time, once dropping all of the plain names together has failed.
const REDUNDANT_ONE_BY_ONE: usize = 3;

/// For `L-ARITHMETIC-REDUNDANT`: which plain names listed in `arithmetic
/// [...]` (items that are a local in scope, so a hypothesis `arithmetic`
/// reads anyway) the tactic proves the goal without. Dropping all of them
/// together is tried first, and so costs one more search at most; only when
/// that fails, and there are at most [`REDUNDANT_ONE_BY_ONE`] of them, is each
/// dropped in turn, on top of the ones already dropped, so that the items
/// found can all go together. Every retry is undone.
fn note_redundant_items(
    cx: &mut Ctx,
    lib: &Lib,
    facts: &[Expr],
    extra: &[Extra],
    expected: &Value,
    span: Span,
) -> Result<()> {
    if !cx.e.records_lint_facts() {
        return Ok(());
    }
    let names: Vec<usize> = facts
        .iter()
        .enumerate()
        .filter(|(_, f)| matches!(f, Expr::Var(n) if cx.lookup(&n.text).is_some()))
        .map(|(i, _)| i)
        .collect();
    if names.is_empty() {
        return Ok(());
    }
    let without = |cx: &mut Ctx, dropped: &[usize]| -> Result<bool> {
        let kept: Vec<Extra> = extra
            .iter()
            .enumerate()
            .filter(|(i, _)| !dropped.contains(i))
            .map(|(_, e)| e.clone())
            .collect();
        let snapshot = crate::undo::Snapshot::take(cx);
        let result = prove_goal(cx, lib, expected, &kept, span);
        snapshot.restore(cx);
        match result {
            Ok(_) => Ok(true),
            Err(e) if crate::undo::fatal(&e) => Err(e),
            Err(_) => Ok(false),
        }
    };
    let mut redundant: Vec<usize> = Vec::new();
    if without(cx, &names)? {
        redundant = names.clone();
    } else if names.len() <= REDUNDANT_ONE_BY_ONE && names.len() > 1 {
        for &i in &names {
            let mut trial = redundant.clone();
            trial.push(i);
            if without(cx, &trial)? {
                redundant = trial;
            }
        }
    }
    for &i in &names {
        cx.e.note_lint_arithmetic_item(facts[i].span(), redundant.contains(&i));
    }
    Ok(())
}

/// `arithmetic` for a premise of a `rewrite` rule left unknown (`rewrite.rs`,
/// `discharge`): a proof of `goal` from the facts in scope, if `goal` is
/// arithmetic `arithmetic` reads directly (not any goal by contradiction), and
/// `None` if it isn't, if `arithmetic` can't prove it, or if its library isn't
/// loaded.
pub(crate) fn prove_premise(cx: &mut Ctx, goal: &Value, span: Span) -> Result<Option<Term>> {
    prove_premise_within(cx, goal, span, search::LIMITS)
}

/// The search limits of `arithmetic` for an `auto` argument: smaller than those
/// of `arithmetic` written out, since `auto` tries it on every goal it can't
/// decide otherwise.
const AUTO_LIMITS: search::Limits = search::Limits {
    rows: 2_000,
    depth: 2,
    splits: 2,
};

/// `arithmetic` for an `auto` argument nothing else proves (`auto.rs`): as
/// [`prove_premise`], within [`AUTO_LIMITS`].
pub(crate) fn prove_for_auto(cx: &mut Ctx, goal: &Value, span: Span) -> Result<Option<Term>> {
    prove_premise_within(cx, goal, span, AUTO_LIMITS)
}

fn prove_premise_within(
    cx: &mut Ctx,
    goal: &Value,
    span: Span,
    limits: search::Limits,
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
    let arithmetic = match force(&cx.g(), goal.clone())? {
        Value::Eq(ty, l, r) if is_data(cx, &ty, lib.bool)? => {
            (is_ctor(cx, &r, lib.tru)? || is_ctor(cx, &r, lib.fls)?)
                && bool_form(cx, &lib, &l)?.is_some()
        }
        Value::Eq(ty, _, _) => {
            is_data(cx, &ty, lib.nat)?
                || is_data(cx, &ty, lib.int)?
                || new_type_base(cx, &lib, &ty)?.is_some()
        }
        Value::Data(d, params) => {
            (d == lib.and && params.len() == 2)
                || crate::decreasing::lex_parts_of(&cx.g(), d, params.len()).is_some()
        }
        other => {
            negated(cx, &lib, &other)?.is_some()
                || match &lib.ranges {
                    Some(ranges) => ranges
                        .parts(cx, &other)?
                        .is_some_and(|(kind, _)| !matches!(kind, RangeKind::Step)),
                    None => false,
                }
        }
    };
    if !arithmetic {
        return Ok(None);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    match prove_goal(cx, &lib, goal, &[], span) {
        Ok(proof) => Ok(Some(proof)),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => {
            snapshot.restore(cx);
            Ok(None)
        }
    }
}

/// `arithmetic` at a case `cases` can't split further (`cases.rs`): a proof of
/// `goal` from the facts in scope, arithmetic or by refuting them, or `None`
/// if `arithmetic` can't find one or its library isn't loaded. Nothing it tried is
/// kept when it fails.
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
            Ok(None)
        }
    }
}

/// A fact given by term (`arithmetic [e]`), elaborated in the context of the
/// `arithmetic`.
#[derive(Clone)]
struct Extra {
    term: Term,
    ty: Value,
    name: String,
    /// The fact as the program wrote it, when [`written`] can say.
    written: Option<String>,
}

/// The definitions and constructors the proof is made of.
struct Lib {
    prove: DefId,
    prove_eq: DefId,
    prove_int_eq: DefId,
    check: DefId,
    fact_holds: DefId,
    leq_false: DefId,
    leq_false_of_less: DefId,
    and_left: DefId,
    and_right: DefId,
    and_intro: DefId,
    false_of_not_true: DefId,
    inspect: DefId,
    or_elim: DefId,
    or_left: DefId,
    or_right: DefId,
    or_false_left: DefId,
    or_false_right: DefId,
    or_false_intro: DefId,
    and_false_elim: DefId,
    and_false_left: DefId,
    and_false_right: DefId,
    not_true: DefId,
    not_false: DefId,
    not_of_false: DefId,
    not_of_true: DefId,
    prop_or_elim: DefId,
    decidable: DataId,
    refute: DefId,
    decidable_not: DefId,
    not_not_of: DefId,
    to_bool_of_not: DefId,
    and_fst: DefId,
    and_snd: DefId,
    mk_env: (DataId, usize),
    nv: (DataId, usize),
    nlit: (DataId, usize),
    nadd: (DataId, usize),
    nsucc: (DataId, usize),
    mul_left: (DataId, usize),
    mul_right: (DataId, usize),
    iv: (DataId, usize),
    iof_nat: (DataId, usize),
    ineg_succ: (DataId, usize),
    iadd: (DataId, usize),
    ineg: (DataId, usize),
    imul_left: (DataId, usize),
    imul_right: (DataId, usize),
    isub_nat: (DataId, usize),
    fle: (DataId, usize),
    feq: (DataId, usize),
    fnotle: (DataId, usize),
    fsub: (DataId, usize),
    fmax: (DataId, usize),
    fmin: (DataId, usize),
    fne: (DataId, usize),
    file: (DataId, usize),
    finotle: (DataId, usize),
    filt: (DataId, usize),
    finotlt: (DataId, usize),
    fieq: (DataId, usize),
    fine: (DataId, usize),
    gle: (DataId, usize),
    gvoid: (DataId, usize),
    gile: (DataId, usize),
    gilt: (DataId, usize),
    ginotle: (DataId, usize),
    ginotlt: (DataId, usize),
    mk_row: (DataId, usize),
    input: (DataId, usize),
    neg_goal: (DataId, usize),
    nat_nonneg: (DataId, usize),
    combine: (DataId, usize),
    divide: (DataId, usize),
    close: (DataId, usize),
    then: (DataId, usize),
    split: (DataId, usize),
    cases: (DataId, usize),
    max: DefId,
    min: DefId,
    mul_comm: DefId,
    div_fuel_le: DefId,
    div_fuel_bound: DefId,
    div_fuel_zero: DefId,
    int_mul_comm: DefId,
    int_div_add_mod: DefId,
    int_mod_nonneg: DefId,
    int_mod_lt_abs: DefId,
    int_ne_zero: DefId,
    nat_abs_dichotomy: DefId,
    succ_not_zero: DefId,
    le_refl: DefId,
    le_add_left: DefId,
    // The core's.
    leq: DefId,
    sub: DefId,
    nat_equal: DefId,
    equal_sound: DefId,
    equal_false: DefId,
    exfalso: DefId,
    absurd: DefId,
    add: DefId,
    mul: DefId,
    div: DefId,
    div_fuel: DefId,
    div_step: DefId,
    ite: DefId,
    /// What `Decidable.elim` computes to (`crate::carry::elim_helper`).
    elim_helper: Option<DefId>,
    to_bool: DefId,
    nat_dec_eq: DefId,
    int_dec_eq: DefId,
    not: DefId,
    cong: DefId,
    bool_not: DefId,
    less_than: DefId,
    int_add: DefId,
    int_neg: DefId,
    int_mul: DefId,
    int_div: DefId,
    int_mod: DefId,
    nat_abs: DefId,
    int_leq: DefId,
    int_less: DefId,
    sub_nat_nat: DefId,
    sub_nat_nat_from: DefId,
    nat: DataId,
    int: DataId,
    bool: DataId,
    void: DataId,
    and: DataId,
    or: DataId,
    unit: DataId,
    tru: (DataId, usize),
    fls: (DataId, usize),
    nil: (DataId, usize),
    cons: (DataId, usize),
    mk_pair: (DataId, usize),
    of_nat: (DataId, usize),
    neg_succ: (DataId, usize),
    succ: (DataId, usize),
    /// How far the search may go.
    limits: search::Limits,
    /// The range lemmas, when the list library is loaded.
    ranges: Option<Ranges>,
}

/// What reads `x ∈ a ..< b` as `a ≤ x < b` and back.
struct Ranges {
    mem: DefId,
    /// What `Mem` unfolds to, `Any (y => y = x) xs`, which is how a goal arrives.
    any: DefId,
    range: DefId,
    range_from: DefId,
    /// `List.memRangeBounds x a b (m: x ∈ a ..< b): a ≤ x < b`.
    bounds: DefId,
    /// `List.memRangeOf x a b (h: a ≤ x < b): x ∈ a ..< b`.
    of: DefId,
    /// `List.memRangeFrom x c s (m: x ∈ List.rangeFrom c s): s ≤ x < s + c`.
    from_bounds: DefId,
    /// `List.memRangeFromOf x c s (h: s ≤ x < s + c): x ∈ List.rangeFrom c s`.
    from_of: DefId,
    /// The `Int` range's three, when its file is loaded.
    int: Option<IntRanges>,
    /// The stepped range's bounds lemma, when `List/Stride.sw` is loaded.
    step: Option<StepRanges>,
}

/// `List.stepRange`, and the lemma reading `x ∈ List.stepRange a b p` as `a ≤ x < b`.
/// Only that direction: the bounds don't give membership, the step's own
/// condition is also needed.
struct StepRanges {
    range: DefId,
    /// `List.memStepRangeBounds x a b p (m: x ∈ List.stepRange a b p): a ≤ x < b`.
    bounds: DefId,
}

/// `Int.range`, and the lemmas reading `x ∈ Int.range a b` as its bounds.
struct IntRanges {
    range: DefId,
    /// `Int.memRangeBounds x a b (m: x ∈ Int.range a b): a ≤ x < b`.
    bounds: DefId,
    /// `Int.memRangeOf x a b (h: a ≤ x < b): x ∈ Int.range a b`.
    of: DefId,
    range_from: DefId,
    /// `Int.memRangeFrom x c s (m: x ∈ Int.rangeFrom c s): s ≤ x < s + c.toInt`.
    from_bounds: DefId,
    /// `Int.memRangeFromOf x c s (h: s ≤ x < s + c.toInt): x ∈ Int.rangeFrom c s`.
    from_of: DefId,
}

impl Ranges {
    fn new(cx: &Ctx) -> Option<Ranges> {
        let def = |key: &str| match cx.e.named(key) {
            Some((Global::Def(id), _)) => Some(*id),
            _ => None,
        };
        Some(Ranges {
            mem: def("Std.List.Mem")?,
            any: def("Std.List.Any")?,
            range: def("Std.List.range")?,
            range_from: def("Std.List.rangeFrom")?,
            bounds: def("Std.List.memRangeBounds")?,
            of: def("Std.List.memRangeOf")?,
            from_bounds: def("Std.List.memRangeFrom")?,
            from_of: def("Std.List.memRangeFromOf")?,
            int: (|| {
                Some(IntRanges {
                    range: def("Std.Int.range")?,
                    bounds: def("Std.Int.memRangeBounds")?,
                    of: def("Std.Int.memRangeOf")?,
                    range_from: def("Std.Int.rangeFrom")?,
                    from_bounds: def("Std.Int.memRangeFrom")?,
                    from_of: def("Std.Int.memRangeFromOf")?,
                })
            })(),
            step: (|| {
                Some(StepRanges {
                    range: def("Std.List.stepRange")?,
                    bounds: def("Std.List.memStepRangeBounds")?,
                })
            })(),
        })
    }

    /// For a membership `x ∈ xs` in a range (`List.range a b`, or what it
    /// unfolds to, `List.rangeFrom c s`), the lemma that takes it apart
    /// or builds it, and its three arguments: `x` and the range's.
    fn parts(&self, cx: &Ctx, prop: &Value) -> Result<Option<RangeParts>> {
        let args = match prop {
            Value::Call(id, spine, _)
                if *id == self.mem && !stitchwort_core::value::is_call_field(spine) =>
            {
                stitchwort_core::value::call_args(spine)
            }
            Value::Neutral(Head::Def(id), spine)
                if *id == self.mem && !stitchwort_core::value::is_call_field(spine) =>
            {
                spine
                    .iter()
                    .filter_map(|e| match e {
                        Elim::App(v, icit) => Some((v.clone(), *icit)),
                        Elim::J { .. } | Elim::Proj(..) => None,
                    })
                    .collect()
            }
            // `Mem x xs` unfolded: `Any (y => y = x) xs`.
            Value::Neutral(Head::Def(id), spine) if *id == self.any => {
                let [Elim::App(elem, _), Elim::App(pred, _), Elim::App(xs, _)] =
                    spine.iter().as_slice()
                else {
                    return Ok(None);
                };
                let probe = Value::var(cx.level());
                let Value::Eq(_, l, x) = force(&cx.g(), apply(&cx.g(), pred.clone(), probe)?)?
                else {
                    return Ok(None);
                };
                // Only `y => y = x`, with `x` not depending on `y`: any
                // other predicate is not a membership.
                let is_probe = matches!(
                    force(&cx.g(), (*l).clone())?,
                    Value::Neutral(Head::Var(level, _, _), spine)
                        if level == cx.level() && spine.is_empty()
                );
                if !is_probe || crate::check::quote_folded(&cx.g(), cx.level() + 1, &x)?.mentions(0)
                {
                    return Ok(None);
                }
                vec![
                    (elem.clone(), Icit::Implicit),
                    ((*x).clone(), Icit::Explicit),
                    (xs.clone(), Icit::Explicit),
                ]
            }
            _ => return Ok(None),
        };
        let [_, (x, _), (xs, _)] = args.as_slice() else {
            return Ok(None);
        };
        let found = match xs {
            Value::Call(id, spine, _)
                if *id == self.range && !stitchwort_core::value::is_call_field(spine) =>
            {
                let ends = stitchwort_core::value::call_args(spine);
                let [(a, _), (b, _)] = ends.as_slice() else {
                    return Ok(None);
                };
                (RangeKind::Range, [x.clone(), a.clone(), b.clone()])
            }
            Value::Call(id, spine, _)
                if self.int.as_ref().is_some_and(|int| *id == int.range)
                    && !stitchwort_core::value::is_call_field(spine) =>
            {
                let ends = stitchwort_core::value::call_args(spine);
                let [(a, _), (b, _)] = ends.as_slice() else {
                    return Ok(None);
                };
                (RangeKind::Int, [x.clone(), a.clone(), b.clone()])
            }
            Value::Call(id, spine, _)
                if self.step.as_ref().is_some_and(|step| *id == step.range)
                    && !stitchwort_core::value::is_call_field(spine) =>
            {
                let ends = stitchwort_core::value::call_args(spine);
                let [(a, _), (b, _), (p, _)] = ends.as_slice() else {
                    return Ok(None);
                };
                return Ok(Some((
                    RangeKind::Step,
                    vec![both(cx, x)?, both(cx, a)?, both(cx, b)?, both(cx, p)?],
                )));
            }
            _ => match force(&cx.g(), xs.clone())? {
                Value::Neutral(Head::Def(id), spine) if id == self.range_from => {
                    let [Elim::App(c, _), Elim::App(s, _)] = spine.iter().as_slice() else {
                        return Ok(None);
                    };
                    return Ok(Some((
                        RangeKind::From,
                        vec![both(cx, x)?, both(cx, c)?, both(cx, s)?],
                    )));
                }
                Value::Neutral(Head::Def(id), spine)
                    if self.int.as_ref().is_some_and(|int| id == int.range_from) =>
                {
                    let [Elim::App(c, _), Elim::App(s, _)] = spine.iter().as_slice() else {
                        return Ok(None);
                    };
                    return Ok(Some((
                        RangeKind::IntFrom,
                        vec![both(cx, x)?, both(cx, c)?, both(cx, s)?],
                    )));
                }
                _ => return Ok(None),
            },
        };
        let (kind, [x, a, b]) = found;
        Ok(Some((
            kind,
            vec![both(cx, &x)?, both(cx, &a)?, both(cx, &b)?],
        )))
    }
}

/// A range membership's kind and the lemma's first three arguments.
type RangeParts = (RangeKind, Vec<(Term, Value)>);

#[derive(Clone, Copy)]
enum RangeKind {
    /// `List.range a b`.
    Range,
    /// `List.rangeFrom c s`, what a range unfolds to.
    From,
    /// `Int.range a b`.
    Int,
    /// `Int.rangeFrom c s`, what an `Int` range unfolds to.
    IntFrom,
    /// `List.stepRange a b p`: read as its bounds, never proved from them.
    Step,
}

impl Ranges {
    /// The lemma reading a membership of `kind` as its bounds.
    fn bounds(&self, kind: RangeKind) -> DefId {
        match (kind, &self.int) {
            (RangeKind::Range, _) => self.bounds,
            (RangeKind::Step, _) => {
                self.step
                    .as_ref()
                    .expect("a stepped range is found only when its lemma is loaded")
                    .bounds
            }
            (RangeKind::From, _) => self.from_bounds,
            (RangeKind::Int, Some(int)) => int.bounds,
            (RangeKind::IntFrom, Some(int)) => int.from_bounds,
            (RangeKind::Int | RangeKind::IntFrom, None) => {
                unreachable!("an `Int` range is found only when its lemmas are loaded")
            }
        }
    }

    /// The lemma proving a membership of `kind` from its bounds.
    fn of(&self, kind: RangeKind) -> DefId {
        match (kind, &self.int) {
            (RangeKind::Range, _) => self.of,
            (RangeKind::Step, _) => {
                unreachable!("a stepped range's membership isn't proved from bounds")
            }
            (RangeKind::From, _) => self.from_of,
            (RangeKind::Int, Some(int)) => int.of,
            (RangeKind::IntFrom, Some(int)) => int.from_of,
            (RangeKind::Int | RangeKind::IntFrom, None) => {
                unreachable!("an `Int` range is found only when its lemmas are loaded")
            }
        }
    }
}

impl Lib {
    fn new(cx: &Ctx, span: Span) -> Result<Lib> {
        let missing = |key: &str| {
            internal(
                span,
                format!("`{key}` isn't available (the library file that declares it isn't loaded)"),
            )
        };
        let def = |key: &str| match cx.e.named(key) {
            Some((Global::Def(id), _)) => Ok(*id),
            _ => Err(missing(key)),
        };
        let ctor = |key: &str| match cx.e.named(key) {
            Some((Global::Ctor(d, i), _)) => Ok((*d, *i)),
            _ => Err(missing(key)),
        };
        Ok(Lib {
            prove: def("Std.Omega.prove")?,
            prove_eq: def("Std.Omega.proveEq")?,
            prove_int_eq: def("Std.Omega.proveIntEq")?,
            check: def("Std.Omega.check")?,
            fact_holds: def("Std.Omega.Fact.holds")?,
            leq_false: def("Std.Nat.leqFalse")?,
            leq_false_of_less: def("Std.Nat.leqFalseOfLess")?,
            and_left: def("Std.Bool.andLeft")?,
            and_right: def("Std.Bool.andRight")?,
            and_intro: def("Std.Bool.andIntro")?,
            false_of_not_true: def("Std.Bool.falseOfNotTrue")?,
            inspect: def("Std.Bool.inspect")?,
            or_elim: def("Std.Bool.orElim")?,
            or_left: def("Std.Bool.orLeft")?,
            or_right: def("Std.Bool.orRight")?,
            or_false_left: def("Std.Bool.orFalseLeft")?,
            or_false_right: def("Std.Bool.orFalseRight")?,
            or_false_intro: def("Std.Bool.orFalseIntro")?,
            and_false_elim: def("Std.Bool.andFalseElim")?,
            and_false_left: def("Std.Bool.andFalseLeft")?,
            and_false_right: def("Std.Bool.andFalseRight")?,
            not_true: def("Std.Bool.notTrue")?,
            not_false: def("Std.Bool.notFalse")?,
            not_of_false: def("Std.Bool.notOfFalse")?,
            not_of_true: def("Std.Bool.notOfTrue")?,
            prop_or_elim: def("Std.Or.elim")?,
            decidable: cx
                .g()
                .env
                .registry()
                .data(Builtin::Decidable)
                .ok_or_else(|| missing("Decidable"))?,
            refute: cx
                .g()
                .env
                .registry()
                .def(Builtin::Refute)
                .ok_or_else(|| missing("Std.Decidable.refute"))?,
            decidable_not: def("Std.Decidable.not")?,
            not_not_of: def("Std.Decidable.notNotOf")?,
            to_bool_of_not: cx
                .g()
                .env
                .registry()
                .def(Builtin::ToBoolOfNot)
                .ok_or_else(|| missing("Std.Decidable.toBoolOfNot"))?,
            and_fst: def("Std.And.left")?,
            and_snd: def("Std.And.right")?,
            mk_env: ctor("Std.Omega.Env.MkEnv")?,
            nv: ctor("Std.Omega.NTerm.NV")?,
            nlit: ctor("Std.Omega.NTerm.NLit")?,
            nadd: ctor("Std.Omega.NTerm.NAdd")?,
            nsucc: ctor("Std.Omega.NTerm.NSucc")?,
            mul_left: ctor("Std.Omega.NTerm.MulLeft")?,
            mul_right: ctor("Std.Omega.NTerm.MulRight")?,
            iv: ctor("Std.Omega.ITerm.IV")?,
            iof_nat: ctor("Std.Omega.ITerm.IOfNat")?,
            ineg_succ: ctor("Std.Omega.ITerm.INegSucc")?,
            iadd: ctor("Std.Omega.ITerm.IAdd")?,
            ineg: ctor("Std.Omega.ITerm.INeg")?,
            imul_left: ctor("Std.Omega.ITerm.IMulLeft")?,
            imul_right: ctor("Std.Omega.ITerm.IMulRight")?,
            isub_nat: ctor("Std.Omega.ITerm.ISubNat")?,
            fle: ctor("Std.Omega.Fact.FLe")?,
            feq: ctor("Std.Omega.Fact.FEq")?,
            fnotle: ctor("Std.Omega.Fact.FNotLe")?,
            fsub: ctor("Std.Omega.Fact.FSub")?,
            fmax: ctor("Std.Omega.Fact.FMax")?,
            fmin: ctor("Std.Omega.Fact.FMin")?,
            fne: ctor("Std.Omega.Fact.FNe")?,
            file: ctor("Std.Omega.Fact.FILe")?,
            finotle: ctor("Std.Omega.Fact.FINotLe")?,
            filt: ctor("Std.Omega.Fact.FILt")?,
            finotlt: ctor("Std.Omega.Fact.FINotLt")?,
            fieq: ctor("Std.Omega.Fact.FIEq")?,
            fine: ctor("Std.Omega.Fact.FINe")?,
            gle: ctor("Std.Omega.Goal.GLe")?,
            gvoid: ctor("Std.Omega.Goal.GVoid")?,
            gile: ctor("Std.Omega.Goal.GILe")?,
            gilt: ctor("Std.Omega.Goal.GILt")?,
            ginotle: ctor("Std.Omega.Goal.GINotLe")?,
            ginotlt: ctor("Std.Omega.Goal.GINotLt")?,
            mk_row: ctor("Std.Omega.Row.MkRow")?,
            input: ctor("Std.Omega.Step.Input")?,
            neg_goal: ctor("Std.Omega.Step.NegGoal")?,
            nat_nonneg: ctor("Std.Omega.Step.NatNonneg")?,
            combine: ctor("Std.Omega.Step.Combine")?,
            divide: ctor("Std.Omega.Step.Divide")?,
            close: ctor("Std.Omega.Cert.Close")?,
            then: ctor("Std.Omega.Cert.Then")?,
            split: ctor("Std.Omega.Cert.Split")?,
            cases: ctor("Std.Omega.Cert.Cases")?,
            max: def("Std.Nat.max")?,
            min: def("Std.Nat.min")?,
            mul_comm: def("Std.Nat.mulComm")?,
            div_fuel_le: def("Std.Nat.divFuelLe")?,
            div_fuel_bound: def("Std.Nat.divFuelBound")?,
            div_fuel_zero: def("Std.Nat.divFuelZero")?,
            int_mul_comm: def("Std.Int.mulComm")?,
            int_div_add_mod: def("Std.Int.divAddMod")?,
            int_mod_nonneg: def("Std.Int.modNonneg")?,
            int_mod_lt_abs: def("Std.Int.modLtAbs")?,
            int_ne_zero: def("Std.Int.neZeroOfNatAbs")?,
            nat_abs_dichotomy: def("Std.Int.natAbsDichotomy")?,
            succ_not_zero: def("Std.Nat.succNotZero")?,
            le_refl: def("Std.Nat.leRefl")?,
            le_add_left: def("Std.Nat.leAddLeft")?,
            leq: builtin_def(cx, Builtin::Leq)?,
            sub: builtin_def(cx, Builtin::Sub)?,
            nat_equal: builtin_def(cx, Builtin::EqNat)?,
            equal_sound: builtin_def(cx, Builtin::EqNatSound)?,
            equal_false: builtin_def(cx, Builtin::NatNeq)?,
            exfalso: builtin_def(cx, Builtin::VoidImpossible)?,
            absurd: builtin_def(cx, Builtin::VoidAbsurd)?,
            add: builtin_def(cx, Builtin::Add)?,
            mul: builtin_def(cx, Builtin::Mul)?,
            div: builtin_def(cx, Builtin::Div)?,
            div_fuel: builtin_def(cx, Builtin::DivFuel)?,
            div_step: builtin_def(cx, Builtin::DivStep)?,
            ite: builtin_def(cx, Builtin::IfThenElse)?,
            elim_helper: crate::carry::elim_helper(&cx.g()),
            to_bool: builtin_def(cx, Builtin::Holds)?,
            nat_dec_eq: def("Std.Nat.decEq")?,
            int_dec_eq: builtin_def(cx, Builtin::DecEqInt)?,
            not: builtin_def(cx, Builtin::Not)?,
            cong: builtin_def(cx, Builtin::Cong)?,
            bool_not: builtin_def(cx, Builtin::BoolNot)?,
            less_than: builtin_def(cx, Builtin::LessThan)?,
            int_add: builtin_def(cx, Builtin::IntAdd)?,
            int_neg: builtin_def(cx, Builtin::IntNeg)?,
            int_mul: builtin_def(cx, Builtin::IntMul)?,
            int_div: builtin_def(cx, Builtin::IntDiv)?,
            int_mod: builtin_def(cx, Builtin::IntMod)?,
            nat_abs: builtin_def(cx, Builtin::IntNatAbs)?,
            int_leq: builtin_def(cx, Builtin::IntLeq)?,
            int_less: builtin_def(cx, Builtin::IntLess)?,
            sub_nat_nat: def("Std.Int.subNatNat")?,
            sub_nat_nat_from: def("Std.Int.subNatNatFrom")?,
            nat: builtin_data(cx, Builtin::Nat)?,
            int: builtin_data(cx, Builtin::Int)?,
            bool: builtin_data(cx, Builtin::Bool)?,
            void: builtin_data(cx, Builtin::Void)?,
            and: builtin_data(cx, Builtin::And)?,
            or: builtin_data(cx, Builtin::Or)?,
            unit: builtin_data(cx, Builtin::Unit)?,
            tru: builtin_ctor(cx, Builtin::True)?,
            fls: builtin_ctor(cx, Builtin::False)?,
            nil: builtin_ctor(cx, Builtin::Nil)?,
            cons: builtin_ctor(cx, Builtin::Cons)?,
            mk_pair: builtin_ctor(cx, Builtin::MkPair)?,
            of_nat: builtin_ctor(cx, Builtin::OfNat)?,
            neg_succ: builtin_ctor(cx, Builtin::NegSucc)?,
            succ: builtin_ctor(cx, Builtin::Succ)?,
            limits: search::LIMITS,
            ranges: Ranges::new(cx),
        })
    }

    fn ctor(&self, which: (DataId, usize), fields: Vec<Term>) -> Term {
        Term::ctor(which.0, which.1, fields)
    }

    fn list(&self, items: Vec<Term>) -> Term {
        let mut list = self.ctor(self.nil, Vec::new());
        for item in items.into_iter().rev() {
            list = self.ctor(self.cons, vec![item, list]);
        }
        list
    }

    fn int(&self, v: i128) -> Term {
        if v >= 0 {
            self.ctor(self.of_nat, vec![nat_term(v.unsigned_abs())])
        } else {
            self.ctor(self.neg_succ, vec![nat_term((-(v + 1)).unsigned_abs())])
        }
    }
}

fn nat_term(n: impl Into<BigUint>) -> Term {
    Term::Nat(Rc::new(n.into()))
}

fn internal(span: Span, message: String) -> Diagnostic {
    Diagnostic::error(
        "E-ARITHMETIC-INTERNAL",
        "`arithmetic` made a proof that doesn't check",
    )
    .with_label(span, message)
    .with_note("this is a bug in the compiler's `arithmetic`, not in the program")
}

/// What `arithmetic` was asked to prove, as far as it's linear: `a <= b`, `a = b`
/// on `Nat`, the same on `Int` with `a < b` and the two comparisons' `False`
/// (`Int.leq a b = False`, `Int.less a b = False`), or `Void`.
enum Goal {
    Le(Value, Value),
    Eq(Value, Value),
    ILe(Value, Value),
    ILt(Value, Value),
    INotLe(Value, Value),
    INotLt(Value, Value),
    IEq(Value, Value),
    Void,
}

/// The data constructor `which` of `value`, if it is one.
fn is_ctor(cx: &Ctx, value: &Value, which: (DataId, usize)) -> Result<bool> {
    Ok(matches!(force(&cx.g(), value.clone())?, Value::Ctor(d, c, _) if (d, c) == which))
}

fn is_data(cx: &Ctx, value: &Value, which: DataId) -> Result<bool> {
    Ok(matches!(force(&cx.g(), value.clone())?, Value::Data(d, _) if d == which))
}

/// `def` applied to exactly these explicit and implicit arguments.
fn call_args(value: &Value, def: DefId) -> Option<Vec<Value>> {
    match value {
        Value::Neutral(Head::Def(id), spine) if *id == def => spine
            .iter()
            .map(|e| match e {
                Elim::App(v, _) => Some(v.clone()),
                Elim::J { .. } | Elim::Proj(..) => None,
            })
            .collect(),
        _ => None,
    }
}

/// A `Bool` reading of `l`: `Nat.leq x y`, `Int.leq x y`, `Int.less x y`,
/// `p && q`, `p || q`, `not p`, or `Decidable.holds d` (with the
/// proposition it decides), `Nat.equal x y` among them as `Nat.decEq x y`'s.
enum BoolForm {
    Leq(Value, Value),
    IntLeq(Value, Value),
    IntLess(Value, Value),
    And(Value, Value),
    Or(Value, Value),
    Not(Value),
    ToBool(Value, Value),
}

fn bool_form(cx: &Ctx, lib: &Lib, l: &Value) -> Result<Option<BoolForm>> {
    let l = force(&cx.g(), l.clone())?;
    // A comparison that has computed all the way: `True` is `Nat.leq 0 0`
    // and `False` is `Nat.leq 1 0`, so `h: 3 < 2` (`False = True`) is a fact.
    let number = |k: u32| Value::Nat(Rc::new(BigUint::from(k)));
    if is_ctor(cx, &l, lib.tru)? {
        return Ok(Some(BoolForm::Leq(number(0), number(0))));
    }
    if is_ctor(cx, &l, lib.fls)? {
        return Ok(Some(BoolForm::Leq(number(1), number(0))));
    }
    if let Some([x, y]) = call_args(&l, lib.leq).as_deref() {
        return Ok(Some(BoolForm::Leq(x.clone(), y.clone())));
    }
    if let Some([x, y]) = call_args(&l, lib.int_leq).as_deref() {
        return Ok(Some(BoolForm::IntLeq(x.clone(), y.clone())));
    }
    if let Some([x, y]) = call_args(&l, lib.int_less).as_deref() {
        return Ok(Some(BoolForm::IntLess(x.clone(), y.clone())));
    }
    if let Some([p, d]) = call_args(&l, lib.to_bool).as_deref() {
        return Ok(Some(BoolForm::ToBool(p.clone(), d.clone())));
    }
    // `m == n` on numbers: the test of `Nat.decEq m n`, which it computes to.
    if let Some([x, y]) = call_args(&l, lib.nat_equal).as_deref() {
        let nat = Rc::new(Value::Data(lib.nat, Vec::new().into()));
        let p = Value::Eq(
            nat.into(),
            Rc::new(x.clone()).into(),
            Rc::new(y.clone()).into(),
        );
        let d = apps(
            Term::Def(lib.nat_dec_eq),
            vec![cx.quote_folded(x)?, cx.quote_folded(y)?],
        );
        return Ok(Some(BoolForm::ToBool(p, cx.eval(&d)?)));
    }
    // `x == y` on `Int`s: the test of `Int.decEq x y`, a field of that call.
    if let Value::Neutral(Head::Def(id), spine) = &l
        && *id == lib.int_dec_eq
        && let [Elim::App(x, _), Elim::App(y, _), Elim::Proj(_, 0)] = &spine[..]
    {
        let int = Rc::new(Value::Data(lib.int, Vec::new().into()));
        let p = Value::Eq(
            int.into(),
            Rc::new(x.clone()).into(),
            Rc::new(y.clone()).into(),
        );
        let d = Value::Neutral(Head::Def(*id), spine[..2].to_vec().into());
        return Ok(Some(BoolForm::ToBool(p, d)));
    }
    if let Some([p]) = call_args(&l, lib.bool_not).as_deref() {
        return Ok(Some(BoolForm::Not(p.clone())));
    }
    // `p && q` is `Bool.ifThenElse p (u => q) (u => False)`, and `p || q` is
    // `Bool.ifThenElse p (u => True) (u => q)`.
    if let Some([_, p, t, e]) = call_args(&l, lib.ite).as_deref() {
        let trivial = cx.eval(&Term::ctor(lib.unit, 0, Vec::new()))?;
        let otherwise = apply(&cx.g(), e.clone(), trivial.clone())?;
        let then = apply(&cx.g(), t.clone(), trivial)?;
        if is_ctor(cx, &otherwise, lib.fls)? {
            return Ok(Some(BoolForm::And(p.clone(), then)));
        }
        if is_ctor(cx, &then, lib.tru)? {
            return Ok(Some(BoolForm::Or(p.clone(), otherwise)));
        }
    }
    // The same on a decided proposition, `Decidable.elim d (_ => q) (_ =>
    // False)` computed: the test, `d.holds`, for `p`.
    if let Some((p, then, otherwise)) = crate::carry::as_if(&cx.g(), lib.elim_helper, &l)? {
        if is_ctor(cx, &otherwise, lib.fls)? {
            return Ok(Some(BoolForm::And(p, then)));
        }
        if is_ctor(cx, &then, lib.tru)? {
            return Ok(Some(BoolForm::Or(p, otherwise)));
        }
    }
    Ok(None)
}

/// `Not p` as a value (`p -> Void`, or the folded `Not p`): `p`.
fn negated(cx: &Ctx, lib: &Lib, value: &Value) -> Result<Option<Value>> {
    let value = force(&cx.g(), value.clone())?;
    if let Some([p]) = call_args(&value, lib.not).as_deref() {
        return Ok(Some(p.clone()));
    }
    if let Value::Pi(_, Icit::Explicit, dom, cod, _) = &value {
        let result = cod.apply(&cx.g(), cx.fresh_var(dom))?;
        if is_data(cx, &result, lib.void)? {
            return Ok(Some((**dom).clone()));
        }
    }
    Ok(None)
}

/// `which` applied to `args` (terms with their values), and its type.
fn lemma(cx: &Ctx, which: DefId, args: &[(Term, Value)]) -> Result<(Term, Value)> {
    let g = cx.g();
    let mut term = Term::Def(which);
    let mut ty = g.def(which).ty_value().clone();
    for (arg, value) in args {
        let Value::Pi(_, icit, _, cod, _) = force(&g, ty)? else {
            return Err(internal(
                cx.span,
                "a bridge lemma has fewer parameters than expected".into(),
            ));
        };
        term = Term::app_icit(term, arg.clone(), icit);
        ty = cod.apply(&g, value.clone())?;
    }
    Ok((term, ty))
}

/// The field `k` (1 `sound`, 2 `complete`) of the decision `d`, applied to
/// `proof`.
fn decision_field(cx: &Ctx, lib: &Lib, k: usize, d: &Value, proof: Term) -> Result<Term> {
    Ok(Term::app(
        Term::Proj(lib.decidable, k, Rc::new(cx.quote_folded(d)?)),
        proof,
    ))
}

/// A value with its term.
fn both(cx: &Ctx, value: &Value) -> Result<(Term, Value)> {
    Ok((cx.quote_folded(value)?, value.clone()))
}

/// Proves `expected`, taking it apart where it's a logical form around
/// arithmetic.
fn prove_goal(
    cx: &mut Ctx,
    lib: &Lib,
    expected: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Term> {
    // A membership in a range, from its two bounds.
    if let Some(ranges) = &lib.ranges
        && let Some((kind, mut args)) = ranges.parts(cx, expected)?
        && !matches!(kind, RangeKind::Step)
    {
        let which = ranges.of(kind);
        let (_, ty) = lemma(cx, which, &args)?;
        let Value::Pi(_, _, bounds, _, _) = force(&cx.g(), ty)? else {
            unreachable!("a range lemma takes the bounds")
        };
        let proof = prove_goal(cx, lib, &bounds, extra, span)?;
        args.push((proof, (*bounds).clone()));
        return Ok(lemma(cx, which, &args)?.0);
    }
    let goal = force(&cx.g(), expected.clone())?;
    // `l = r` between values of a `new` type over a number is `l.value =
    // r.value`, carried back by `Eq.cong T`: `T l.value` is `l` by eta.
    if let Value::Eq(ty, l, r) = &goal
        && let Some((d, base)) = new_type_base(cx, lib, ty)?
    {
        let (lv, rv) = (new_type_value(cx, d, l)?, new_type_value(cx, d, r)?);
        let values = values_equal(&base, &lv, &rv);
        let proof = prove_goal(cx, lib, &values, extra, span)?;
        let proof = (proof, values);
        return Ok(cong(cx, lib, &base, ty, new_type_ctor(d), &lv, &rv, proof)?.0);
    }
    match &goal {
        Value::Eq(ty, l, r) if is_data(cx, ty, lib.nat)? => {
            return linear(
                cx,
                lib,
                Goal::Eq((**l).clone(), (**r).clone()),
                expected,
                extra,
                span,
            );
        }
        Value::Eq(ty, l, r) if is_data(cx, ty, lib.int)? => {
            return linear(
                cx,
                lib,
                Goal::IEq((**l).clone(), (**r).clone()),
                expected,
                extra,
                span,
            );
        }
        Value::Eq(ty, l, r) if is_data(cx, ty, lib.bool)? => {
            let truth = if is_ctor(cx, r, lib.tru)? {
                Some(true)
            } else if is_ctor(cx, r, lib.fls)? {
                Some(false)
            } else {
                None
            };
            match (truth, bool_form(cx, lib, l)?) {
                (Some(true), Some(BoolForm::Leq(x, y))) => {
                    return linear(cx, lib, Goal::Le(x, y), expected, extra, span);
                }
                (Some(truth), Some(BoolForm::IntLeq(x, y))) => {
                    let goal = if truth {
                        Goal::ILe(x, y)
                    } else {
                        Goal::INotLe(x, y)
                    };
                    return linear(cx, lib, goal, expected, extra, span);
                }
                (Some(truth), Some(BoolForm::IntLess(x, y))) => {
                    let goal = if truth {
                        Goal::ILt(x, y)
                    } else {
                        Goal::INotLt(x, y)
                    };
                    return linear(cx, lib, goal, expected, extra, span);
                }
                // `Nat.leq x y = False` from `y < x`.
                (Some(false), Some(BoolForm::Leq(x, y))) => {
                    let less = Term::app(
                        Term::app(Term::Def(lib.less_than), cx.quote_folded(&y)?),
                        cx.quote_folded(&x)?,
                    );
                    let less = cx.eval(&less)?;
                    let proof = prove_goal(cx, lib, &less, extra, span)?;
                    let (y, x) = (both(cx, &y)?, both(cx, &x)?);
                    let proof = (proof, less);
                    return Ok(lemma(cx, lib.leq_false_of_less, &[y, x, proof])?.0);
                }
                (Some(true), Some(BoolForm::ToBool(p, d))) => {
                    let proof = prove_goal(cx, lib, &p, extra, span)?;
                    return decision_field(cx, lib, 2, &d, proof);
                }
                (Some(false), Some(BoolForm::ToBool(p, d))) => {
                    let proof = refute_hypothesis(cx, lib, &p, extra, span)?;
                    let not_p = cx.eval(&Term::app(Term::Def(lib.not), cx.quote_folded(&p)?))?;
                    let args = [both(cx, &p)?, both(cx, &d)?, (proof, not_p)];
                    return Ok(lemma(cx, lib.to_bool_of_not, &args)?.0);
                }
                (Some(true), Some(BoolForm::And(p, q))) => {
                    let true_v = cx.eval(&Term::ctor(lib.tru.0, lib.tru.1, Vec::new()))?;
                    let bool_ty = Rc::new(Value::Data(lib.bool, Vec::new().into()));
                    let p_true = Value::Eq(
                        bool_ty.clone().into(),
                        Rc::new(p.clone()).into(),
                        Rc::new(true_v.clone()).into(),
                    );
                    let q_true = Value::Eq(
                        bool_ty.into(),
                        Rc::new(q.clone()).into(),
                        Rc::new(true_v).into(),
                    );
                    let hp = prove_goal(cx, lib, &p_true, extra, span)?;
                    let hq = prove_goal(cx, lib, &q_true, extra, span)?;
                    let args = [both(cx, &p)?, both(cx, &q)?, (hp, p_true), (hq, q_true)];
                    return Ok(lemma(cx, lib.and_intro, &args)?.0);
                }
                // By cases on `p`: `True` is done, `False` leaves `q`.
                (Some(true), Some(BoolForm::Or(p, q))) => {
                    let sides = |cx: &Ctx| -> Result<Vec<Term>> {
                        Ok(vec![cx.quote_folded(&p)?, cx.quote_folded(&q)?])
                    };
                    return by_cases(
                        cx,
                        lib,
                        &p,
                        &goal,
                        extra,
                        |cx, _| Ok(or_intro(lib.or_left, sides(cx)?, Term::Var(0))),
                        |cx, extra| {
                            let q_true = bool_is(cx, lib, &q, true)?;
                            let side = prove_goal(cx, lib, &q_true, extra, span)?;
                            Ok(or_intro(lib.or_right, sides(cx)?, side))
                        },
                    );
                }
                (Some(false), Some(BoolForm::Or(p, q))) => {
                    let (p_false, q_false) =
                        (bool_is(cx, lib, &p, false)?, bool_is(cx, lib, &q, false)?);
                    let hp = prove_goal(cx, lib, &p_false, extra, span)?;
                    let hq = prove_goal(cx, lib, &q_false, extra, span)?;
                    let args = [both(cx, &p)?, both(cx, &q)?, (hp, p_false), (hq, q_false)];
                    return Ok(lemma(cx, lib.or_false_intro, &args)?.0);
                }
                // By cases on `p`: `False` is done, `True` leaves `q`.
                (Some(false), Some(BoolForm::And(p, q))) => {
                    let sides = |cx: &Ctx| -> Result<Vec<Term>> {
                        Ok(vec![cx.quote_folded(&p)?, cx.quote_folded(&q)?])
                    };
                    return by_cases(
                        cx,
                        lib,
                        &p,
                        &goal,
                        extra,
                        |cx, extra| {
                            let q_false = bool_is(cx, lib, &q, false)?;
                            let mut args = sides(cx)?;
                            args.push(prove_goal(cx, lib, &q_false, extra, span)?);
                            Ok(apps(Term::Def(lib.and_false_right), args))
                        },
                        |cx, _| {
                            let mut args = sides(cx)?;
                            args.push(Term::Var(0));
                            Ok(apps(Term::Def(lib.and_false_left), args))
                        },
                    );
                }
                (Some(truth), Some(BoolForm::Not(p))) => {
                    let other = bool_is(cx, lib, &p, !truth)?;
                    let proof = prove_goal(cx, lib, &other, extra, span)?;
                    let which = if truth {
                        lib.not_of_false
                    } else {
                        lib.not_of_true
                    };
                    return Ok(lemma(cx, which, &[both(cx, &p)?, (proof, other)])?.0);
                }
                _ => {}
            }
        }
        Value::Data(d, params) if *d == lib.or && params.len() == 2 => {
            let mut splits = lib.limits.splits;
            return prove_or(
                cx,
                lib,
                &goal,
                &params[0],
                &params[1],
                extra,
                span,
                &[],
                &mut splits,
            );
        }
        Value::Data(d, _) if *d == lib.void => {
            return linear(cx, lib, Goal::Void, expected, extra, span);
        }
        Value::Data(d, params) if *d == lib.and && params.len() == 2 => {
            let p = prove_goal(cx, lib, &params[0], extra, span)?;
            let q = prove_goal(cx, lib, &params[1], extra, span)?;
            return Ok(Term::ctor(lib.and, 0, vec![p, q]));
        }
        Value::Data(d, params)
            if crate::decreasing::lex_parts_of(&cx.g(), *d, params.len()).is_some() =>
        {
            return lex_less(cx, lib, *d, params, extra, span);
        }
        _ => {}
    }
    if let Some(p) = negated(cx, lib, &goal)? {
        return refute_hypothesis(cx, lib, &p, extra, span);
    }
    // A goal that isn't arithmetic, from facts that contradict each other.
    // It may be a proposition whose sort isn't obvious from its head, such
    // as `x ∈ xs` stuck on a variable, so ask the kernel when `is_prop`
    // can't say.
    let unsupported = unsupported_goal(cx, &goal, span);
    let prop = match is_prop(cx, &goal)? {
        Some(prop) => prop,
        None => crate::cases::is_proposition(cx, &goal)?,
    };
    let void = Value::Data(lib.void, Vec::new().into());
    let Ok(proof) = linear(cx, lib, Goal::Void, &void, extra, span) else {
        return Err(unsupported.with_generic_note(
            "for any other goal, `arithmetic` looks for facts that contradict each other, and found none",
        ));
    };
    let which = if prop { lib.exfalso } else { lib.absurd };
    let args = [both(cx, &goal)?, (proof, void)];
    Ok(lemma(cx, which, &args)?.0)
}

/// `Nat.LexLess a1 a2 b1 b2`, a recursive call's obligation for `decreasing
/// (m1, m2)` (docs/proposals/well-founded-recursion.md, stage 3d): `a1 <
/// b1`, or else `a1 = b1` and `a2 < b2`.
fn lex_less(
    cx: &mut Ctx,
    lib: &Lib,
    lex: DataId,
    params: &[Value],
    extra: &[Extra],
    span: Span,
) -> Result<Term> {
    let less = |cx: &mut Ctx, a: &Value, b: &Value| -> Result<Value> {
        let term = Term::app(
            Term::app(Term::Def(lib.less_than), cx.quote_folded(a)?),
            cx.quote_folded(b)?,
        );
        cx.eval(&term)
    };
    if params.len() > 4 {
        return lex_less_long(cx, lib, lex, params, extra, span);
    }
    let first = less(cx, &params[0], &params[2])?;
    if let Some(proof) = crate::undo::attempt(cx, |cx| prove_goal(cx, lib, &first, extra, span))? {
        return Ok(Term::ctor(lex, 0, vec![proof]));
    }
    let nat = Rc::new(Value::Data(lib.nat, Vec::new().into()));
    let same = Value::Eq(
        nat.into(),
        Rc::new(params[0].clone()).into(),
        Rc::new(params[2].clone()).into(),
    );
    let second = less(cx, &params[1], &params[3])?;
    let both = crate::undo::attempt(cx, |cx| {
        let same = prove_goal(cx, lib, &same, extra, span)?;
        let second = prove_goal(cx, lib, &second, extra, span)?;
        Ok((same, second))
    })?;
    if let Some((same, second)) = both {
        return Ok(Term::ctor(lex, 1, vec![same, second]));
    }
    let shown = |cx: &Ctx, v: &Value| cx.show(v);
    let (a1, a2, b1, b2) = (
        shown(cx, &params[0]),
        shown(cx, &params[1]),
        shown(cx, &params[2]),
        shown(cx, &params[3]),
    );
    Err(Diagnostic::error(
        "E-ARITHMETIC",
        format!("`arithmetic` can't show that `({a1}, {a2})` comes before `({b1}, {b2})`"),
    )
    .with_label(span, "this `arithmetic`")
    .with_note(format!(
        "it needs `{a1} < {b1}`, or `{a1} = {b1}` and `{a2} < {b2}`, from the facts in scope, and found neither"
    )))
}

/// [`lex_less`] for three or four parts, `Nat.LexLess3 a1 a2 a3 b1 b2 b3`
/// and `Nat.LexLess4`: constructor `i` from each earlier part the same and
/// part `i` smaller, trying each `i` in turn.
fn lex_less_long(
    cx: &mut Ctx,
    lib: &Lib,
    lex: DataId,
    params: &[Value],
    extra: &[Extra],
    span: Span,
) -> Result<Term> {
    let k = params.len() / 2;
    let nat = Rc::new(Value::Data(lib.nat, Vec::new().into()));
    for i in 0..k {
        let found = crate::undo::attempt(cx, |cx| {
            let mut fields = Vec::new();
            for j in 0..i {
                let same = Value::Eq(
                    nat.clone().into(),
                    Rc::new(params[j].clone()).into(),
                    Rc::new(params[k + j].clone()).into(),
                );
                fields.push(prove_goal(cx, lib, &same, extra, span)?);
            }
            let term = Term::app(
                Term::app(Term::Def(lib.less_than), cx.quote_folded(&params[i])?),
                cx.quote_folded(&params[k + i])?,
            );
            let smaller = cx.eval(&term)?;
            fields.push(prove_goal(cx, lib, &smaller, extra, span)?);
            Ok(fields)
        })?;
        if let Some(fields) = found {
            return Ok(Term::ctor(lex, i, fields));
        }
    }
    let new: Vec<String> = params[..k].iter().map(|v| cx.show(v)).collect();
    let old: Vec<String> = params[k..].iter().map(|v| cx.show(v)).collect();
    let ways: Vec<String> = (0..k)
        .map(|i| {
            let mut conditions: Vec<String> = (0..i)
                .map(|j| format!("`{} = {}`", new[j], old[j]))
                .collect();
            conditions.push(format!("`{} < {}`", new[i], old[i]));
            conditions.join(" and ")
        })
        .collect();
    Err(Diagnostic::error(
        "E-ARITHMETIC",
        format!(
            "`arithmetic` can't show that `({})` comes before `({})`",
            new.join(", "),
            old.join(", ")
        ),
    )
    .with_label(span, "this `arithmetic`")
    .with_note(format!(
        "it needs {}, from the facts in scope, and found none of them",
        ways.join(", or ")
    )))
}

/// Whether `goal`, a type, is a proposition (`Some(true)`) or a type of data
/// in `Type` (`Some(false)`), when that's easy to see.
pub(crate) fn is_prop(cx: &Ctx, goal: &Value) -> Result<Option<bool>> {
    use stitchwort_core::Sort;
    Ok(match force(&cx.g(), goal.clone())? {
        Value::Eq(..) => Some(true),
        Value::Data(d, _) => match cx.g().data(d).sort() {
            Sort::Prop => Some(true),
            Sort::Type(0) => Some(false),
            Sort::Type(_) => None,
        },
        _ => None,
    })
}

/// `Not p`, as `h => …` proving `Void` with `h: p` in scope.
fn refute_hypothesis(
    cx: &mut Ctx,
    lib: &Lib,
    p: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Term> {
    let void = Value::Data(lib.void, Vec::new().into());
    assuming(cx, "h", p, extra, |cx, extra| {
        prove_goal(cx, lib, &void, extra, span)
    })
}

/// `goal` by cases on the `Bool` `b` (`Bool.inspect`): `on_true` with
/// `h: b = True` in scope, `on_false` with `h: b = False`.
#[allow(clippy::too_many_arguments)]
fn by_cases(
    cx: &mut Ctx,
    lib: &Lib,
    b: &Value,
    goal: &Value,
    extra: &[Extra],
    on_true: impl FnOnce(&mut Ctx, &[Extra]) -> Result<Term>,
    on_false: impl FnOnce(&mut Ctx, &[Extra]) -> Result<Term>,
) -> Result<Term> {
    let (is_true, is_false) = (bool_is(cx, lib, b, true)?, bool_is(cx, lib, b, false)?);
    let when_true = assuming(cx, "case", &is_true, extra, on_true)?;
    let when_false = assuming(cx, "case", &is_false, extra, on_false)?;
    let motive = Term::Lam(
        "b".into(),
        Icit::Explicit,
        Rc::new(cx.quote_folded(goal)?.shift(&cx.g(), 1, 0)?),
        ProofMark::Unknown,
    );
    Ok(apps(
        Term::Def(lib.inspect),
        vec![cx.quote_folded(b)?, motive, when_true, when_false],
    ))
}

/// `Or p q`, by cases on the `Bool` that decides one side: where it's `True`
/// that side holds, and where it's `False` the other side is proved with
/// that as a fact. A side is decided by a `Bool` if it is `b = True` (as
/// `a <= b` computes to) or an equation on `Nat` (`Nat.equal`); if neither
/// is, one side is proved alone, splitting the disjunctions among the facts
/// first if it must.
#[allow(clippy::too_many_arguments)]
fn prove_or(
    cx: &mut Ctx,
    lib: &Lib,
    goal: &Value,
    p: &Value,
    q: &Value,
    extra: &[Extra],
    span: Span,
    split: &Split,
    splits: &mut usize,
) -> Result<Term> {
    for (side, decided, other) in [(0, p, q), (1, q, p)] {
        let (b, sides) = match force(&cx.g(), decided.clone())? {
            Value::Eq(ty, l, r) if is_data(cx, &ty, lib.bool)? && is_ctor(cx, &r, lib.tru)? => {
                ((*l).clone(), None)
            }
            Value::Eq(ty, x, y) if is_data(cx, &ty, lib.nat)? => {
                let equal = apps(
                    Term::Def(lib.nat_equal),
                    vec![cx.quote_folded(&x)?, cx.quote_folded(&y)?],
                );
                (cx.eval(&equal)?, Some((x, y)))
            }
            _ => continue,
        };
        return by_cases(
            cx,
            lib,
            &b,
            goal,
            extra,
            |cx, _| {
                let proof = match &sides {
                    None => Term::Var(0),
                    Some((x, y)) => apps(
                        Term::Def(lib.equal_sound),
                        vec![cx.quote_folded(x)?, cx.quote_folded(y)?, Term::Var(0)],
                    ),
                };
                Ok(Term::ctor(lib.or, side, vec![proof]))
            },
            |cx, extra| {
                let proof = prove_goal(cx, lib, other, extra, span)?;
                Ok(Term::ctor(lib.or, 1 - side, vec![proof]))
            },
        );
    }
    if let Some(proof) = crate::undo::attempt(cx, |cx| prove_goal(cx, lib, p, extra, span))? {
        return Ok(Term::ctor(lib.or, 0, vec![proof]));
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let failure = match prove_goal(cx, lib, q, extra, span) {
        Ok(proof) => return Ok(Term::ctor(lib.or, 1, vec![proof])),
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(e) => e,
    };
    snapshot.restore(cx);
    let found = read_context(cx, lib, extra)?.disjunctions;
    let case = |cx: &mut Ctx, extra: &[Extra], split: &Split, splits: &mut usize| {
        prove_or(cx, lib, goal, p, q, extra, span, split, splits)
    };
    split_first(
        cx, lib, goal, extra, found, split, splits, failure, span, case,
    )
}

fn unsupported_goal(cx: &Ctx, goal: &Value, span: Span) -> Diagnostic {
    Diagnostic::error("E-ARITHMETIC", format!("`arithmetic` can't prove `{}`", cx.show(goal)))
        .with_label(span, "unsupported structure: this goal isn't linear arithmetic on `Nat` or `Int`")
        .with_note(
            "`arithmetic` proves `a <= b`, `a < b` and `a = b` between `Nat`s or `Int`s built from `+`, `-`, numbers, multiplication, division and remainder by a number, `Nat.toInt`, `Int.natAbs`, `Nat.max` and `Nat.min`, `Void`, and `Not`, `Or`, `&&`, `||`, `not` and `… = True`/`False` around comparisons",
        )
}

/// A fact the search may use: `a <= b`, `a = b` or `Not (a <= b)`, with a
/// proof of exactly `prop`; or what an operation atom is (`Op`, from
/// quoting, proved by `byComputing`). On `Int`, `Le` and `NotLe` are `Int.leq a b =
/// True`/`False` and `Lt` and `NotLt` the same for `Int.less`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Le,
    Eq,
    NotLe,
    Lt,
    NotLt,
    /// `Not (a = b)`: no rows, two cases (`a < b`, `b < a`).
    Ne,
    Op(OpKind),
}

/// An operation atom `t`: `a - b`, `Nat.max a b` or `Nat.min a b`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum OpKind {
    Sub,
    Max,
    Min,
}

#[derive(Clone)]
struct Fact {
    kind: Kind,
    /// Whether its sides are `Int`s.
    int: bool,
    a: Value,
    b: Value,
    proof: Term,
    prop: Value,
    /// The hypothesis it comes from, for messages.
    origin: String,
}

/// A disjunction among the facts, which `arithmetic` may split on: `Or p q`, or
/// `(p || q) = True` (`bools`), whose sides are `p = True` and `q = True`.
#[derive(Clone)]
struct Disjunction {
    proof: Term,
    left: Value,
    right: Value,
    bools: Option<(Value, Value)>,
    /// The hypothesis it comes from, for messages.
    origin: String,
}

/// `b = True`, or `b = False`.
fn bool_is(cx: &Ctx, lib: &Lib, b: &Value, truth: bool) -> Result<Value> {
    let which = if truth { lib.tru } else { lib.fls };
    let value = cx.eval(&Term::ctor(which.0, which.1, Vec::new()))?;
    let bool_ty = Rc::new(Value::Data(lib.bool, Vec::new().into()));
    Ok(Value::Eq(
        bool_ty.into(),
        Rc::new(b.clone()).into(),
        Rc::new(value).into(),
    ))
}

/// `Ord.lessThan [a] d x y` or `Ord.lessEq [a] d x y` at `Nat` or `Int`,
/// where `d` is a global instance, as the relation the instance's field
/// holds applied to `x` and `y` (`Nat.LessEq x y`). The kernel sees the two
/// as convertible, so a proof of one is a proof of the other as it stands.
fn native_relation(cx: &Ctx, lib: &Lib, value: &Value) -> Result<Option<Value>> {
    let Value::Neutral(Head::Def(p), _) = value else {
        return Ok(None);
    };
    let Some(ord) = crate::interfaces::ord(cx.e) else {
        return Ok(None);
    };
    let Some(info) = cx.e.tables.interfaces.get(&ord) else {
        return Ok(None);
    };
    let Some(&(field, _)) = info
        .relations
        .iter()
        .find(|(r, _)| info.projections[*r] == *p)
    else {
        return Ok(None);
    };
    let args = call_args(value, *p);
    let Some([ty, dict, x, y]) = args.as_deref() else {
        return Ok(None);
    };
    if !is_data(cx, ty, lib.nat)? && !is_data(cx, ty, lib.int)? {
        return Ok(None);
    }
    let g = cx.g();
    let dict = force(&g, dict.clone())?;
    let dict = unfold_folded(&g, &dict)?.unwrap_or(dict);
    let Value::Ctor(_, 0, fields) = dict else {
        return Ok(None);
    };
    let relation = apply(&g, fields[field].clone(), x.clone())?;
    Ok(Some(force(&g, apply(&g, relation, y.clone())?)?))
}

/// The data type of `ty` and its field's type, when `ty` is a `new` type
/// whose field is a `Nat` or an `Int` (docs/proposals/microtypes-2.md,
/// stage 2): `arithmetic` reads an equation between two of them as one
/// between their `.value`s. Its order needs nothing here: the derived
/// instance is `Ord.byKey T.value T.ext`, which [`native_relation`] sees
/// through.
fn new_type_base(cx: &Ctx, lib: &Lib, ty: &Value) -> Result<Option<(DataId, Value)>> {
    let g = cx.g();
    let Value::Data(d, args) = force(&g, ty.clone())? else {
        return Ok(None);
    };
    let data = g.data(d);
    if !data.new_type() {
        return Ok(None);
    }
    let params: Vec<Value> = args[..data.params().len()].to_vec();
    let base = stitchwort_core::value::eval(&g, &params, &data.ctors()[0].fields[0].1)?;
    if is_data(cx, &base, lib.nat)? || is_data(cx, &base, lib.int)? {
        Ok(Some((d, base)))
    } else {
        Ok(None)
    }
}

/// `x.value` for `x` of the `new` type `d`.
fn new_type_value(cx: &Ctx, d: DataId, x: &Value) -> Result<Value> {
    cx.eval(&Term::Proj(d, 0, Rc::new(cx.quote_folded(x)?)))
}

/// `Eq.cong f p: f x = f y` for `f: a → b` and `p: x = y`, with its type.
#[allow(clippy::too_many_arguments)]
fn cong(
    cx: &Ctx,
    lib: &Lib,
    a: &Value,
    b: &Value,
    f: Term,
    x: &Value,
    y: &Value,
    p: (Term, Value),
) -> Result<(Term, Value)> {
    let f_value = cx.eval(&f)?;
    let args = [
        both(cx, a)?,
        both(cx, b)?,
        (f, f_value),
        both(cx, x)?,
        both(cx, y)?,
        p,
    ];
    lemma(cx, lib.cong, &args)
}

/// `n => T n`, the constructor of the `new` type `d` as a function.
fn new_type_ctor(d: DataId) -> Term {
    Term::Lam(
        "n".into(),
        Icit::Explicit,
        Rc::new(Term::ctor(d, 0, vec![Term::Var(0)])),
        ProofMark::Unknown,
    )
}

/// `x => x.value` for the `new` type `d`.
fn new_type_field(d: DataId) -> Term {
    Term::Lam(
        "x".into(),
        Icit::Explicit,
        Rc::new(Term::Proj(d, 0, Rc::new(Term::Var(0)))),
        ProofMark::Unknown,
    )
}

/// `l = r` at `base`.
fn values_equal(base: &Value, l: &Value, r: &Value) -> Value {
    Value::Eq(
        Rc::new(base.clone()).into(),
        Rc::new(l.clone()).into(),
        Rc::new(r.clone()).into(),
    )
}

/// Reads hypotheses into facts.
struct Reader<'l> {
    lib: &'l Lib,
    facts: Vec<Fact>,
    disjunctions: Vec<Disjunction>,
    /// Hypotheses about `Nat` that aren't in the fragment, for messages.
    skipped: Vec<String>,
    /// `let`s that are functions ending in a fact, so `arithmetic` can't use them,
    /// for messages.
    waiting: Vec<String>,
}

impl Reader<'_> {
    fn read(
        &mut self,
        cx: &Ctx,
        proof: Term,
        prop: &Value,
        origin: &str,
        depth: usize,
    ) -> Result<()> {
        if depth > 16 {
            return Ok(());
        }
        let lib = self.lib;
        // A membership in a range is its two bounds.
        if let Some(ranges) = &lib.ranges
            && let Some((kind, mut args)) = ranges.parts(cx, prop)?
        {
            let which = ranges.bounds(kind);
            args.push((proof.clone(), prop.clone()));
            let (bounds, ty) = lemma(cx, which, &args)?;
            return self.read(cx, bounds, &ty, origin, depth + 1);
        }
        let value = force(&cx.g(), prop.clone())?;
        // `x <= y` through `Ord`'s instance for `Nat` or `Int` is that
        // instance's relation, `Nat.LessEq x y`: the same proof has that type.
        if let Some(native) = native_relation(cx, lib, &value)? {
            return self.read(cx, proof, &native, origin, depth + 1);
        }
        // `a = b` between values of a `new` type over a number gives
        // `a.value = b.value` (`Eq.cong T.value`).
        if let Value::Eq(ty, a, b) = &value
            && let Some((d, base)) = new_type_base(cx, lib, ty)?
        {
            let hyp = (proof, prop.clone());
            let (values, ty) = cong(cx, lib, ty, &base, new_type_field(d), a, b, hyp)?;
            return self.read(cx, values, &ty, origin, depth + 1);
        }
        let fact = |kind, int, a: &Value, b: &Value| Fact {
            kind,
            int,
            a: a.clone(),
            b: b.clone(),
            proof: proof.clone(),
            prop: prop.clone(),
            origin: origin.to_string(),
        };
        match &value {
            Value::Eq(ty, a, b) if is_data(cx, ty, lib.nat)? => {
                self.facts.push(fact(Kind::Eq, false, a, b));
            }
            Value::Eq(ty, a, b) if is_data(cx, ty, lib.int)? => {
                self.facts.push(fact(Kind::Eq, true, a, b));
            }
            Value::Eq(ty, l, r) if is_data(cx, ty, lib.bool)? => {
                let truth = if is_ctor(cx, r, lib.tru)? {
                    true
                } else if is_ctor(cx, r, lib.fls)? {
                    false
                } else {
                    return Ok(());
                };
                let l_forced = force(&cx.g(), (**l).clone())?;
                if let Some([x, y]) = call_args(&l_forced, lib.nat_equal).as_deref() {
                    let which = if truth {
                        lib.equal_sound
                    } else {
                        lib.equal_false
                    };
                    let args = [both(cx, x)?, both(cx, y)?, (proof.clone(), prop.clone())];
                    let (p, ty) = lemma(cx, which, &args)?;
                    return self.read(cx, p, &ty, origin, depth + 1);
                }
                match (truth, bool_form(cx, lib, l)?) {
                    (true, Some(BoolForm::Leq(x, y))) => {
                        self.facts.push(fact(Kind::Le, false, &x, &y));
                    }
                    (truth, Some(BoolForm::IntLeq(x, y))) => {
                        let kind = if truth { Kind::Le } else { Kind::NotLe };
                        self.facts.push(fact(kind, true, &x, &y));
                    }
                    (truth, Some(BoolForm::IntLess(x, y))) => {
                        let kind = if truth { Kind::Lt } else { Kind::NotLt };
                        self.facts.push(fact(kind, true, &x, &y));
                    }
                    (false, Some(BoolForm::Leq(x, y))) => {
                        let args = [both(cx, &x)?, both(cx, &y)?, (proof.clone(), prop.clone())];
                        let (p, ty) = lemma(cx, lib.leq_false, &args)?;
                        self.read(cx, p, &ty, origin, depth + 1)?;
                    }
                    (true, Some(BoolForm::And(p, q))) => {
                        let args = [both(cx, &p)?, both(cx, &q)?, (proof.clone(), prop.clone())];
                        let (left, ty) = lemma(cx, lib.and_left, &args)?;
                        self.read(cx, left, &ty, origin, depth + 1)?;
                        let (right, ty) = lemma(cx, lib.and_right, &args)?;
                        self.read(cx, right, &ty, origin, depth + 1)?;
                    }
                    (true, Some(BoolForm::ToBool(p, d))) => {
                        let sound = decision_field(cx, lib, 1, &d, proof.clone())?;
                        self.read(cx, sound, &p, origin, depth + 1)?;
                    }
                    (false, Some(BoolForm::ToBool(p, d))) => {
                        let args = [both(cx, &p)?, both(cx, &d)?, (proof.clone(), prop.clone())];
                        let (not_p, ty) = lemma(cx, lib.refute, &args)?;
                        // `a != b` is the decision of `¬(a = b)`, so its
                        // `False` is `¬¬(a = b)`: the decision of `a = b`
                        // inside it is decided, and the double negation goes.
                        let d_forced = force(&cx.g(), d.clone())?;
                        if let Some([q, d0]) = call_args(&d_forced, lib.decidable_not).as_deref() {
                            let args = [both(cx, q)?, both(cx, d0)?, (not_p.clone(), ty.clone())];
                            let (q_holds, q_ty) = lemma(cx, lib.not_not_of, &args)?;
                            return self.read(cx, q_holds, &q_ty, origin, depth + 1);
                        }
                        self.read(cx, not_p, &ty, origin, depth + 1)?;
                    }
                    (true, Some(BoolForm::Or(p, q))) => {
                        self.disjunctions.push(Disjunction {
                            proof: proof.clone(),
                            left: bool_is(cx, lib, &p, true)?,
                            right: bool_is(cx, lib, &q, true)?,
                            bools: Some((p, q)),
                            origin: origin.to_string(),
                        });
                    }
                    (false, Some(BoolForm::Or(p, q))) => {
                        let args = [both(cx, &p)?, both(cx, &q)?, (proof.clone(), prop.clone())];
                        let (left, ty) = lemma(cx, lib.or_false_left, &args)?;
                        self.read(cx, left, &ty, origin, depth + 1)?;
                        let (right, ty) = lemma(cx, lib.or_false_right, &args)?;
                        self.read(cx, right, &ty, origin, depth + 1)?;
                    }
                    // One side is `False`: a disjunction.
                    (false, Some(BoolForm::And(p, q))) => {
                        let args = [both(cx, &p)?, both(cx, &q)?, (proof.clone(), prop.clone())];
                        let (either, ty) = lemma(cx, lib.and_false_elim, &args)?;
                        self.read(cx, either, &ty, origin, depth + 1)?;
                    }
                    (truth, Some(BoolForm::Not(p))) => {
                        let which = if truth { lib.not_true } else { lib.not_false };
                        let args = [both(cx, &p)?, (proof.clone(), prop.clone())];
                        let (other, ty) = lemma(cx, which, &args)?;
                        self.read(cx, other, &ty, origin, depth + 1)?;
                    }
                    _ => {}
                }
            }
            Value::Data(d, params) if *d == lib.and && params.len() == 2 => {
                let args = [
                    both(cx, &params[0])?,
                    both(cx, &params[1])?,
                    (proof.clone(), prop.clone()),
                ];
                let (left, ty) = lemma(cx, lib.and_fst, &args)?;
                self.read(cx, left, &ty, origin, depth + 1)?;
                let (right, ty) = lemma(cx, lib.and_snd, &args)?;
                self.read(cx, right, &ty, origin, depth + 1)?;
            }
            Value::Data(d, _) if crate::facts::is_record_of_proofs(cx, *d) => {
                for (_, part, ty) in
                    crate::facts::record_field_proofs(cx, &proof, &value)?.unwrap_or_default()
                {
                    self.read(cx, part, &ty, origin, depth + 1)?;
                }
            }
            // `Void`, such as the end of a membership in a literal list
            // (`Any p [] = Void`): read as `0 = 1`, which no model satisfies,
            // so a case or hypothesis that is `Void` closes like any other
            // contradiction.
            Value::Data(d, params) if *d == lib.void && params.is_empty() => {
                let zero = Value::Nat(Rc::new(BigUint::from(0u32)));
                let one = Value::Nat(Rc::new(BigUint::from(1u32)));
                let nat = Value::Data(lib.nat, Vec::new().into());
                let impossible = values_equal(&nat, &zero, &one);
                let args = [both(cx, &impossible)?, (proof.clone(), prop.clone())];
                let (proof, _) = lemma(cx, lib.exfalso, &args)?;
                self.facts.push(Fact {
                    kind: Kind::Eq,
                    int: false,
                    a: zero,
                    b: one,
                    proof,
                    prop: impossible,
                    origin: origin.to_string(),
                });
            }
            Value::Data(d, params) if *d == lib.or && params.len() == 2 => {
                self.disjunctions.push(Disjunction {
                    proof: proof.clone(),
                    left: params[0].clone(),
                    right: params[1].clone(),
                    bools: None,
                    origin: origin.to_string(),
                });
            }
            _ => {
                let Some(p) = negated(cx, lib, &value)? else {
                    return Ok(());
                };
                let p = force(&cx.g(), p)?;
                match &p {
                    Value::Eq(ty, l, r)
                        if is_data(cx, ty, lib.bool)? && is_ctor(cx, r, lib.tru)? =>
                    {
                        match bool_form(cx, lib, l)? {
                            Some(BoolForm::Leq(x, y)) => {
                                self.facts.push(fact(Kind::NotLe, false, &x, &y));
                            }
                            // `Not (Decidable.holds d = True)`, and the
                            // same on `Int`: `= False` first.
                            Some(
                                BoolForm::ToBool(..)
                                | BoolForm::IntLeq(..)
                                | BoolForm::IntLess(..)
                                | BoolForm::And(..)
                                | BoolForm::Or(..)
                                | BoolForm::Not(..),
                            ) => {
                                let args = [both(cx, l)?, (proof.clone(), prop.clone())];
                                let (f, ty) = lemma(cx, lib.false_of_not_true, &args)?;
                                self.read(cx, f, &ty, origin, depth + 1)?;
                            }
                            _ => {}
                        }
                    }
                    Value::Eq(ty, a, b) if is_data(cx, ty, lib.nat)? => {
                        self.facts.push(fact(Kind::Ne, false, a, b));
                    }
                    Value::Eq(ty, a, b) if is_data(cx, ty, lib.int)? => {
                        self.facts.push(fact(Kind::Ne, true, a, b));
                    }
                    // `Not (a = b)` between values of a `new` type over a
                    // number gives `Not (a.value = b.value)`, as `e => h
                    // (Eq.cong T e)`.
                    Value::Eq(ty, a, b) => {
                        let Some((d, base)) = new_type_base(cx, lib, ty)? else {
                            return Ok(());
                        };
                        let (av, bv) = (new_type_value(cx, d, a)?, new_type_value(cx, d, b)?);
                        let values = values_equal(&base, &av, &bv);
                        let args = [
                            both(cx, &base)?,
                            both(cx, ty)?,
                            (new_type_ctor(d), cx.eval(&new_type_ctor(d))?),
                            both(cx, &av)?,
                            both(cx, &bv)?,
                        ];
                        let (cong, _) = lemma(cx, lib.cong, &args)?;
                        let g = cx.g();
                        let body = Term::app(
                            proof.shift(&g, 1, 0)?,
                            Term::app(cong.shift(&g, 1, 0)?, Term::Var(0)),
                        );
                        let refute = Term::Lam(
                            "e".into(),
                            Icit::Explicit,
                            Rc::new(body),
                            ProofMark::Unknown,
                        );
                        let not = Term::app(Term::Def(lib.not), cx.quote_folded(&values)?);
                        let not = cx.eval(&not)?;
                        self.read(cx, refute, &not, origin, depth + 1)?;
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }
}

/// A quoted `Nat` term over numbered atoms (`Std.Omega.NTerm`).
#[derive(Clone, Debug)]
enum NTerm {
    V(usize),
    Lit(BigUint),
    Add(Box<NTerm>, Box<NTerm>),
    Succ(Box<NTerm>),
    MulLeft(BigUint, Box<NTerm>),
    MulRight(Box<NTerm>, BigUint),
}

impl NTerm {
    fn atoms(&self, out: &mut BTreeSet<usize>) {
        match self {
            NTerm::V(i) => {
                out.insert(*i);
            }
            NTerm::Lit(_) => {}
            NTerm::Add(a, b) => {
                a.atoms(out);
                b.atoms(out);
            }
            NTerm::Succ(a) | NTerm::MulLeft(_, a) | NTerm::MulRight(a, _) => a.atoms(out),
        }
    }

    fn renumber(&self, map: &[Option<usize>]) -> NTerm {
        match self {
            NTerm::V(i) => NTerm::V(map[*i].expect("a used atom")),
            NTerm::Lit(n) => NTerm::Lit(n.clone()),
            NTerm::Add(a, b) => NTerm::Add(Box::new(a.renumber(map)), Box::new(b.renumber(map))),
            NTerm::Succ(a) => NTerm::Succ(Box::new(a.renumber(map))),
            NTerm::MulLeft(k, a) => NTerm::MulLeft(k.clone(), Box::new(a.renumber(map))),
            NTerm::MulRight(a, k) => NTerm::MulRight(Box::new(a.renumber(map)), k.clone()),
        }
    }

    /// Its linear form: `Std.Omega.NTerm.lin`.
    fn lin(&self, n: usize) -> Option<Row> {
        Some(match self {
            NTerm::V(i) => {
                let mut row = Row::zero(n);
                row.a[*i] = 1;
                row
            }
            NTerm::Lit(k) => Row {
                c: i128::try_from(k).ok()?,
                a: vec![0; n],
            },
            NTerm::Add(a, b) => add(&a.lin(n)?, &b.lin(n)?, 1)?,
            NTerm::Succ(a) => {
                let mut row = a.lin(n)?;
                row.c = row.c.checked_add(1)?;
                row
            }
            NTerm::MulLeft(k, a) | NTerm::MulRight(a, k) => {
                scale(&a.lin(n)?, i128::try_from(k).ok()?)?
            }
        })
    }

    fn term(&self, lib: &Lib) -> Term {
        match self {
            NTerm::V(i) => lib.ctor(lib.nv, vec![nat_term(*i as u64)]),
            NTerm::Lit(k) => lib.ctor(lib.nlit, vec![nat_term(k.clone())]),
            NTerm::Add(a, b) => lib.ctor(lib.nadd, vec![a.term(lib), b.term(lib)]),
            NTerm::Succ(a) => lib.ctor(lib.nsucc, vec![a.term(lib)]),
            NTerm::MulLeft(k, a) => lib.ctor(lib.mul_left, vec![nat_term(k.clone()), a.term(lib)]),
            NTerm::MulRight(a, k) => {
                lib.ctor(lib.mul_right, vec![a.term(lib), nat_term(k.clone())])
            }
        }
    }
}

/// A quoted `Int` term over numbered atoms (`Std.Omega.ITerm`): an atom is
/// an `Int` atom, and the `Nat` terms inside are over `Nat` atoms.
#[derive(Clone, Debug)]
enum ITerm {
    V(usize),
    OfNat(NTerm),
    NegSucc(NTerm),
    Add(Box<ITerm>, Box<ITerm>),
    Neg(Box<ITerm>),
    MulLeft(i128, Box<ITerm>),
    MulRight(Box<ITerm>, i128),
    /// `Int.subNatNat a b`
    SubNat(NTerm, NTerm),
}

impl ITerm {
    /// `a + 1` (`Std.Omega.ITerm.succ`).
    fn succ(&self) -> ITerm {
        let one = ITerm::OfNat(NTerm::Lit(BigUint::from(1u32)));
        ITerm::Add(Box::new(self.clone()), Box::new(one))
    }

    fn atoms(&self, out: &mut BTreeSet<usize>) {
        match self {
            ITerm::V(i) => {
                out.insert(*i);
            }
            ITerm::OfNat(t) | ITerm::NegSucc(t) => t.atoms(out),
            ITerm::Add(a, b) => {
                a.atoms(out);
                b.atoms(out);
            }
            ITerm::Neg(a) | ITerm::MulLeft(_, a) | ITerm::MulRight(a, _) => a.atoms(out),
            ITerm::SubNat(a, b) => {
                a.atoms(out);
                b.atoms(out);
            }
        }
    }

    fn renumber(&self, map: &[Option<usize>]) -> ITerm {
        match self {
            ITerm::V(i) => ITerm::V(map[*i].expect("a used atom")),
            ITerm::OfNat(t) => ITerm::OfNat(t.renumber(map)),
            ITerm::NegSucc(t) => ITerm::NegSucc(t.renumber(map)),
            ITerm::Add(a, b) => ITerm::Add(Box::new(a.renumber(map)), Box::new(b.renumber(map))),
            ITerm::Neg(a) => ITerm::Neg(Box::new(a.renumber(map))),
            ITerm::MulLeft(k, a) => ITerm::MulLeft(*k, Box::new(a.renumber(map))),
            ITerm::MulRight(a, k) => ITerm::MulRight(Box::new(a.renumber(map)), *k),
            ITerm::SubNat(a, b) => ITerm::SubNat(a.renumber(map), b.renumber(map)),
        }
    }

    /// Its linear form: `Std.Omega.ITerm.lin`.
    fn lin(&self, n: usize) -> Option<Row> {
        Some(match self {
            ITerm::V(i) => {
                let mut row = Row::zero(n);
                row.a[*i] = 1;
                row
            }
            ITerm::OfNat(t) => t.lin(n)?,
            ITerm::NegSucc(t) => {
                let minus_one = Row {
                    c: -1,
                    a: vec![0; n],
                };
                add(&minus_one, &t.lin(n)?, -1)?
            }
            ITerm::Add(a, b) => add(&a.lin(n)?, &b.lin(n)?, 1)?,
            ITerm::Neg(a) => scale(&a.lin(n)?, -1)?,
            ITerm::MulLeft(k, a) | ITerm::MulRight(a, k) => scale(&a.lin(n)?, *k)?,
            ITerm::SubNat(a, b) => add(&a.lin(n)?, &b.lin(n)?, -1)?,
        })
    }

    fn term(&self, lib: &Lib) -> Term {
        match self {
            ITerm::V(i) => lib.ctor(lib.iv, vec![nat_term(*i as u64)]),
            ITerm::OfNat(t) => lib.ctor(lib.iof_nat, vec![t.term(lib)]),
            ITerm::NegSucc(t) => lib.ctor(lib.ineg_succ, vec![t.term(lib)]),
            ITerm::Add(a, b) => lib.ctor(lib.iadd, vec![a.term(lib), b.term(lib)]),
            ITerm::Neg(a) => lib.ctor(lib.ineg, vec![a.term(lib)]),
            ITerm::MulLeft(k, a) => lib.ctor(lib.imul_left, vec![lib.int(*k), a.term(lib)]),
            ITerm::MulRight(a, k) => lib.ctor(lib.imul_right, vec![a.term(lib), lib.int(*k)]),
            ITerm::SubNat(a, b) => lib.ctor(lib.isub_nat, vec![a.term(lib), b.term(lib)]),
        }
    }
}

/// The two sides of a fact or goal, quoted.
#[derive(Clone, Debug)]
enum Sides {
    Nat(NTerm, NTerm),
    Int(ITerm, ITerm),
}

impl Sides {
    fn atoms(&self, out: &mut BTreeSet<usize>) {
        match self {
            Sides::Nat(a, b) => {
                a.atoms(out);
                b.atoms(out);
            }
            Sides::Int(a, b) => {
                a.atoms(out);
                b.atoms(out);
            }
        }
    }
}

/// `b - a`: the row `0 <= b - a` that `a <= b` gives on `Int`
/// (`Std.Omega.ileRow`).
fn ile_row(a: &ITerm, b: &ITerm, n: usize) -> Option<Row> {
    add(&b.lin(n)?, &a.lin(n)?, -1)
}

/// `r + k * s`.
fn add(r: &Row, s: &Row, k: i128) -> Option<Row> {
    let mut out = r.clone();
    out.c = out.c.checked_add(k.checked_mul(s.c)?)?;
    for (x, &y) in out.a.iter_mut().zip(&s.a) {
        *x = x.checked_add(k.checked_mul(y)?)?;
    }
    Some(out)
}

fn scale(r: &Row, k: i128) -> Option<Row> {
    add(&Row::zero(r.a.len()), r, k)
}

/// `b - a`: the row `0 <= b - a` that `a <= b` gives (`Std.Omega.leRow`).
fn le_row(a: &NTerm, b: &NTerm, n: usize) -> Option<Row> {
    add(&b.lin(n)?, &a.lin(n)?, -1)
}

/// A fact form as `Std.Omega.Fact` has it, for the cases of a fact.
enum Form<'t> {
    Le(&'t NTerm, &'t NTerm),
    Lt(&'t NTerm, &'t NTerm),
    Eq(&'t NTerm, &'t NTerm),
}

/// The rows of `forms` (`Std.Omega.Facts.rows`).
fn form_rows(forms: &[Form], n: usize) -> Option<Vec<Row>> {
    let mut rows = Vec::new();
    for f in forms {
        match f {
            Form::Le(a, b) => rows.push(le_row(a, b, n)?),
            Form::Lt(a, b) => rows.push(le_row(&NTerm::Succ(Box::new((*a).clone())), b, n)?),
            Form::Eq(a, b) => {
                rows.push(le_row(a, b, n)?);
                rows.push(le_row(b, a, n)?);
            }
        }
    }
    Some(rows)
}

/// An operation atom found while quoting: atom `t` is `a op b`.
#[derive(Clone)]
struct Op {
    kind: OpKind,
    t: usize,
    a: NTerm,
    b: NTerm,
}

/// An atom: a `Nat` or `Int` subterm `arithmetic` doesn't look inside.
struct Atom {
    value: Value,
    /// Read back in full, for finding the same atom again.
    term: Term,
    /// Read back with its calls kept, for the certificate.
    written: Term,
    /// Whether it's an `Int`.
    int: bool,
    /// Why it's an atom, if that's because the fragment doesn't cover it.
    unsupported: Option<&'static str>,
}

/// A division atom found while quoting: atom `q` is `numerator / divisor`
/// for a number `divisor` (0 only as `Nat.divFuel fuel numerator 0`).
#[derive(Clone)]
struct Division {
    q: usize,
    numerator: Value,
    /// The fuel of the `Nat.divFuel` call the atom is: the numerator, or
    /// (after steps) a number at least as big.
    fuel: Value,
    quoted: NTerm,
    divisor: BigUint,
}

/// An `Int` division or remainder by a nonzero number found while quoting:
/// `numerator / divisor` or `numerator % divisor`, with the proof `ok` that
/// the divisor isn't 0.
#[derive(Clone)]
struct IntDivision {
    numerator: Value,
    divisor: Value,
}

#[derive(Default)]
struct Quoter {
    atoms: Vec<Atom>,
    /// What the operation atoms are, each atom at most once.
    ops: Vec<Op>,
    /// The division atoms, each at most once.
    divisions: Vec<Division>,
    /// The `Int` divisions and remainders, each numerator and divisor once.
    int_divisions: Vec<IntDivision>,
    /// The atoms that are products of two unknowns, with their factors and
    /// whether they're `Int`s.
    products: Vec<(usize, Value, Value, bool)>,
}

/// What [`recomputed`] made of a value.
enum Recomputed {
    /// A stuck call that computed further once computed again.
    Further(Value),
    /// The value as it was, with its read-back for [`Quoter::atom`] if one
    /// was made.
    Same(Option<Term>),
}

/// Steps a folded call may take to unfold in [`Quoter::unfolded_arithmetic`]
/// before it stays an atom, as small as the comparisons that find an atom
/// again.
const UNFOLD_WORK: u64 = 20_000;

/// Quoting stopped at an unsolved metavariable.
struct Unknown;

/// What [`Quoter::quote_step`] made of a value: its term, or the part of it
/// still to quote, with what goes around that part's term once it is quoted.
enum QuoteStep {
    Done(NTerm),
    Unknown,
    Within(Around, Value),
}

/// What goes around the term of the part of a value still to quote.
enum Around {
    /// Nothing: the part is the whole value, unfolded or recomputed.
    Nothing,
    /// `Succ t`, or `NLit k + t`.
    Plus(BigUint),
    /// `k * t`.
    MulLeft(BigUint),
    /// `t * k`.
    MulRight(BigUint),
    /// `a + t`.
    AddTo(NTerm),
    /// `a + (a + … + t)` with `n` copies of `a`.
    Copies(usize, NTerm),
}

impl Around {
    fn apply(self, t: NTerm) -> NTerm {
        match self {
            Around::Nothing => t,
            Around::Plus(k) if k == BigUint::from(1u32) => NTerm::Succ(Box::new(t)),
            Around::Plus(k) => NTerm::Add(Box::new(NTerm::Lit(k)), Box::new(t)),
            Around::MulLeft(k) => NTerm::MulLeft(k, Box::new(t)),
            Around::MulRight(k) => NTerm::MulRight(Box::new(t), k),
            Around::AddTo(a) => NTerm::Add(Box::new(a), Box::new(t)),
            Around::Copies(n, a) => {
                (0..n).fold(t, |t, _| NTerm::Add(Box::new(a.clone()), Box::new(t)))
            }
        }
    }
}

impl Quoter {
    /// The term of a `Nat` value, mirroring what it computes to.
    ///
    /// A sum's right operand, and the one operand of a `Succ`, a
    /// multiplication by a number or an unfolded call, is quoted in this
    /// loop rather than by a call of `quote`, so a long chain such as the
    /// `x + (x + … + 0)` that `853 * x` computes to takes no Rust stack per
    /// level (SW-5650: 2 KiB a level natively, and over the playground's
    /// guard at 850 levels). The parts are quoted in the same order as by
    /// recursion, so atoms are numbered the same.
    fn quote(
        &mut self,
        cx: &mut Ctx,
        lib: &Lib,
        value: &Value,
        span: Span,
    ) -> Result<std::result::Result<NTerm, Unknown>> {
        // What goes around the part in hand, innermost last.
        let mut around: Vec<Around> = Vec::new();
        let mut value = value.clone();
        let inner = loop {
            match self.quote_step(cx, lib, &value, span)? {
                QuoteStep::Done(t) => break t,
                QuoteStep::Unknown => return Ok(Err(Unknown)),
                QuoteStep::Within(a, part) => {
                    around.push(a);
                    value = part;
                }
            }
        };
        Ok(Ok(around.into_iter().rev().fold(inner, |t, a| a.apply(t))))
    }

    /// One level of [`Quoter::quote`].
    fn quote_step(
        &mut self,
        cx: &mut Ctx,
        lib: &Lib,
        value: &Value,
        span: Span,
    ) -> Result<QuoteStep> {
        let g = cx.g();
        let value = force(&g, value.clone())?;
        let (k, base) = stitchwort_core::native::view(&g, &value)?;
        let Some(base) = base else {
            return Ok(QuoteStep::Done(NTerm::Lit(k)));
        };
        if k != BigUint::default() {
            return Ok(QuoteStep::Within(Around::Plus(k), base));
        }
        let base = force(&g, base)?;
        if let Value::Neutral(Head::Meta(_), _) = base {
            return Ok(QuoteStep::Unknown);
        }
        if let Some((k, t)) = self.mul_left(cx, lib, &base)? {
            let limit = BigUint::from(MUL_LEFT_LIMIT);
            // Past the limit, a computed `t + (t + …)` has its copies past
            // the limit taken off as sums, as a sum written out would be,
            // and the rest read as `limit * t` (SW-5680). A folded `k * x`
            // isn't computed, so stays refused.
            if k > limit
                && !stitchwort_core::value::is_folded(&g, &base)
                && let Some((extra, rest)) = self.after_copies(cx, lib, &base, &k - &limit)?
            {
                let t = match self.quote(cx, lib, &t, span)? {
                    Ok(t) => t,
                    Err(Unknown) => return Ok(QuoteStep::Unknown),
                };
                return Ok(QuoteStep::Within(Around::Copies(extra, t), rest));
            }
            if k > limit {
                return Err(Diagnostic::error(
                    "E-ARITHMETIC",
                    format!("`arithmetic` doesn't take `{k} * …`: the number is too large"),
                )
                .with_label(span, format!("the goal or a fact multiplies by {k} on the left"))
                .with_note(format!(
                    "`k * x` computes to `x + (x + … + 0)` with `k` copies, which is slow to check for large `k`; `arithmetic` takes `k` up to {MUL_LEFT_LIMIT}"
                ))
                .with_note("write `x * k` instead, which stays as it is"));
            }
            return Ok(QuoteStep::Within(Around::MulLeft(k), t));
        }
        if let Some([a, b]) = call_args(&base, lib.add).as_deref() {
            // A sum's left operand is quoted by a call, so a left-nested sum
            // `a + b + c + …` still takes a level of the stack per `+`.
            cx.g().machine.budget.nesting("arithmetic tactic")?;
            let a = match self.quote(cx, lib, a, span)? {
                Ok(t) => t,
                Err(Unknown) => return Ok(QuoteStep::Unknown),
            };
            return Ok(QuoteStep::Within(Around::AddTo(a), b.clone()));
        }
        if let Some([a, b]) = call_args(&base, lib.mul).as_deref() {
            let (k, rest) = stitchwort_core::native::view(&g, b)?;
            if rest.is_none() {
                return Ok(QuoteStep::Within(Around::MulRight(k), a.clone()));
            }
            let (a, b) = (a.clone(), b.clone());
            let before = self.atoms.len();
            let i = self.atom(
                cx,
                base,
                Some("a product of two unknowns isn't linear"),
                false,
            )?;
            if i == before {
                self.products.push((i, a, b, false));
            }
            return Ok(QuoteStep::Done(NTerm::V(i)));
        }
        if let Some((kind, a, b)) = self.operation(cx, lib, &base)? {
            let t = self.atom(cx, base, None, false)?;
            if !self.ops.iter().any(|o| o.t == t)
                && let (Ok(a), Ok(b)) = (
                    self.quote(cx, lib, &a, span)?,
                    self.quote(cx, lib, &b, span)?,
                )
            {
                self.ops.push(Op { kind, t, a, b });
            }
            return Ok(QuoteStep::Done(NTerm::V(t)));
        }
        if let Some((numerator, fuel, divisor)) = self.division(cx, lib, &base)? {
            let q = self.atom(cx, base, None, false)?;
            if !self.divisions.iter().any(|d| d.q == q)
                && let Ok(quoted) = self.quote(cx, lib, &numerator, span)?
            {
                self.divisions.push(Division {
                    q,
                    numerator,
                    fuel,
                    quoted,
                    divisor,
                });
            }
            return Ok(QuoteStep::Done(NTerm::V(q)));
        }
        if let Some(unfolded) = self.unfolded_arithmetic(cx, lib, &base, false)? {
            return Ok(QuoteStep::Within(Around::Nothing, unfolded));
        }
        Ok(match self.stuck(cx, base, false)? {
            Ok(i) => QuoteStep::Done(NTerm::V(i)),
            Err(reduced) => QuoteStep::Within(Around::Nothing, reduced),
        })
    }

    /// An `Int` term, mirroring what it computes to as `quote` does for `Nat`.
    fn quote_int(
        &mut self,
        cx: &mut Ctx,
        lib: &Lib,
        value: &Value,
        span: Span,
    ) -> Result<std::result::Result<ITerm, Unknown>> {
        macro_rules! sub {
            ($e:expr) => {
                match $e? {
                    Ok(t) => t,
                    Err(u) => return Ok(Err(u)),
                }
            };
        }
        let value = force(&cx.g(), value.clone())?;
        if let Value::Ctor(d, c, fields) = &value
            && fields.len() == 1
            && (*d == lib.of_nat.0 && (*c == lib.of_nat.1 || *c == lib.neg_succ.1))
        {
            let inner = sub!(self.quote(cx, lib, &fields[0], span));
            return Ok(Ok(if *c == lib.of_nat.1 {
                ITerm::OfNat(inner)
            } else {
                ITerm::NegSucc(inner)
            }));
        }
        if let Value::Neutral(Head::Meta(_), _) = value {
            return Ok(Err(Unknown));
        }
        if let Some([a, b]) = call_args(&value, lib.int_add).as_deref() {
            let (a, b) = (a.clone(), b.clone());
            let a = sub!(self.quote_int(cx, lib, &a, span));
            let b = sub!(self.quote_int(cx, lib, &b, span));
            return Ok(Ok(ITerm::Add(Box::new(a), Box::new(b))));
        }
        if let Some([a]) = call_args(&value, lib.int_neg).as_deref() {
            let a = a.clone();
            let a = sub!(self.quote_int(cx, lib, &a, span));
            return Ok(Ok(ITerm::Neg(Box::new(a))));
        }
        if let Some([a, b]) = call_args(&value, lib.int_mul).as_deref() {
            let (a, b) = (a.clone(), b.clone());
            if let Some(k) = int_literal(cx, lib, &a)? {
                let b = sub!(self.quote_int(cx, lib, &b, span));
                return Ok(Ok(ITerm::MulLeft(k, Box::new(b))));
            }
            if let Some(k) = int_literal(cx, lib, &b)? {
                let a = sub!(self.quote_int(cx, lib, &a, span));
                return Ok(Ok(ITerm::MulRight(Box::new(a), k)));
            }
            let before = self.atoms.len();
            let i = self.atom(
                cx,
                value,
                Some("a product of two unknowns isn't linear"),
                true,
            )?;
            if i == before {
                self.products.push((i, a, b, true));
            }
            return Ok(Ok(ITerm::V(i)));
        }
        if let Some((m, n)) = self.sub_nat_nat(cx, lib, &value)? {
            let m = sub!(self.quote(cx, lib, &m, span));
            let n = sub!(self.quote(cx, lib, &n, span));
            return Ok(Ok(ITerm::SubNat(m, n)));
        }
        let division = call_args(&value, lib.int_div).or_else(|| call_args(&value, lib.int_mod));
        if let Some([x, d]) = division.as_deref()
            && int_literal(cx, lib, d)?.is_some_and(|k| k != 0)
        {
            let (x, d) = (x.clone(), d.clone());
            let i = self.atom(cx, value, None, true)?;
            let x_term = cx.quote_or_written(&x)?;
            let d_term = cx.quote_or_written(&d)?;
            let mut known = false;
            for e in &self.int_divisions {
                if crate::matching::same(&cx.quote_or_written(&e.numerator)?, &x_term)
                    && crate::matching::same(&cx.quote_or_written(&e.divisor)?, &d_term)
                {
                    known = true;
                    break;
                }
            }
            if !known {
                self.int_divisions.push(IntDivision {
                    numerator: x,
                    divisor: d,
                });
            }
            return Ok(Ok(ITerm::V(i)));
        }
        if let Some(unfolded) = self.unfolded_arithmetic(cx, lib, &value, true)? {
            return self.quote_int(cx, lib, &unfolded, span);
        }
        match self.stuck(cx, value, true)? {
            Ok(i) => Ok(Ok(ITerm::V(i))),
            Err(reduced) => self.quote_int(cx, lib, &reduced, span),
        }
    }

    /// `Int.subNatNat m n`, or what it computes to when `n - m` is stuck:
    /// `Int.subNatNatFrom m n (n - m)`.
    fn sub_nat_nat(&self, cx: &Ctx, lib: &Lib, value: &Value) -> Result<Option<(Value, Value)>> {
        if let Some([m, n]) = call_args(value, lib.sub_nat_nat).as_deref() {
            return Ok(Some((m.clone(), n.clone())));
        }
        let args = call_args(value, lib.sub_nat_nat_from);
        let Some([m, n, gap]) = args.as_deref() else {
            return Ok(None);
        };
        let gap = force(&cx.g(), gap.clone())?;
        let same = crate::matching::same;
        if let Some([n2, m2]) = call_args(&gap, lib.sub).as_deref()
            && same(&cx.quote_or_written(n2)?, &cx.quote_or_written(n)?)
            && same(&cx.quote_or_written(m2)?, &cx.quote_or_written(m)?)
        {
            return Ok(Some((m.clone(), n.clone())));
        }
        // `n - m` may have computed further: `(i + 1).toInt - 1` is
        // `Int.subNatNatFrom (i + 1) 1 (0 - i)`, since `1 - (i + 1)` takes a
        // step to `0 - i`. Compute `n - m` and compare.
        let gap_of = apps(
            Term::Def(lib.sub),
            vec![cx.quote_folded(n)?, cx.quote_folded(m)?],
        );
        let computed = force(&cx.g(), cx.eval(&gap_of)?)?;
        let matches = same(
            &cx.quote_or_written(&computed)?,
            &cx.quote_or_written(&gap)?,
        );
        Ok(matches.then(|| (m.clone(), n.clone())))
    }

    /// `x / k` for a number `k`: `Nat.div x k`, `Nat.divFuel f x k`
    /// (which it computes to, `f` being `x`), or `Nat.divStep b f x k`, which
    /// `Nat.divFuel (Succ f) x k` computes to once `x` has a number added:
    /// `(n + 1) / 2` is `Nat.divStep (1 <= n) n (n + 1) 2`, and `(n + 3) / 2`
    /// is one more than `Nat.divStep (1 <= n) (n + 1) (n + 1) 2`. Returns the
    /// numerator, the fuel and the divisor.
    fn division(
        &self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
    ) -> Result<Option<(Value, Value, BigUint)>> {
        let (numerator, fuel, divisor, step) =
            if let Some([fuel, n, d]) = call_args(value, lib.div_fuel).as_deref() {
                (n.clone(), fuel.clone(), d.clone(), false)
            } else if let Some([n, d]) = call_args(value, lib.div).as_deref() {
                (n.clone(), n.clone(), d.clone(), false)
            } else if let Some([_, fuel, n, d]) = call_args(value, lib.div_step).as_deref() {
                let fuel = Term::ctor(lib.succ.0, lib.succ.1, vec![cx.quote_folded(fuel)?]);
                // Only the step that `Nat.divFuel (Succ fuel) n d` takes, so
                // that the facts about that call are about this atom.
                let call = apps(
                    Term::Def(lib.div_fuel),
                    vec![fuel.clone(), cx.quote_folded(n)?, cx.quote_folded(d)?],
                );
                let computed = force(&cx.g(), cx.eval(&call)?)?;
                if !crate::matching::same(
                    &cx.quote_or_written(&computed)?,
                    &cx.quote_or_written(value)?,
                ) {
                    return Ok(None);
                }
                (n.clone(), cx.eval(&fuel)?, d.clone(), true)
            } else {
                return Ok(None);
            };
        // A divisor of 0 only as `Nat.divFuel f x 0`, which is what
        // `Nat.divZero`'s fact is about: a `Nat.divStep` by 0 always computes
        // (its comparison `Nat.leq 0 x` is `True`), so it isn't stuck here.
        Ok(match force(&cx.g(), divisor)? {
            Value::Nat(k) if *k != BigUint::default() || !step => {
                Some((numerator, fuel, (*k).clone()))
            }
            _ => None,
        })
    }

    /// `a - b`, `Nat.max a b` or `Nat.min a b`, including `max` and `min`
    /// after they've computed to `if Nat.leq a b then … else …`.
    fn operation(
        &self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
    ) -> Result<Option<(OpKind, Value, Value)>> {
        if let Some([a, b]) = call_args(value, lib.sub).as_deref() {
            return Ok(Some((OpKind::Sub, a.clone(), b.clone())));
        }
        if let Some([a, b]) = call_args(value, lib.max).as_deref() {
            return Ok(Some((OpKind::Max, a.clone(), b.clone())));
        }
        if let Some([a, b]) = call_args(value, lib.min).as_deref() {
            return Ok(Some((OpKind::Min, a.clone(), b.clone())));
        }
        let ite = call_args(value, lib.ite);
        let Some([_, c, then, otherwise]) = ite.as_deref() else {
            return Ok(None);
        };
        let c = force(&cx.g(), c.clone())?;
        let leq = call_args(&c, lib.leq);
        let Some([a, b]) = leq.as_deref() else {
            return Ok(None);
        };
        let g = cx.g();
        let trivial = cx.eval(&Term::ctor(lib.unit, 0, Vec::new()))?;
        let then = apply(&g, then.clone(), trivial.clone())?;
        let otherwise = apply(&g, otherwise.clone(), trivial)?;
        // `max (k + a) (k + b)` computes to `if Nat.leq a b then k + b else
        // k + a`: `Nat.leq` takes off the `Succ`s both sides share, and the
        // branches keep them. (With `+` computing on both sides, `min (x +
        // 1) (y + 1)` is `if Nat.leq x y then Succ x else Succ y`.) So take
        // the same `k` off each branch before comparing them with `a` and `b`.
        use stitchwort_core::native::{from_view, view};
        let (k_then, base_then) = view(&g, &then)?;
        let (k_otherwise, base_otherwise) = view(&g, &otherwise)?;
        let (k, then, otherwise) = match (base_then, base_otherwise) {
            (Some(t), Some(o)) if k_then == k_otherwise => (k_then, t, o),
            _ => (BigUint::default(), then, otherwise),
        };
        let then = cx.quote_or_written(&then)?;
        let otherwise = cx.quote_or_written(&otherwise)?;
        let (ta, tb) = (cx.quote_or_written(a)?, cx.quote_or_written(b)?);
        let same = crate::matching::same;
        let (a, b) = (
            from_view(k.clone(), Some(a.clone())),
            from_view(k, Some(b.clone())),
        );
        Ok(if same(&then, &tb) && same(&otherwise, &ta) {
            Some((OpKind::Max, a, b))
        } else if same(&then, &ta) && same(&otherwise, &tb) {
            Some((OpKind::Min, a, b))
        } else {
            None
        })
    }

    /// What is left of the sum `t + (t + …)` after its first `n` copies of
    /// `t`, with `n` as a `usize`; `None` if it has fewer than `n` sums.
    fn after_copies(
        &self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
        n: BigUint,
    ) -> Result<Option<(usize, Value)>> {
        let g = cx.g();
        let Ok(n) = usize::try_from(n) else {
            return Ok(None);
        };
        let mut rest = value.clone();
        for _ in 0..n {
            let forced = force(&g, rest)?;
            match call_args(&forced, lib.add).as_deref() {
                Some([_, next]) => rest = next.clone(),
                _ => return Ok(None),
            }
        }
        Ok(Some((n, rest)))
    }

    /// `k * t`: left folded as the call when `t` is a variable
    /// (`native::folds_mul`), and otherwise as it computes,
    /// `t + (t + … + t)` with `k >= 2` copies (the innermost `t + 0` is `t`:
    /// `+` computes on its second argument too, `nat_add.rs`).
    fn mul_left(&self, cx: &Ctx, lib: &Lib, value: &Value) -> Result<Option<(BigUint, Value)>> {
        let g = cx.g();
        if let Some([k, t]) = call_args(value, lib.mul).as_deref()
            && let Value::Nat(k) = k
            && stitchwort_core::value::is_folded(&g, value)
        {
            return Ok(Some(((**k).clone(), t.clone())));
        }
        let args = call_args(value, lib.add);
        let Some([t, _]) = args.as_deref() else {
            return Ok(None);
        };
        let t = t.clone();
        // The copies of `t` are the same value, so they read back the same
        // with their calls kept folded, which is cheap. Reading a copy back
        // unfolded costs the unfolding of every call in it:
        // `686 * ((m + 1) * Nat.log2 (m + 1))` took 360 million steps that
        // way (SW-5634). A part that differs folded isn't a copy, so it is
        // not read back unfolded: every sum `a + (b + …)` comes here, and
        // reading `a` and `b` back unfolded to find them different cost
        // std's `Set.foldInsertTimeAtMost` 221 million steps, with
        // `Nat.log2` of a fold's size in them (SW-5979). Two parts that are
        // equal only unfolded are still one atom when the sum is quoted
        // (`atom`'s conversion check). Unfolded read-back is only for a
        // part too large to read back folded.
        let level = cx.level();
        // `t` read back folded, once a part reads back as a term it could
        // equal. `t` is the first operand of the whole sum, so in a
        // left-nested sum it is the rest of the sum, and reading it back for
        // each of the sum's levels is quadratic (SW-7068). A term equals
        // another only at the same size, so `t` is read back to the size of
        // the part it is compared with, and a larger `t` is not the same.
        let t_folded: std::cell::OnceCell<Option<Term>> = std::cell::OnceCell::new();
        let t_unfolded = std::cell::OnceCell::new();
        let same_as_t = |x: &Value| -> Result<bool> {
            if let Ok(x_folded) = crate::check::quote_folded(&g, level, x) {
                let size = x_folded.subterms().count() as u64;
                // The cap is generous: it only has to be one an equal term
                // is under, whatever a node counts as in the read-back.
                let cap = size.saturating_mul(4).saturating_add(64);
                if let Some(t_folded) = t_folded.get() {
                    if let Some(t_folded) = t_folded {
                        return Ok(crate::matching::same(&x_folded, t_folded));
                    }
                } else {
                    match stitchwort_core::value::quote_folded_at_most(&g, level, &t, cap) {
                        Ok(Some(read)) => {
                            let same = crate::matching::same(&x_folded, &read);
                            let _ = t_folded.set(Some(read));
                            return Ok(same);
                        }
                        // Larger than a part that size, so not the same.
                        Ok(None) => return Ok(false),
                        // Too large to read back folded: compare unfolded.
                        Err(_) => {
                            let _ = t_folded.set(None);
                        }
                    }
                }
            }
            if t_unfolded.get().is_none() {
                let _ = t_unfolded.set(cx.quote_or_written(&t)?);
            }
            let t_term = t_unfolded.get().expect("set above");
            Ok(crate::matching::same(&cx.quote_or_written(x)?, t_term))
        };
        let mut count: u32 = 0;
        let mut current = value.clone();
        loop {
            let current_forced = force(&g, current)?;
            match call_args(&current_forced, lib.add).as_deref() {
                Some([x, rest]) => {
                    // The first part is `t` itself.
                    if count == 0 || same_as_t(x)? {
                        count = count.saturating_add(1);
                        current = rest.clone();
                        continue;
                    }
                    // When `t` is itself a sum `a + b`, the last copy is
                    // one more `+`, whose first part is `a`, not `t`.
                    if count >= 1 && same_as_t(&current_forced)? {
                        count = count.saturating_add(1);
                        return Ok(Some((BigUint::from(count), t)));
                    }
                    return Ok(None);
                }
                _ => {
                    let (k, base) = stitchwort_core::native::view(&g, &current_forced)?;
                    let zero = base.is_none() && k == BigUint::default();
                    // The last `t + 0` is `t` itself when `t` is stuck: `+`
                    // computes on its second argument too (`nat_add.rs`).
                    if !zero && same_as_t(&current_forced)? {
                        count = count.saturating_add(1);
                        return Ok((count >= 2).then_some((BigUint::from(count), t)));
                    }
                    return Ok((zero && count >= 2).then_some((BigUint::from(count), t)));
                }
            }
        }
    }

    /// What a call folded by name (a `decreasing` definition's call) unfolds
    /// to, if that is arithmetic `quote` can read: a number, `k + x`, or a
    /// sum, product, subtraction, `max`/`min` or division. `None` when the
    /// call isn't folded, is stuck, unfolds to something else (a call stuck on
    /// a variable unfolds to the definition's internal form, which as an atom
    /// would read worse than the call as written), or takes more than
    /// [`UNFOLD_WORK`] steps: `arithmetic` quotes every fact in scope, so an
    /// expensive call in one the goal doesn't need must not fail it. In each
    /// case the caller keeps the folded call as it is.
    fn unfolded_arithmetic(
        &self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
        int: bool,
    ) -> Result<Option<Value>> {
        let g = cx.g();
        let attempt = g.machine.budget.aside(
            Limits {
                work: UNFOLD_WORK,
                stack: 128 * 1024,
                size: 10_000,
                frames: 10_000,
                native_frames: 10_000,
            },
            || -> Result<Option<Value>> {
                let Some(unfolded) = unfold_folded(&g, value)? else {
                    return Ok(None);
                };
                let unfolded = force(&g, unfolded)?;
                let reads = if int {
                    self.reads_as_int(cx, lib, &unfolded)?
                } else {
                    self.reads_as_nat(cx, lib, &unfolded)?
                };
                Ok(reads.then_some(unfolded))
            },
        );
        // Running out is "keep the call", as `atom`'s comparisons take it.
        Ok(attempt.unwrap_or(None))
    }

    /// Whether `quote` takes `value` apart as something other than an atom.
    fn reads_as_nat(&self, cx: &Ctx, lib: &Lib, value: &Value) -> Result<bool> {
        let (k, base) = stitchwort_core::native::view(&cx.g(), value)?;
        Ok(base.is_none()
            || k != BigUint::default()
            || self.mul_left(cx, lib, value)?.is_some()
            || call_args(value, lib.add).is_some()
            || call_args(value, lib.mul).is_some()
            || self.operation(cx, lib, value)?.is_some()
            || self.division(cx, lib, value)?.is_some())
    }

    /// Whether `quote_int` takes `value` apart as something other than an atom.
    fn reads_as_int(&self, cx: &Ctx, lib: &Lib, value: &Value) -> Result<bool> {
        if let Value::Ctor(d, c, fields) = value
            && fields.len() == 1
            && *d == lib.of_nat.0
            && (*c == lib.of_nat.1 || *c == lib.neg_succ.1)
        {
            return Ok(true);
        }
        Ok(call_args(value, lib.int_add).is_some()
            || call_args(value, lib.int_neg).is_some()
            || call_args(value, lib.int_mul).is_some()
            || self.sub_nat_nat(cx, lib, value)?.is_some())
    }

    /// The atom `value` is, adding it if it's new; `int` says it's an `Int`.
    fn atom(
        &mut self,
        cx: &mut Ctx,
        value: Value,
        unsupported: Option<&'static str>,
        int: bool,
    ) -> Result<usize> {
        let written = cx.quote_folded(&value)?;
        self.atom_read(cx, value, written, None, unsupported, int)
    }

    /// The atom `written`, `value` read back with its calls kept, already is,
    /// if it has no unknown. A value read back the same way as an atom's
    /// value has the same normal form, so it is that atom, found without
    /// reading it back unfolded: a stuck call in a fact about a store built
    /// by inserting into a map reads back unfolded to a few hundred thousand
    /// nodes, and several facts in scope can share it (SW-6314).
    fn known(&self, written: &Term, int: bool) -> Option<usize> {
        if has_meta(written) {
            return None;
        }
        (self.atoms.iter()).position(|a| a.int == int && crate::matching::same(&a.written, written))
    }

    /// The atom for a stuck call met at the end of [`Quoter::quote_step`]
    /// or [`Quoter::quote_int`]: one already [`Quoter::known`], or what
    /// [`recomputed`] makes of it, as an atom if nothing.
    fn stuck(
        &mut self,
        cx: &mut Ctx,
        value: Value,
        int: bool,
    ) -> Result<std::result::Result<usize, Value>> {
        let written = cx.quote_folded(&value)?;
        if let Some(i) = self.known(&written, int) {
            return Ok(Ok(i));
        }
        Ok(match recomputed(cx, &value)? {
            Recomputed::Further(reduced) => Err(reduced),
            Recomputed::Same(read) => Ok(self.atom_read(cx, value, written, read, None, int)?),
        })
    }

    /// [`Quoter::atom`], with `value` read back with its calls kept, and
    /// unfolded as [`Ctx::quote_or_written`] reads it if `read` is given.
    fn atom_read(
        &mut self,
        cx: &mut Ctx,
        value: Value,
        written: Term,
        read: Option<Term>,
        unsupported: Option<&'static str>,
        int: bool,
    ) -> Result<usize> {
        if let Some(i) = self.known(&written, int) {
            return Ok(i);
        }
        let term = match read {
            Some(term) => term,
            None => cx.quote_or_written(&value)?,
        };
        if let Some(i) = self
            .atoms
            .iter()
            .position(|a| a.int == int && crate::matching::same(&a.term, &term))
        {
            return Ok(i);
        }
        if let Some(i) = self
            .atoms
            .iter()
            .position(|a| a.int == int && same_atom(cx, &a.value, &value))
        {
            return Ok(i);
        }
        // An unknown (`_`) in either atom is solved by unifying it with the
        // first earlier atom of the same shape that it fits; the goal's atoms
        // come first.
        for i in 0..self.atoms.len() {
            let earlier = &self.atoms[i].term;
            if self.atoms[i].int != int
                || !(has_meta(&term) || has_meta(earlier))
                || !same_shape(earlier, &term)
            {
                continue;
            }
            let _op = cx.g().machine.budget.attempt(Limits {
                work: 1_000_000,
                stack: 128 * 1024,
                size: 10_000,
                frames: 10_000,
                native_frames: 10_000,
            });
            let snapshot = crate::undo::Snapshot::take(cx);
            if cx.unify(&self.atoms[i].value, &value) == Ok(true) {
                return Ok(i);
            }
            snapshot.restore(cx);
        }
        self.atoms.push(Atom {
            value,
            term,
            written,
            int,
            unsupported,
        });
        Ok(self.atoms.len() - 1)
    }
}

/// Whether two atoms' values are convertible, within a small budget;
/// running out only means "not found the same". `conv` reads an unknown
/// solved since a value was made as its solution, so an atom kept from
/// before (a lemma's implicit argument, `List.map.failTime [a := ?0 xs] …`)
/// is the same as its η-expanded form met later (`l => f.time l` against
/// `f.time`, SW-5622).
pub(crate) fn same_atom(cx: &Ctx, earlier: &Value, value: &Value) -> bool {
    let g = cx.g();
    let _op = g.machine.budget.attempt(Limits {
        work: 20_000,
        stack: 128 * 1024,
        size: 10_000,
        frames: 10_000,
        native_frames: 10_000,
    });
    conv(&g, cx.level(), earlier, value) == Ok(true)
}

/// A stuck call computed again, if that gets further: it was stuck on an
/// unknown solved since, as `r.row` is once `r` is known to be
/// `{ row = 1, column = 0 }`. [`Recomputed::Same`] if it's no different, or
/// if it is too large to read back unfolded: computed again it would be as
/// large, and an atom either way.
fn recomputed(cx: &Ctx, value: &Value) -> Result<Recomputed> {
    if !matches!(value, Value::Neutral(Head::Def(_), _)) {
        return Ok(Recomputed::Same(None));
    }
    let (term, written) = crate::check::quote_or_written(&cx.g(), cx.level(), value)?;
    if written {
        return Ok(Recomputed::Same(Some(term)));
    }
    let again = force(&cx.g(), cx.eval(&term)?)?;
    if matches!(&again, Value::Neutral(Head::Def(_), _))
        && crate::matching::same(&cx.quote_or_written(&again)?, &term)
    {
        return Ok(Recomputed::Same(Some(term)));
    }
    Ok(Recomputed::Further(again))
}

/// `value` as an `Int` number, if it is one that fits in an `i128`.
fn int_literal(cx: &Ctx, lib: &Lib, value: &Value) -> Result<Option<i128>> {
    let Value::Ctor(d, c, fields) = force(&cx.g(), value.clone())? else {
        return Ok(None);
    };
    if d != lib.of_nat.0 || fields.len() != 1 {
        return Ok(None);
    }
    let (k, base) = stitchwort_core::native::view(&cx.g(), &fields[0])?;
    let Some(k) = base.is_none().then(|| i128::try_from(&k).ok()).flatten() else {
        return Ok(None);
    };
    Ok(if c == lib.of_nat.1 {
        Some(k)
    } else if c == lib.neg_succ.1 {
        k.checked_add(1).map(|k| -k)
    } else {
        None
    })
}

/// Whether `term` mentions a metavariable.
fn has_meta(term: &Term) -> bool {
    term.subterms().any(|(t, _)| matches!(t, Term::Meta(_)))
}

/// Whether `a` and `b` apply the same head to as many arguments, and take
/// the same fields of that.
fn same_shape(a: &Term, b: &Term) -> bool {
    // Fields of calls (`(f x).i`) by the call's shape and the same fields.
    let (a, fields_a) = peel_fields(a);
    let (b, fields_b) = peel_fields(b);
    let ((head_a, args_a), (head_b, args_b)) = (a.spine(), b.spine());
    fields_a == fields_b && args_a.len() == args_b.len() && crate::matching::same(head_a, head_b)
}

/// `term` without the projections outside it, and those, outermost first.
fn peel_fields(mut term: &Term) -> (&Term, Vec<(DataId, usize)>) {
    let mut fields = Vec::new();
    while let Term::Proj(d, i, inner) = term.strip_loc() {
        fields.push((*d, *i));
        term = inner;
    }
    (term, fields)
}

/// Two terms that apply the same head to the same arguments but one, and
/// that one pair.
fn one_argument_apart<'a>(a: &'a Term, b: &'a Term) -> Option<(&'a Term, &'a Term)> {
    let (head_a, args_a) = a.spine();
    let (head_b, args_b) = b.spine();
    if args_a.len() != args_b.len() || !crate::matching::same(head_a, head_b) {
        return None;
    }
    let mut differing = None;
    for (x, y) in args_a.iter().zip(&args_b) {
        if crate::matching::same(x, y) {
            continue;
        }
        if differing.is_some() {
            return None;
        }
        differing = Some((*x, *y));
    }
    differing
}

/// The innermost pair of arguments in which `a` and `b` differ, descending
/// through a differing argument that is itself the same call but for one
/// argument.
fn innermost_difference<'a>(mut a: &'a Term, mut b: &'a Term) -> (&'a Term, &'a Term) {
    while let Some((x, y)) = one_argument_apart(a, b) {
        a = x;
        b = y;
    }
    (a, b)
}

/// The scrutinee of an enclosing `match` that is written in one of `a` and
/// `b` and not in the other: the `match` replaced it in the other (in the
/// goal and in the hypotheses it mentioned), while a fact stated inside the
/// `match` still says it.
fn replaced_by_match(cx: &Ctx, a: &Term, b: &Term) -> Option<Term> {
    let g = cx.g();
    let level = cx.level();
    let mentions = |term: &Term, needle: &Term| {
        term.subterms()
            .any(|(t, binders)| binders == 0 && crate::matching::same(t, needle))
    };
    cx.scrutinees.iter().rev().find_map(|(base, needle, ..)| {
        let needle = needle.shift(&g, level - base, 0).ok()?;
        (mentions(a, &needle) != mentions(b, &needle)).then_some(needle)
    })
}

/// A hypothesis in scope, `h: l = r`, whose sides are what `x` and `y`
/// differ in (one side in each, either way round), said with the way each
/// rewrite turns: an equation's orientation (`next = color` from the
/// head case of `∈`) is otherwise only in its type, and a `rewrite` the
/// wrong way leaves the goal saying one where the facts say the other.
fn equation_between(cx: &Ctx, x: &Term, y: &Term) -> Option<String> {
    let g = cx.g();
    let mentions = |hay: &Term, needle: &Term| {
        hay.subterms()
            .any(|(t, binders)| binders == 0 && crate::matching::same(t, needle))
    };
    for l in (0..cx.level()).rev() {
        let Some(name) = cx.name_of_level(l) else {
            continue;
        };
        let Ok(Value::Eq(_, lhs, rhs)) = force(&g, cx.types[l].clone()) else {
            continue;
        };
        let (Some(lhs), Some(rhs)) = (cx.quote_for_note(&lhs), cx.quote_for_note(&rhs)) else {
            continue;
        };
        let apart = |a: &Term, b: &Term| {
            mentions(x, a) && !mentions(y, a) && mentions(y, b) && !mentions(x, b)
        };
        if !apart(&lhs, &rhs) && !apart(&rhs, &lhs) {
            continue;
        }
        let shown = |t: &Term| {
            stitchwort_core::pretty::term_for_message_in(&g, cx.e, &cx.shown_names(false), t)
        };
        let (l, r) = (shown(&lhs), shown(&rhs));
        return Some(format!(
            "`{name}: {l} = {r}` relates them: `rewrite {name}` turns `{l}` into `{r}`, and `rewrite <- {name}` turns `{r}` into `{l}`"
        ));
    }
    None
}

/// The subtraction atoms `x - y` (not remainders) that are not themselves
/// the operand of another subtraction, with the index of each atom.
fn plain_subtractions<'q>(cx: &Ctx, quoter: &'q Quoter) -> Vec<&'q Op> {
    quoter
        .ops
        .iter()
        .filter(|op| op.kind == OpKind::Sub && remainder(cx, quoter, op).is_none())
        .collect()
}

/// A note for the first `x - y` atom with no fact ordering `x` and `y`:
/// `Nat` subtraction truncates at 0, so `x - y` means `x` minus `y` only
/// given `y ≤ x`, and that is the fact the proof is likely missing. Returns
/// the note and the indices of the subtraction atoms it covers.
fn truncated_subtraction_note(
    cx: &Ctx,
    quoter: &Quoter,
    quoted: &[Quoted],
) -> Option<(String, Vec<usize>)> {
    let subtractions = plain_subtractions(cx, quoter);
    let is_op_atom = |t: &NTerm| matches!(t, NTerm::V(i) if subtractions.iter().any(|o| o.t == *i));
    let ordered = |op: &Op| {
        let (a, b) = (render(cx, quoter, &op.a), render(cx, quoter, &op.b));
        quoted.iter().any(|q| {
            let Sides::Nat(l, r) = &q.sides else {
                return false;
            };
            if !matches!(q.fact.kind, Kind::Le | Kind::NotLe | Kind::Eq) {
                return false;
            }
            let (l, r) = (render(cx, quoter, l), render(cx, quoter, r));
            (l == a && r == b) || (l == b && r == a)
        })
    };
    // The innermost subtraction is the one whose bound is missing: the
    // outer one is bounded by its own operand.
    let missing = subtractions
        .iter()
        .find(|op| !is_op_atom(&op.a) && !is_op_atom(&op.b) && !ordered(op))?;
    let arg = |t: &NTerm| {
        let s = render(cx, quoter, t);
        if s.contains(' ') { format!("({s})") } else { s }
    };
    let (x, y) = (arg(&missing.a), arg(&missing.b));
    let covered = subtractions.iter().map(|o| o.t).collect();
    Some((
        format!(
            "`Nat` subtraction stops at 0: `{x} - {y}` is only `{x}` minus `{y}` when `{y} ≤ {x}`, and no fact says so"
        ),
        covered,
    ))
}

/// A note naming two listed atoms that apply the same function to the same
/// arguments but one, so no fact can connect them without saying what the
/// differing arguments are.
fn atoms_differing_in_one_argument(
    cx: &Ctx,
    quoter: &Quoter,
    subtractions: &[usize],
) -> Option<String> {
    let shown = |t: &Term| {
        stitchwort_core::pretty::term_for_message_in(&cx.g(), cx.e, &cx.shown_names(false), t)
    };
    // Sizes are connected, through `Int.natAbsDichotomy`.
    let size = |value: &Value| {
        matches!(value, Value::Neutral(Head::Def(id), _)
            if cx.g().env.registry().is_def(Builtin::IntNatAbs, *id))
    };
    for (i, a) in quoter.atoms.iter().enumerate() {
        for (j, b) in quoter.atoms.iter().enumerate().skip(i + 1) {
            // Two subtractions are told apart by the truncation note instead.
            let both_subtractions = subtractions.contains(&i) && subtractions.contains(&j);
            if a.int != b.int || (size(&a.value) && size(&b.value)) || both_subtractions {
                continue;
            }
            let Some((x, y)) = one_argument_apart(&a.term, &b.term) else {
                continue;
            };
            let (x, y) = innermost_difference(x, y);
            let mut note = format!(
                "`{}` and `{}` differ only in `{}` and `{}`, and no fact connects them",
                atom_name(cx, quoter, i),
                atom_name(cx, quoter, j),
                shown(x),
                shown(y)
            );
            if let Some(scrutinee) = replaced_by_match(cx, &a.term, &b.term) {
                note.push_str(&format!(
                    "; these differ because the `match` on `{}` replaced it in one of them. State the fact before the `match`, or split with `if h:` instead",
                    shown(&scrutinee)
                ));
            } else if let Some(hint) = equation_between(cx, x, y) {
                note.push_str(&format!("; {hint}"));
            }
            return Some(note);
        }
    }
    None
}

/// A fact with its sides quoted (and, for an operation, its atom `t`).
struct Quoted {
    fact: Fact,
    t: Option<NTerm>,
    sides: Sides,
}

impl Quoted {
    fn t(&self) -> &NTerm {
        self.t.as_ref().expect("an operation fact has its atom")
    }

    /// The sides of a fact about `Nat`s.
    fn nat(&self) -> (&NTerm, &NTerm) {
        match &self.sides {
            Sides::Nat(a, b) => (a, b),
            Sides::Int(..) => unreachable!("a fact about `Nat`s"),
        }
    }

    /// Its rows, as `Std.Omega.Fact.rows` makes them.
    fn rows(&self, n: usize) -> Option<Vec<Row>> {
        if let Sides::Int(a, b) = &self.sides {
            return Some(match self.fact.kind {
                Kind::Le => vec![ile_row(a, b, n)?],
                Kind::NotLe => vec![ile_row(&b.succ(), a, n)?],
                Kind::Lt => vec![ile_row(&a.succ(), b, n)?],
                Kind::NotLt => vec![ile_row(b, a, n)?],
                Kind::Eq => vec![ile_row(a, b, n)?, ile_row(b, a, n)?],
                Kind::Ne => Vec::new(),
                Kind::Op(_) => unreachable!("operation facts are about `Nat`s"),
            });
        }
        let (a, b) = self.nat();
        Some(match self.fact.kind {
            Kind::Le => vec![le_row(a, b, n)?],
            Kind::Eq => vec![le_row(a, b, n)?, le_row(b, a, n)?],
            Kind::NotLe => vec![le_row(&NTerm::Succ(Box::new(b.clone())), a, n)?],
            Kind::Lt | Kind::NotLt => unreachable!("only `Int` facts are `Lt`/`NotLt`"),
            Kind::Ne => Vec::new(),
            Kind::Op(OpKind::Sub) => {
                let tb = NTerm::Add(Box::new(self.t().clone()), Box::new(b.clone()));
                vec![le_row(self.t(), a, n)?, le_row(a, &tb, n)?]
            }
            Kind::Op(OpKind::Max) => vec![le_row(a, self.t(), n)?, le_row(b, self.t(), n)?],
            Kind::Op(OpKind::Min) => vec![le_row(self.t(), a, n)?, le_row(self.t(), b, n)?],
        })
    }

    /// How many rows it has.
    fn row_count(&self) -> usize {
        match self.fact.kind {
            Kind::Ne => 0,
            Kind::Le | Kind::NotLe | Kind::Lt | Kind::NotLt => 1,
            Kind::Eq | Kind::Op(_) => 2,
        }
    }

    /// Its two cases' rows (`Std.Omega.Fact.left`/`right`), if it has cases.
    fn cases(&self, n: usize) -> Option<Option<(Vec<Row>, Vec<Row>)>> {
        if let Sides::Int(a, b) = &self.sides {
            return Some(match self.fact.kind {
                Kind::Ne => Some((
                    vec![ile_row(&a.succ(), b, n)?],
                    vec![ile_row(&b.succ(), a, n)?],
                )),
                _ => None,
            });
        }
        let (a, b) = self.nat();
        let (left, right) = match self.fact.kind {
            Kind::Le | Kind::Eq | Kind::NotLe | Kind::Lt | Kind::NotLt => return Some(None),
            Kind::Ne => (
                form_rows(&[Form::Lt(a, b)], n)?,
                form_rows(&[Form::Lt(b, a)], n)?,
            ),
            Kind::Op(OpKind::Sub) => {
                let t = self.t();
                let tb = NTerm::Add(Box::new(t.clone()), Box::new(b.clone()));
                let zero = NTerm::Lit(BigUint::default());
                (
                    form_rows(&[Form::Le(b, a), Form::Eq(&tb, a)], n)?,
                    form_rows(&[Form::Lt(a, b), Form::Eq(t, &zero)], n)?,
                )
            }
            Kind::Op(OpKind::Max) => (
                form_rows(&[Form::Le(a, b), Form::Eq(self.t(), b)], n)?,
                form_rows(&[Form::Lt(b, a), Form::Eq(self.t(), a)], n)?,
            ),
            Kind::Op(OpKind::Min) => (
                form_rows(&[Form::Le(a, b), Form::Eq(self.t(), a)], n)?,
                form_rows(&[Form::Lt(b, a), Form::Eq(self.t(), b)], n)?,
            ),
        };
        Some(Some((left, right)))
    }

    fn atoms(&self, out: &mut BTreeSet<usize>) {
        if let Some(t) = &self.t {
            t.atoms(out);
        }
        self.sides.atoms(out);
    }

    fn term(&self, lib: &Lib, map: &[Option<usize>]) -> Term {
        if let Sides::Int(a, b) = &self.sides {
            let which = match self.fact.kind {
                Kind::Le => lib.file,
                Kind::NotLe => lib.finotle,
                Kind::Lt => lib.filt,
                Kind::NotLt => lib.finotlt,
                Kind::Eq => lib.fieq,
                Kind::Ne => lib.fine,
                Kind::Op(_) => unreachable!("operation facts are about `Nat`s"),
            };
            let (a, b) = (a.renumber(map).term(lib), b.renumber(map).term(lib));
            return lib.ctor(which, vec![a, b]);
        }
        let (a, b) = self.nat();
        let (a, b) = (a.renumber(map).term(lib), b.renumber(map).term(lib));
        let which = match self.fact.kind {
            Kind::Le => lib.fle,
            Kind::Eq => lib.feq,
            Kind::NotLe => lib.fnotle,
            Kind::Lt | Kind::NotLt => unreachable!("only `Int` facts are `Lt`/`NotLt`"),
            Kind::Ne => lib.fne,
            Kind::Op(op) => {
                let which = match op {
                    OpKind::Sub => lib.fsub,
                    OpKind::Max => lib.fmax,
                    OpKind::Min => lib.fmin,
                };
                return lib.ctor(which, vec![self.t().renumber(map).term(lib), a, b]);
            }
        };
        lib.ctor(which, vec![a, b])
    }
}

/// The negated goal `Not (a <= b)`'s row (`Std.Omega.Goal.negRow` of `GLe a b`).
fn neg_goal_row(a: &NTerm, b: &NTerm, n: usize) -> Option<Row> {
    le_row(&NTerm::Succ(Box::new(b.clone())), a, n)
}

/// The rows of the goals' negations (`Std.Omega.Goal.negRow`), one per
/// refutation: an equation has two, `Void` one with no row.
fn negations(goal: &Goal, sides: Option<&Sides>, n: usize) -> Option<Vec<Option<Row>>> {
    Some(match (goal, sides) {
        (Goal::Eq(..), Some(Sides::Nat(a, b))) => {
            vec![Some(neg_goal_row(a, b, n)?), Some(neg_goal_row(b, a, n)?)]
        }
        (_, Some(Sides::Nat(a, b))) => vec![Some(neg_goal_row(a, b, n)?)],
        (Goal::IEq(..), Some(Sides::Int(a, b))) => {
            vec![
                Some(ile_row(&b.succ(), a, n)?),
                Some(ile_row(&a.succ(), b, n)?),
            ]
        }
        (Goal::ILt(..), Some(Sides::Int(a, b))) => vec![Some(ile_row(b, a, n)?)],
        (Goal::INotLe(..), Some(Sides::Int(a, b))) => vec![Some(ile_row(a, b, n)?)],
        (Goal::INotLt(..), Some(Sides::Int(a, b))) => vec![Some(ile_row(&a.succ(), b, n)?)],
        (_, Some(Sides::Int(a, b))) => vec![Some(ile_row(&b.succ(), a, n)?)],
        (_, None) => vec![None],
    })
}

/// A fact's sides, quoted as `Nat`s or `Int`s; `None` if one is unknown.
fn quote_fact(
    cx: &mut Ctx,
    lib: &Lib,
    quoter: &mut Quoter,
    fact: &Fact,
    span: Span,
) -> Result<Option<Sides>> {
    Ok(if fact.int {
        let Ok(a) = quoter.quote_int(cx, lib, &fact.a, span)? else {
            return Ok(None);
        };
        let Ok(b) = quoter.quote_int(cx, lib, &fact.b, span)? else {
            return Ok(None);
        };
        Some(Sides::Int(a, b))
    } else {
        let Ok(a) = quoter.quote(cx, lib, &fact.a, span)? else {
            return Ok(None);
        };
        let Ok(b) = quoter.quote(cx, lib, &fact.b, span)? else {
            return Ok(None);
        };
        Some(Sides::Nat(a, b))
    })
}

/// Proves a linear goal (or `Void`) from the facts in scope and `extra`,
/// splitting the disjunctions among them if it must.
fn linear(
    cx: &mut Ctx,
    lib: &Lib,
    goal: Goal,
    expected: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Term> {
    let mut splits = lib.limits.splits;
    linear_split(cx, lib, &goal, expected, extra, span, &[], &mut splits)
}

/// [`linear_once`]; if that fails, one disjunction among the facts split
/// (`Or.elim`, `Bool.orElim`), each case proved the same way with its side
/// as a fact, as Lean's `arithmetic` does (`splitDisjunction`). `split` holds the
/// disjunctions already split, with the depth each proof was read at;
/// `splits` is how many more splits may be made.
#[allow(clippy::too_many_arguments)]
fn linear_split(
    cx: &mut Ctx,
    lib: &Lib,
    goal: &Goal,
    expected: &Value,
    extra: &[Extra],
    span: Span,
    split: &[(Term, usize)],
    splits: &mut usize,
) -> Result<Term> {
    let (found, failure) = match linear_unsplit(cx, lib, goal, expected, extra, span)? {
        Unsplit::Proved(proof) => return Ok(proof),
        Unsplit::Again(extra) => {
            return linear_split(cx, lib, goal, expected, &extra, span, split, splits);
        }
        Unsplit::Failed(found, failure) => (found, failure),
    };
    let case = |cx: &mut Ctx, extra: &[Extra], split: &Split, splits: &mut usize| {
        linear_split(cx, lib, goal, expected, extra, span, split, splits)
    };
    split_first(
        cx, lib, expected, extra, found, split, splits, failure, span, case,
    )
}

/// What [`linear_unsplit`] found.
enum Unsplit {
    Proved(Term),
    /// Not proved, but worth trying again with these facts.
    Again(Vec<Extra>),
    /// Not proved: the disjunctions among the facts, and why.
    Failed(Vec<Disjunction>, Diagnostic),
}

/// [`linear_split`] before any split: [`linear_once`] on the facts as
/// they are. Out of line, so that the frame each split's cases stand on
/// doesn't hold what reading the facts takes (SW-6782).
#[inline(never)]
fn linear_unsplit(
    cx: &mut Ctx,
    lib: &Lib,
    goal: &Goal,
    expected: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Unsplit> {
    let reader = read_context(cx, lib, extra)?;
    let found = reader.disjunctions.clone();
    let snapshot = crate::undo::Snapshot::take(cx);
    let mut sizes = Vec::new();
    let failure = match linear_once(cx, lib, goal, expected, span, reader, &mut sizes) {
        Ok(proof) => return Ok(Unsplit::Proved(proof)),
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(e) => e,
    };
    snapshot.restore(cx);
    // Atoms `Int.natAbs t` the facts don't say anything about yet: try again
    // with `Int.natAbsDichotomy t` among them, a disjunction split like any
    // other (costing nothing when one side contradicts the facts at once).
    let dichotomies = nat_abs_dichotomies(cx, lib, extra, &sizes)?;
    if !dichotomies.is_empty() {
        let mut extra = extra.to_vec();
        extra.extend(dichotomies);
        return Ok(Unsplit::Again(extra));
    }
    Ok(Unsplit::Failed(found, failure))
}

/// The disjunctions already split, each proof with the depth it was read
/// at.
type Split = [(Term, usize)];

/// `expected` by splitting a disjunction of `found` that isn't in `split`
/// and whose sides both say something `arithmetic` reads, each case proved by
/// `case` with its side in scope; `failure` if there is none, or no splits
/// are left.
///
/// A disjunction one of whose sides contradicts the facts without any
/// splitting (a unit, as in DPLL) is taken first, and costs no split: its
/// other side is all that's left. Otherwise the first is split. So a fact
/// such as `(a <= b && c < d) = False` from a goal's other side, which only
/// one case of some other disjunction settles, waits until that case is
/// split rather than doubling every case before it.
#[allow(clippy::too_many_arguments)]
fn split_first(
    cx: &mut Ctx,
    lib: &Lib,
    expected: &Value,
    extra: &[Extra],
    found: Vec<Disjunction>,
    split: &Split,
    splits: &mut usize,
    failure: Diagnostic,
    span: Span,
    mut case: impl FnMut(&mut Ctx, &[Extra], &Split, &mut usize) -> Result<Term>,
) -> Result<Term> {
    let (d, closed, charged) = choose_split(
        cx, lib, expected, extra, found, split, splits, failure, span,
    )?;
    let mut split = split.to_vec();
    split.push((d.proof.clone(), cx.level()));
    let mut prove_case = |cx: &mut Ctx, side: &Value, splits: &mut usize| {
        assuming(cx, "case", side, extra, |cx, extra| {
            case(cx, extra, &split, splits).map_err(|e| {
                e.with_note(format!(
                    "in the case `{}` of the disjunction from {}",
                    cx.show(side),
                    d.origin
                ))
            })
        })
    };
    let (left, right) = match closed {
        Some((closed, true)) => (closed, prove_case(cx, &d.right, splits)?),
        Some((closed, false)) => (prove_case(cx, &d.left, splits)?, closed),
        None => {
            // A left case that closes with no split of its own makes the
            // split a step along a chain (`p ∨ (q ∨ (r ∨ …))`, as a
            // membership in a literal list unfolds), not a branching: it is
            // given back, so a chain costs what its right end costs. The
            // left case is tried first with no splits allowed, so splits
            // given back can't nest inside one another and every branching
            // is still counted. Only within `CHAIN` splits on one path: a
            // side can unfold to a new disjunction without end (a recursive
            // predicate), and the path's depth is what bounds the search
            // then.
            const CHAIN: usize = 64;
            let mut step = None;
            if charged && split.len() <= CHAIN {
                let snapshot = crate::undo::Snapshot::take(cx);
                match prove_case(cx, &d.left, &mut 0) {
                    Ok(left) => step = Some(left),
                    Err(e) if crate::undo::fatal(&e) => return Err(e),
                    Err(_) => snapshot.restore(cx),
                }
            }
            let left = match step {
                Some(left) => {
                    *splits += 1;
                    left
                }
                None => prove_case(cx, &d.left, splits)?,
            };
            (left, prove_case(cx, &d.right, splits)?)
        }
    };
    or_elim(cx, lib, expected, d, left, right)
}

/// [`split_first`]'s choice: the disjunction to split, the proof of a side
/// that contradicts the facts if there is one, and whether the split is
/// charged to `splits`. Out of line, so that the frame the cases stand on
/// doesn't hold what choosing takes (SW-6782).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn choose_split(
    cx: &mut Ctx,
    lib: &Lib,
    expected: &Value,
    extra: &[Extra],
    found: Vec<Disjunction>,
    split: &Split,
    splits: &mut usize,
    failure: Diagnostic,
    span: Span,
) -> Result<Chosen> {
    let mut open = Vec::new();
    for d in found {
        let mut done = false;
        for (proof, level) in split {
            if crate::matching::same(&proof.shift(&cx.g(), cx.level() - level, 0)?, &d.proof) {
                done = true;
            }
        }
        // A side that says nothing `arithmetic` reads leaves its case as hard as
        // before.
        if done || !says_something(cx, lib, &d.left)? || !says_something(cx, lib, &d.right)? {
            continue;
        }
        open.push(d);
    }
    let mut unit = None;
    if is_prop(cx, expected)?.is_some() {
        'units: for (i, d) in open.iter().enumerate() {
            for (side, left) in [(&d.left, true), (&d.right, false)] {
                if let Some(closed) = refuted_case(cx, lib, expected, side, extra, span)? {
                    unit = Some((i, Some((closed, left))));
                    break 'units;
                }
            }
        }
    }
    let mut charged = false;
    let (i, closed) = match unit {
        Some(unit) => unit,
        None => {
            let Some(d) = open.first() else {
                return Err(failure);
            };
            if *splits == 0 {
                return Err(failure.with_note(format!(
                    "`arithmetic` splits at most {} disjunctions among the facts, and more are left (the one from {}); split some by `match` first",
                    lib.limits.splits, d.origin
                )));
            }
            *splits -= 1;
            charged = true;
            (0, None)
        }
    };
    Ok((open.swap_remove(i), closed, charged))
}

/// What [`choose_split`] chose: the disjunction, the proof of the side
/// that contradicts the facts (`true` for the left) if there is one, and
/// whether the split is charged.
type Chosen = (Disjunction, Option<(Term, bool)>, bool);

/// `d.proof` eliminated into `expected` by the proofs of its two cases.
#[inline(never)]
fn or_elim(
    cx: &mut Ctx,
    lib: &Lib,
    expected: &Value,
    d: Disjunction,
    left: Term,
    right: Term,
) -> Result<Term> {
    let goal_term = cx.quote_folded(expected)?;
    Ok(match &d.bools {
        Some((p, q)) => {
            let elim = Term::Def(lib.or_elim);
            let elim = Term::app_icit(elim, cx.quote_folded(p)?, Icit::Implicit);
            let elim = Term::app_icit(elim, cx.quote_folded(q)?, Icit::Implicit);
            let elim = Term::app_icit(elim, goal_term, Icit::Implicit);
            apps(elim, vec![d.proof, left, right])
        }
        None => {
            let implicit = |t: Term, arg: Term| Term::app_icit(t, arg, Icit::Implicit);
            let elim = implicit(Term::Def(lib.prop_or_elim), cx.quote_folded(&d.left)?);
            let elim = implicit(elim, cx.quote_folded(&d.right)?);
            let elim = implicit(elim, goal_term);
            apps(elim, vec![d.proof, left, right])
        }
    })
}

/// `case => …` proving `expected` with `case: side` in scope, if the facts
/// with `side` contradict each other without splitting anything; `None`
/// (with nothing kept) if they don't.
fn refuted_case(
    cx: &mut Ctx,
    lib: &Lib,
    expected: &Value,
    side: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Option<Term>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let void = Value::Data(lib.void, Vec::new().into());
    let made = assuming(cx, "case", side, extra, |cx, extra| {
        let reader = read_context(cx, lib, extra)?;
        let proof = linear_once(cx, lib, &Goal::Void, &void, span, reader, &mut Vec::new())?;
        let which = match is_prop(cx, expected)? {
            Some(false) => lib.absurd,
            _ => lib.exfalso,
        };
        Ok(lemma(cx, which, &[both(cx, expected)?, (proof, void.clone())])?.0)
    });
    match made {
        Ok(term) => Ok(Some(term)),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => {
            snapshot.restore(cx);
            Ok(None)
        }
    }
}

/// The hypotheses in scope and `extra`, read.
fn read_context<'l>(cx: &mut Ctx, lib: &'l Lib, extra: &[Extra]) -> Result<Reader<'l>> {
    let mut reader = Reader {
        lib,
        facts: Vec::new(),
        disjunctions: Vec::new(),
        skipped: Vec::new(),
        waiting: Vec::new(),
    };
    for level in 0..cx.level() {
        // In a case `cases` made, a hypothesis it has copied is read as its
        // latest copy only: the earlier ones say less (`cases.rs`).
        if cx.cases.is_some() && crate::cases::stale(cx, level) {
            continue;
        }
        let name = cx
            .name_of_level(level)
            .map_or_else(|| cx.names[level].to_string(), str::to_string);
        let proof = Term::Var(cx.level() - 1 - level);
        let ty = cx.types[level].clone();
        if cx.lets[level].is_some()
            && let Some(note) = waiting_note(cx, lib, &name, &ty)?
        {
            reader.waiting.push(note);
        }
        if let Some(note) = unknown_type_note(cx, &name, &ty)? {
            reader.waiting.push(note);
        }
        reader.read(cx, proof, &ty, &name, 0)?;
    }
    for (name, term, ty) in cx.visible_locals()? {
        if let Some(note) = unknown_type_note(cx, &name, &ty)? {
            reader.waiting.push(note);
        }
        reader.read(cx, term, &ty, &name, 0)?;
    }
    for e in extra {
        let before = reader.facts.len() + reader.disjunctions.len();
        reader.read(cx, e.term.clone(), &e.ty, &e.name, 0)?;
        if reader.facts.len() + reader.disjunctions.len() == before {
            reader.waiting.push(format!(
                "`arithmetic` couldn't use {}: `{}` isn't an arithmetic fact it reads",
                e.written
                    .as_ref()
                    .map_or_else(|| e.name.clone(), |text| format!("listed fact `{text}`")),
                cx.show(&e.ty)
            ));
        }
    }
    Ok(reader)
}

/// Whether `ty` is an unsolved unknown that could stand for a fact, or an
/// equality whose type is such an unknown: `arithmetic` can't read a hypothesis
/// of that type yet. An unknown of `Type` (`?a` for a value, as a lambda
/// parameter gets) is not a fact, so it's no reason to say the type isn't
/// known. When the unknown's own type can't be told, it isn't either.
fn unknown_type(cx: &Ctx, ty: &Value) -> Result<bool> {
    Ok(match force(&cx.g(), ty.clone())? {
        Value::Neutral(Head::Meta(m), spine) => meta_is_prop(cx, m, &spine)?,
        Value::Eq(inner, _, _) => matches!(
            force(&cx.g(), (*inner).clone())?,
            Value::Neutral(Head::Meta(_), _)
        ),
        _ => false,
    })
}

/// Whether the unknown `m`, applied to `spine`, is a proposition: its type
/// is known and is `Prop` (`MetaStore::meta_type` gives it for the first
/// `arity` arguments). Anything else, including a type not recorded, is not.
fn meta_is_prop(cx: &Ctx, m: usize, spine: &[Elim]) -> Result<bool> {
    use stitchwort_core::Sort;
    let g = cx.g();
    let Some((mut ty, arity)) = cx.metas().meta_type(m) else {
        return Ok(false);
    };
    if spine.len() < arity {
        return Ok(false);
    }
    for elim in &spine[arity..] {
        let Elim::App(arg, _) = elim else {
            return Ok(false);
        };
        let Value::Pi(_, _, _, cod, _) = force(&g, ty)? else {
            return Ok(false);
        };
        ty = cod.apply(&g, arg.clone())?;
    }
    Ok(matches!(force(&g, ty)?, Value::Sort(Sort::Prop)))
}

/// A note for a local hypothesis called `name` whose type isn't known yet:
/// `arithmetic` skips it, so the failure says why it's missing from the facts.
fn unknown_type_note(cx: &Ctx, name: &str, ty: &Value) -> Result<Option<String>> {
    Ok(unknown_type(cx, ty)?
        .then(|| format!("`{name}`'s type isn't known yet here, so arithmetic couldn't use it")))
}

/// A note for a `let` called `name` whose type is a function ending in a
/// fact: `arithmetic` can't use it, and the note says which arguments it wants.
fn waiting_note(cx: &mut Ctx, lib: &Lib, name: &str, ty: &Value) -> Result<Option<String>> {
    let Some(params) = waiting_fact(cx, lib, ty)? else {
        return Ok(None);
    };
    let arguments: Vec<String> = params.iter().map(|p| format!("`{p}`")).collect();
    let arguments = match arguments.len() {
        1 => format!("an argument ({})", arguments[0]),
        _ => format!("arguments ({})", crate::named::list(arguments)),
    };
    Ok(Some(format!(
        "`{name}` is a function still waiting for {arguments}, so arithmetic can't use it as a fact"
    )))
}

/// The explicit parameters of `ty` that are still waiting, when its result
/// is a fact `arithmetic` reads. A function type whose result is not a fact is
/// `None`, as is anything that isn't a function.
fn waiting_fact(cx: &mut Ctx, lib: &Lib, ty: &Value) -> Result<Option<Vec<Name>>> {
    // The parameters are bound while the result is read: reading it reads
    // its parts back as terms, which may mention them.
    let mark = cx.mark();
    let found = waiting_fact_bound(cx, lib, ty);
    cx.reset(mark);
    found
}

/// [`waiting_fact`], binding the parameters in `cx` as it goes.
fn waiting_fact_bound(cx: &mut Ctx, lib: &Lib, ty: &Value) -> Result<Option<Vec<Name>>> {
    let mut ty = ty.clone();
    let mut params: Vec<Name> = Vec::new();
    loop {
        match force(&cx.g(), ty.clone())? {
            Value::Pi(name, icit, dom, cod, _) => {
                if icit == Icit::Explicit {
                    params.push(name.clone());
                }
                ty = cod.apply(&cx.g(), cx.fresh_var(&dom))?;
                cx.bind_hidden(name, (*dom).clone());
            }
            result => {
                if params.is_empty() {
                    return Ok(None);
                }
                return Ok(says_something(cx, lib, &result)?.then_some(params));
            }
        }
    }
}

/// Whether reading a hypothesis of type `prop` finds a fact or a
/// disjunction.
fn says_something(cx: &Ctx, lib: &Lib, prop: &Value) -> Result<bool> {
    let mut reader = Reader {
        lib,
        facts: Vec::new(),
        disjunctions: Vec::new(),
        skipped: Vec::new(),
        waiting: Vec::new(),
    };
    reader.read(cx, Term::Var(0), prop, "", 0)?;
    Ok(!reader.facts.is_empty() || !reader.disjunctions.is_empty())
}

/// `name => body`, with `body` made with `name: p` in scope and `extra`
/// moved under the binder.
fn assuming(
    cx: &mut Ctx,
    name: &str,
    p: &Value,
    extra: &[Extra],
    body: impl FnOnce(&mut Ctx, &[Extra]) -> Result<Term>,
) -> Result<Term> {
    let mut shifted = Vec::new();
    for e in extra {
        shifted.push(Extra {
            term: e.term.shift(&cx.g(), 1, 0)?,
            ty: e.ty.clone(),
            name: e.name.clone(),
            written: e.written.clone(),
        });
    }
    let mark = cx.mark();
    cx.bind_hidden(name.into(), p.clone());
    let made = body(cx, &shifted);
    cx.reset(mark);
    Ok(Term::Lam(
        name.into(),
        Icit::Explicit,
        Rc::new(made?),
        ProofMark::Unknown,
    ))
}

/// `Int.natAbsDichotomy t` for each `t` in `sizes` (the arguments of the
/// atoms `Int.natAbs t` that quoting found), as facts given by term, leaving
/// out those already in `extra`. Its type is
/// `(0 ≤ t ∧ (Int.natAbs t).toInt = t) ∨ (t < 0 ∧ (Int.natAbs t).toInt = 0 - t)`,
/// proved in std by cases on `t` (`OfNat n`: both sides are `byComputing`; `NegSucc
/// n`: likewise), so the kernel checks the fact like any lemma application.
fn nat_abs_dichotomies(
    cx: &mut Ctx,
    lib: &Lib,
    extra: &[Extra],
    sizes: &[Value],
) -> Result<Vec<Extra>> {
    let mut known = Vec::new();
    for e in extra {
        known.push(cx.quote_or_written(&e.ty)?);
    }
    let mut made = Vec::new();
    for t in sizes {
        let (term, ty) = lemma(cx, lib.nat_abs_dichotomy, &[both(cx, t)?])?;
        let quoted = cx.quote_or_written(&ty)?;
        if known.iter().any(|k| crate::matching::same(k, &quoted)) {
            continue;
        }
        known.push(quoted);
        let shown = cx.show(t);
        let argument = if shown.contains(' ') {
            format!("({shown})")
        } else {
            shown
        };
        made.push(Extra {
            term,
            ty,
            name: format!("`Int.natAbsDichotomy {argument}`"),
            written: None,
        });
    }
    Ok(made)
}

/// Proves a linear goal (or `Void`) from the facts `reader` read. `sizes`
/// gets the argument `t` of each atom `Int.natAbs t`, for
/// [`nat_abs_dichotomies`] should this fail.
fn linear_once(
    cx: &mut Ctx,
    lib: &Lib,
    goal: &Goal,
    expected: &Value,
    span: Span,
    reader: Reader,
    sizes: &mut Vec<Value>,
) -> Result<Term> {
    let mut quoter = Quoter::default();
    let unknown = |what: &str| {
        Diagnostic::error("E-ARITHMETIC", "`arithmetic` needs to know the goal")
            .with_label(span, format!("{what} still has unknowns the compiler hasn't worked out"))
            .with_note("give the missing arguments, or a type annotation, so the goal is known before `arithmetic`")
    };
    let sides = match goal {
        Goal::Le(a, b) | Goal::Eq(a, b) => {
            let a = quoter
                .quote(cx, lib, a, span)?
                .map_err(|_| unknown("the goal"))?;
            let b = quoter
                .quote(cx, lib, b, span)?
                .map_err(|_| unknown("the goal"))?;
            Some(Sides::Nat(a, b))
        }
        Goal::ILe(a, b)
        | Goal::ILt(a, b)
        | Goal::INotLe(a, b)
        | Goal::INotLt(a, b)
        | Goal::IEq(a, b) => {
            let a = quoter
                .quote_int(cx, lib, a, span)?
                .map_err(|_| unknown("the goal"))?;
            let b = quoter
                .quote_int(cx, lib, b, span)?
                .map_err(|_| unknown("the goal"))?;
            Some(Sides::Int(a, b))
        }
        Goal::Void => None,
    };
    let mut quoted: Vec<Quoted> = Vec::new();
    for fact in reader.facts {
        if let Some(sides) = quote_fact(cx, lib, &mut quoter, &fact, span)? {
            quoted.push(Quoted {
                fact,
                t: None,
                sides,
            });
        }
    }
    // What each division atom is: on `Nat`, `q = x / k` has `q * k ≤ x` and
    // `x < (q + 1) * k`; on `Int`, `x / k` and `x % k` have
    // `k * (x / k) + x % k = x`, `0 ≤ x % k` and `x % k < |k|`. Quoting these
    // may find more divisions.
    let (mut next_division, mut next_int_division) = (0, 0);
    loop {
        let facts = if next_division < quoter.divisions.len() {
            let division = quoter.divisions[next_division].clone();
            next_division += 1;
            division_facts(cx, lib, &quoter, &division)?
        } else if next_int_division < quoter.int_divisions.len() {
            let division = quoter.int_divisions[next_int_division].clone();
            next_int_division += 1;
            int_division_facts(cx, lib, &division)?
        } else {
            break;
        };
        for fact in facts {
            if let Some(sides) = quote_fact(cx, lib, &mut quoter, &fact, span)? {
                quoted.push(Quoted {
                    fact,
                    t: None,
                    sides,
                });
            }
        }
    }
    for atom in &quoter.atoms {
        if let Some([t]) = call_args(&atom.value, lib.nat_abs).as_deref() {
            sizes.push(t.clone());
        }
    }
    // What each operation atom is, proved by `byComputing`: the environment holds
    // the atom's own term.
    for op in quoter.ops.clone() {
        let atom = &quoter.atoms[op.t];
        let nat = Rc::new(Value::Data(lib.nat, Vec::new().into()));
        let prop = Value::Eq(
            nat.into(),
            Rc::new(atom.value.clone()).into(),
            Rc::new(atom.value.clone()).into(),
        );
        let fact = Fact {
            kind: Kind::Op(op.kind),
            int: false,
            a: atom.value.clone(),
            b: atom.value.clone(),
            proof: Term::Refl,
            prop,
            origin: format!("what `{}` is", atom_name(cx, &quoter, op.t)),
        };
        quoted.push(Quoted {
            fact,
            t: Some(NTerm::V(op.t)),
            sides: Sides::Nat(op.a, op.b),
        });
    }
    // `x * y` and `y * x` are two atoms, related by `Nat.mulComm x y` (or
    // `Int.mulComm`).
    for (k, (i, x, y, int)) in quoter.products.iter().enumerate() {
        let (tx, ty) = (cx.quote_or_written(x)?, cx.quote_or_written(y)?);
        for (j, x2, y2, int2) in &quoter.products[k + 1..] {
            let same = crate::matching::same;
            if int != int2
                || !(same(&tx, &cx.quote_or_written(y2)?) && same(&ty, &cx.quote_or_written(x2)?))
            {
                continue;
            }
            let (which, name) = if *int {
                (lib.int_mul_comm, "Int.mulComm")
            } else {
                (lib.mul_comm, "Nat.mulComm")
            };
            let (proof, prop) = lemma(cx, which, &[both(cx, x)?, both(cx, y)?])?;
            let fact = Fact {
                kind: Kind::Eq,
                int: *int,
                a: quoter.atoms[*i].value.clone(),
                b: quoter.atoms[*j].value.clone(),
                proof,
                prop,
                origin: format!("`{name} {} {}`", cx.show(x), cx.show(y)),
            };
            let sides = if *int {
                Sides::Int(ITerm::V(*i), ITerm::V(*j))
            } else {
                Sides::Nat(NTerm::V(*i), NTerm::V(*j))
            };
            quoted.push(Quoted {
                fact,
                t: None,
                sides,
            });
        }
    }
    let n = quoter.atoms.len();
    let too_large = || {
        Diagnostic::error(
            "E-ARITHMETIC",
            "`arithmetic` can't handle numbers this large",
        )
        .with_label(
            span,
            "a number in the goal or a fact is too large for the search",
        )
    };
    // The facts' rows, flattened, and which fact each comes from.
    let mut rows: Vec<(Source, Row)> = Vec::new();
    let mut fact_of_row: Vec<(usize, usize)> = Vec::new();
    for (f, q) in quoted.iter().enumerate() {
        for (offset, row) in q.rows(n).ok_or_else(too_large)?.into_iter().enumerate() {
            rows.push((Source::Input(rows.len()), row));
            fact_of_row.push((f, offset));
        }
    }
    let mut cases: Vec<Case> = Vec::new();
    for (f, q) in quoted.iter().enumerate() {
        if let Some((left, right)) = q.cases(n).ok_or_else(too_large)? {
            cases.push(Case {
                fact: f,
                left,
                right,
            });
        }
    }
    let ints: Vec<bool> = quoter.atoms.iter().map(|a| a.int).collect();
    let mut certs: Vec<Cert> = Vec::new();
    for neg in negations(goal, sides.as_ref(), n).ok_or_else(too_large)? {
        let mut problem_rows = rows.clone();
        if let Some(neg) = &neg {
            problem_rows.push((Source::NegGoal, neg.clone()));
        }
        let problem = Problem {
            n,
            rows: problem_rows,
            cases: cases.clone(),
            ints: ints.clone(),
        };
        match search::refute(&problem, lib.limits) {
            Ok(cert) => {
                if !search::replay(&problem, &cert) {
                    return Err(internal(
                        span,
                        "the search's certificate doesn't replay".into(),
                    ));
                }
                certs.push(cert);
            }
            Err(failure) => {
                let what = if neg.is_some() {
                    "the facts and the goal's negation"
                } else {
                    "the facts"
                };
                // Shown only now: a goal can be large to print, and most
                // calls succeed.
                let shown = show_goal(cx, &quoter, goal, sides.as_ref(), expected);
                return Err(failed(
                    cx,
                    &shown,
                    what,
                    &quoted,
                    &quoter,
                    &reader.skipped,
                    &reader.waiting,
                    &failure,
                    span,
                ));
            }
        }
    }
    emit(
        cx,
        lib,
        goal,
        expected,
        sides,
        &quoted,
        &fact_of_row,
        &quoter,
        &certs,
        span,
    )
}

/// The facts saying what `x / k` and `x % k` are on `Int`, for a number `k`
/// other than 0, from `Int.divAddMod x k`, `Int.modNonneg x k` and
/// `Int.modLtAbs x k`. The last two take `k ≠ 0`, by `Int.neZeroOfNatAbs k
/// rfl`.
fn int_division_facts(cx: &Ctx, lib: &Lib, division: &IntDivision) -> Result<Vec<Fact>> {
    let numerator = both(cx, &division.numerator)?;
    let divisor = both(cx, &division.divisor)?;
    let (nonzero, _) = lemma(
        cx,
        lib.int_ne_zero,
        &[divisor.clone(), (Term::Refl, Value::Refl)],
    )?;
    let nonzero = (nonzero.clone(), cx.eval(&nonzero)?);
    let law = [numerator.clone(), divisor.clone()];
    let bounds = [numerator, divisor, nonzero];
    let origin = format!(
        "what `{} / {}` and `{} % {}` are",
        cx.show(&division.numerator),
        cx.show(&division.divisor),
        cx.show(&division.numerator),
        cx.show(&division.divisor)
    );
    let mut reader = Reader {
        lib,
        facts: Vec::new(),
        disjunctions: Vec::new(),
        skipped: Vec::new(),
        waiting: Vec::new(),
    };
    for (which, args) in [
        (lib.int_div_add_mod, &law[..]),
        (lib.int_mod_nonneg, &bounds[..]),
        (lib.int_mod_lt_abs, &bounds[..]),
    ] {
        let (proof, prop) = lemma(cx, which, args)?;
        reader.read(cx, proof, &prop, &origin, 0)?;
    }
    Ok(reader.facts)
}

/// The facts saying what `division`'s atom `q = x / k` is, from
/// `Nat.divFuelLe x x k` and `Nat.divFuelBound x x k`, or for `k = 0` from
/// `Nat.divFuelZero`.
fn division_facts(cx: &Ctx, lib: &Lib, quoter: &Quoter, division: &Division) -> Result<Vec<Fact>> {
    let number = |k: BigUint| (nat_term(k.clone()), Value::Nat(Rc::new(k)));
    let numerator = both(cx, &division.numerator)?;
    let fuel = both(cx, &division.fuel)?;
    let origin = format!("what `{}` is", atom_name(cx, quoter, division.q));
    let mut reader = Reader {
        lib,
        facts: Vec::new(),
        disjunctions: Vec::new(),
        skipped: Vec::new(),
        waiting: Vec::new(),
    };
    // `x / 0`: the atom is `Nat.divFuel f x 0`, and `Nat.divFuelZero f x`
    // proves it is 0 (by cases on the fuel `f`: `Nat.divFuel 0 x 0` is 0,
    // and `Nat.divFuel (f + 1) x 0` takes a `Nat.divStep` that stops at the
    // divisor 0). Then `x % 0`, which computes to `x - (x / 0) * 0`, is `x`.
    if division.divisor == BigUint::default() {
        let (proof, prop) = lemma(cx, lib.div_fuel_zero, &[fuel, numerator])?;
        reader.read(cx, proof, &prop, &origin, 0)?;
        return Ok(reader.facts);
    }
    let divisor = number(division.divisor.clone());
    let low = lemma(
        cx,
        lib.div_fuel_le,
        &[fuel.clone(), numerator.clone(), divisor.clone()],
    )?;
    let nonzero = lemma(cx, lib.succ_not_zero, &[number(&division.divisor - 1u32)])?;
    // The bound needs the fuel to be enough, `numerator <= fuel`: by
    // `Nat.leRefl` when they're the same, and by `Nat.leAddLeft k x` when the
    // fuel is `k` more (`n + 1 <= n + 2` computes to `n <= 1 + n`).
    // Otherwise only the lower bound is a fact.
    let same = crate::matching::same;
    let enough_fuel = if same(
        &cx.quote_or_written(&division.numerator)?,
        &cx.quote_or_written(&division.fuel)?,
    ) {
        Some(lemma(cx, lib.le_refl, std::slice::from_ref(&numerator))?)
    } else {
        let (k, base) = stitchwort_core::native::view(&cx.g(), &division.numerator)?;
        let (k_fuel, base_fuel) = stitchwort_core::native::view(&cx.g(), &division.fuel)?;
        match (base, base_fuel) {
            (Some(base), Some(base_fuel))
                if k_fuel >= k
                    && same(
                        &cx.quote_or_written(&base)?,
                        &cx.quote_or_written(&base_fuel)?,
                    ) =>
            {
                let more = number(&k_fuel - &k);
                Some(lemma(cx, lib.le_add_left, &[more, both(cx, &base)?])?)
            }
            _ => None,
        }
    };
    let high = match enough_fuel {
        Some(enough_fuel) => Some(lemma(
            cx,
            lib.div_fuel_bound,
            &[fuel, numerator, divisor, nonzero, enough_fuel],
        )?),
        None => None,
    };
    for (proof, prop) in std::iter::once(low).chain(high) {
        reader.read(cx, proof, &prop, &origin, 0)?;
    }
    Ok(reader.facts)
}

/// Atom `i` as a message shows it: an operation by its name (`Nat.max a b`
/// rather than the `if` it computes to, `x % k` rather than
/// `x - x / k * k`), a division as `x / k`, anything else as the compiler
/// prints it.
fn atom_name(cx: &Ctx, quoter: &Quoter, i: usize) -> String {
    let arg = |t: &NTerm| {
        let s = render(cx, quoter, t);
        if s.contains(' ') { format!("({s})") } else { s }
    };
    if let Some(division) = quoter.divisions.iter().find(|d| d.q == i) {
        return format!("{} / {}", arg(&division.quoted), division.divisor);
    }
    let Some(op) = quoter.ops.iter().find(|o| o.t == i) else {
        return cx.show(&quoter.atoms[i].value);
    };
    match op.kind {
        OpKind::Sub => match remainder(cx, quoter, op) {
            Some(divisor) => format!("{} % {divisor}", arg(&op.a)),
            None => format!("{} - {}", arg(&op.a), arg(&op.b)),
        },
        OpKind::Max => format!("Nat.max {} {}", arg(&op.a), arg(&op.b)),
        OpKind::Min => format!("Nat.min {} {}", arg(&op.a), arg(&op.b)),
    }
}

/// `k` when the subtraction `op` is `x - x / k * k`, which `x % k` computes to.
fn remainder<'q>(cx: &Ctx, quoter: &'q Quoter, op: &Op) -> Option<&'q BigUint> {
    let NTerm::MulRight(q, k) = &op.b else {
        return None;
    };
    let NTerm::V(q) = **q else {
        return None;
    };
    let division = quoter.divisions.iter().find(|d| d.q == q)?;
    let same_numerator = render(cx, quoter, &division.quoted) == render(cx, quoter, &op.a);
    (division.divisor == *k && same_numerator).then_some(&division.divisor)
}

/// A quoted term as a message shows it: `k * x`, `x + 1`, atoms as the
/// compiler prints them.
fn render(cx: &Ctx, quoter: &Quoter, t: &NTerm) -> String {
    let inner = |t: &NTerm| -> String {
        let s = render(cx, quoter, t);
        if matches!(t, NTerm::Lit(_) | NTerm::V(_)) && !s.contains(' ') {
            s
        } else {
            format!("({s})")
        }
    };
    match t {
        NTerm::V(i) => atom_name(cx, quoter, *i),
        NTerm::Lit(k) => k.to_string(),
        NTerm::Add(a, b) => {
            let right = if matches!(**b, NTerm::Add(..) | NTerm::Succ(_)) {
                format!("({})", render(cx, quoter, b))
            } else {
                render(cx, quoter, b)
            };
            let left = match &**a {
                NTerm::V(_) => inner(a),
                _ => render(cx, quoter, a),
            };
            format!("{left} + {right}")
        }
        NTerm::Succ(a) => match &**a {
            NTerm::V(_) => format!("{} + 1", inner(a)),
            _ => format!("{} + 1", render(cx, quoter, a)),
        },
        NTerm::MulLeft(k, a) => format!("{k} * {}", inner(a)),
        NTerm::MulRight(a, k) => format!("{} * {k}", inner(a)),
    }
}

/// `a <= b`, or `a' < b` when `a` is `a' + 1`.
fn render_le(cx: &Ctx, quoter: &Quoter, a: &NTerm, b: &NTerm) -> String {
    match a {
        NTerm::Succ(p) => format!("{} < {}", render(cx, quoter, p), render(cx, quoter, b)),
        _ => format!("{} ≤ {}", render(cx, quoter, a), render(cx, quoter, b)),
    }
}

/// A quoted `Int` term as a message shows it: `x - y` for `x + Int.neg y`,
/// `-3` for `NegSucc 2`, `n.toInt` for `OfNat n`.
fn render_int(cx: &Ctx, quoter: &Quoter, t: &ITerm) -> String {
    let inner = |t: &ITerm| -> String {
        let s = render_int(cx, quoter, t);
        if s.contains(' ') { format!("({s})") } else { s }
    };
    // A `Nat` as an `Int`: a number as itself, anything else with `.toInt`.
    let nat = |t: &NTerm| -> String {
        let s = render(cx, quoter, t);
        match t {
            NTerm::Lit(_) => s,
            _ if s.contains(' ') => format!("({s}).toInt"),
            _ => format!("{s}.toInt"),
        }
    };
    match t {
        ITerm::V(i) => atom_name(cx, quoter, *i),
        ITerm::OfNat(t) => nat(t),
        ITerm::NegSucc(NTerm::Lit(k)) => format!("-{}", k + 1u32),
        ITerm::NegSucc(t) => format!("-({} + 1)", nat(t)),
        ITerm::Add(a, b) => {
            let left = render_int(cx, quoter, a);
            match &**b {
                ITerm::Neg(b) => format!("{left} - {}", inner(b)),
                ITerm::NegSucc(NTerm::Lit(k)) => format!("{left} - {}", k + 1u32),
                ITerm::Add(..) => format!("{left} + ({})", render_int(cx, quoter, b)),
                _ => format!("{left} + {}", render_int(cx, quoter, b)),
            }
        }
        ITerm::Neg(a) => format!("-{}", inner(a)),
        ITerm::MulLeft(k, a) => format!("{k} * {}", inner(a)),
        ITerm::MulRight(a, k) if *k < 0 => format!("{} * ({k})", inner(a)),
        ITerm::MulRight(a, k) => format!("{} * {k}", inner(a)),
        ITerm::SubNat(a, b) => format!("{} - {}", nat(a), nat(b)),
    }
}

/// Two sides joined by `op`.
fn render_sides(cx: &Ctx, quoter: &Quoter, sides: &Sides, op: &str) -> String {
    match sides {
        Sides::Nat(a, b) => format!("{} {op} {}", render(cx, quoter, a), render(cx, quoter, b)),
        Sides::Int(a, b) => {
            format!(
                "{} {op} {}",
                render_int(cx, quoter, a),
                render_int(cx, quoter, b)
            )
        }
    }
}

/// The goal as a message shows it.
fn show_goal(
    cx: &Ctx,
    quoter: &Quoter,
    goal: &Goal,
    sides: Option<&Sides>,
    expected: &Value,
) -> String {
    let Some(sides) = sides else {
        return cx.show(expected);
    };
    match (goal, sides) {
        (Goal::Le(..), Sides::Nat(a, b)) => render_le(cx, quoter, a, b),
        (Goal::Eq(..) | Goal::IEq(..), _) => render_sides(cx, quoter, sides, "="),
        (Goal::ILe(..), _) => render_sides(cx, quoter, sides, "≤"),
        (Goal::ILt(..), _) => render_sides(cx, quoter, sides, "<"),
        (Goal::INotLe(..), _) => format!("¬({})", render_sides(cx, quoter, sides, "≤")),
        (Goal::INotLt(..), _) => format!("¬({})", render_sides(cx, quoter, sides, "<")),
        _ => cx.show(expected),
    }
}

fn show_fact(cx: &Ctx, quoter: &Quoter, q: &Quoted) -> String {
    let sides = &q.sides;
    match (q.fact.kind, sides) {
        (Kind::Le, Sides::Nat(a, b)) => render_le(cx, quoter, a, b),
        (Kind::NotLe, Sides::Nat(a, b)) => format!("¬({})", render_le(cx, quoter, a, b)),
        (Kind::Le, _) => render_sides(cx, quoter, sides, "≤"),
        (Kind::NotLe, _) => format!("¬({})", render_sides(cx, quoter, sides, "≤")),
        (Kind::Lt, _) => render_sides(cx, quoter, sides, "<"),
        (Kind::NotLt, _) => format!("¬({})", render_sides(cx, quoter, sides, "<")),
        (Kind::Eq, _) => render_sides(cx, quoter, sides, "="),
        (Kind::Ne, _) => render_sides(cx, quoter, sides, "≠"),
        (Kind::Op(_), _) => format!("{} = {}", render(cx, quoter, q.t()), cx.show(&q.fact.a)),
    }
}

/// `E-ARITHMETIC` for a goal the search couldn't prove, labelled with what it
/// found (docs/proposals/omega.md §6.8). Nothing here claims the goal is false.
#[allow(clippy::too_many_arguments)]
fn failed(
    cx: &Ctx,
    shown: &str,
    what: &str,
    quoted: &[Quoted],
    quoter: &Quoter,
    skipped: &[String],
    waiting: &[String],
    failure: &Failure,
    span: Span,
) -> Diagnostic {
    let atom_name = |i: usize| atom_name(cx, quoter, i);
    let model = |values: &[Rat]| -> String {
        values
            .iter()
            .enumerate()
            .map(|(i, v)| format!("{} = {v}", atom_name(i)))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let label = match failure {
        Failure::Integer(_) => {
            format!("an integer model of the arithmetic abstraction satisfies {what}")
        }
        Failure::Rational(_) => format!("a rational model of the relaxation satisfies {what}"),
        Failure::Budget => "budget exhausted: the search stopped before finishing".to_string(),
    };
    let mut d = Diagnostic::error(
        "E-ARITHMETIC",
        format!("`arithmetic` can't prove `{shown}`"),
    )
    .with_label(span, label);
    let facts: Vec<String> = quoted
        .iter()
        .filter(|q| !matches!(q.fact.kind, Kind::Op(_)))
        .map(|q| format!("`{}` ({})", show_fact(cx, quoter, q), q.fact.origin))
        .collect();
    d = d.with_note(if facts.is_empty() {
        "facts: none in scope".to_string()
    } else {
        format!("facts: {}", facts.join(", "))
    });
    if !quoter.atoms.is_empty() {
        let atoms: Vec<String> = (0..quoter.atoms.len())
            .map(|i| format!("`{}`", atom_name(i)))
            .collect();
        d = d.with_note(format!("atoms: {}", atoms.join(", ")));
    }
    let truncated = truncated_subtraction_note(cx, quoter, quoted);
    let covered = truncated.as_ref().map_or(&[][..], |(_, c)| c.as_slice());
    if let Some((note, _)) = &truncated {
        d = d.with_note(note.clone());
    }
    if let Some(note) = atoms_differing_in_one_argument(cx, quoter, covered) {
        d = d.with_note(note);
    }
    for note in waiting {
        d = d.with_note(note.clone());
    }
    d = match failure {
        Failure::Integer(values) if !values.is_empty() => d.with_note(format!(
            "an integer model of the arithmetic abstraction (it may not be a real counterexample): {}",
            model(values)
        )),
        Failure::Integer(_) => d.with_note(format!("an integer model of the arithmetic abstraction: {what} hold with no atoms at all")),
        Failure::Rational(values) => d.with_note(format!(
            "a rational model of the relaxation (not a counterexample: whole numbers may still rule it out, but the search's case splits didn't): {}",
            model(values)
        )),
        Failure::Budget => d.with_note(format!(
            "budget exhausted: the search may make {} rows and {} levels of case splits; nothing is claimed about the goal",
            search::LIMITS.rows,
            search::LIMITS.depth
        )),
    };
    for atom in &quoter.atoms {
        if let Some(why) = atom.unsupported {
            d = d.with_note(format!(
                "unsupported structure: `{}` is an atom ({why})",
                cx.show(&atom.value)
            ));
        }
    }
    for s in skipped {
        d = d.with_note(format!("unsupported structure: {s}"));
    }
    // A division by anything but a number shows as its fuel function, which
    // omega treats as an unknown number: std has the facts about it.
    let opaque_division = quoter.atoms.iter().enumerate().any(|(i, atom)| {
        !quoter.divisions.iter().any(|d| d.q == i)
            && matches!(&atom.value, Value::Neutral(Head::Def(id), _)
                if cx.g().env.registry().is_def(Builtin::DivFuel, *id))
    });
    if opaque_division {
        d = d.with_note(
            "a division by anything but a number is an unknown number to `arithmetic`; hint its facts: `arithmetic [Nat.divLe n k]` (`n / k ≤ n`), `Nat.divLt n k` (`n / k < n`, for `0 < n` and `1 < k`) or `Nat.divMulLe n k`",
        );
    }
    d
}

/// The input rows (flattened fact rows) a certificate uses, the facts whose
/// cases it splits on, and the atoms its steps name.
fn used_inputs(
    cert: &Cert,
    out: &mut BTreeSet<usize>,
    split_facts: &mut BTreeSet<usize>,
    atoms: &mut BTreeSet<usize>,
) {
    match cert {
        Cert::Close(_) => {}
        Cert::Cases(f, left, right) => {
            split_facts.insert(*f);
            used_inputs(left, out, split_facts, atoms);
            used_inputs(right, out, split_facts, atoms);
        }
        Cert::Then(step, rest) => {
            match step {
                Step::Input(i) => {
                    out.insert(*i);
                }
                Step::NatNonneg(i) => {
                    atoms.insert(*i);
                }
                _ => {}
            }
            used_inputs(rest, out, split_facts, atoms);
        }
        Cert::Split(l, left, right) => {
            atoms.extend(
                l.a.iter()
                    .enumerate()
                    .filter(|(_, x)| **x != 0)
                    .map(|(j, _)| j),
            );
            used_inputs(left, out, split_facts, atoms);
            used_inputs(right, out, split_facts, atoms);
        }
    }
}

/// How the used atoms are renumbered: each atom's new number among the used
/// atoms of its sort (`Nat` or `Int`), and how many of each there are.
struct AtomMap {
    new: Vec<Option<usize>>,
    int: Vec<bool>,
    nats: usize,
    ints: usize,
}

/// The certificate as a term, with inputs and atoms renumbered.
fn cert_term(
    lib: &Lib,
    cert: &Cert,
    inputs: &[Option<usize>],
    facts: &[Option<usize>],
    atoms: &AtomMap,
) -> Term {
    let sub = |c: &Cert| cert_term(lib, c, inputs, facts, atoms);
    match cert {
        Cert::Close(r) => lib.ctor(lib.close, vec![nat_term(*r as u64)]),
        Cert::Cases(f, left, right) => lib.ctor(
            lib.cases,
            vec![
                nat_term(facts[*f].expect("a used fact") as u64),
                sub(left),
                sub(right),
            ],
        ),
        Cert::Then(step, rest) => {
            let step = match step {
                Step::Input(i) => lib.ctor(
                    lib.input,
                    vec![nat_term(inputs[*i].expect("a used input") as u64)],
                ),
                Step::NegGoal => lib.ctor(lib.neg_goal, Vec::new()),
                Step::NatNonneg(i) => lib.ctor(
                    lib.nat_nonneg,
                    vec![nat_term(atoms.new[*i].expect("a used atom") as u64)],
                ),
                Step::Combine(terms) => {
                    let pairs = terms
                        .iter()
                        .map(|&(k, r)| {
                            lib.ctor(
                                lib.mk_pair,
                                vec![nat_term(k.unsigned_abs()), nat_term(r as u64)],
                            )
                        })
                        .collect();
                    lib.ctor(lib.combine, vec![lib.list(pairs)])
                }
                Step::Divide(r, d) => lib.ctor(
                    lib.divide,
                    vec![nat_term(*r as u64), nat_term(d.unsigned_abs())],
                ),
            };
            lib.ctor(lib.then, vec![step, sub(rest)])
        }
        Cert::Split(l, left, right) => {
            let mut nats = vec![0i128; atoms.nats];
            let mut ints = vec![0i128; atoms.ints];
            for (j, &x) in l.a.iter().enumerate() {
                if x != 0 {
                    let new = atoms.new[j].expect("a used atom");
                    if atoms.int[j] {
                        ints[new] = x;
                    } else {
                        nats[new] = x;
                    }
                }
            }
            let coeffs = |mut v: Vec<i128>| {
                while v.last() == Some(&0) {
                    v.pop();
                }
                lib.list(v.into_iter().map(|x| lib.int(x)).collect())
            };
            let row = lib.ctor(lib.mk_row, vec![lib.int(l.c), coeffs(nats), coeffs(ints)]);
            lib.ctor(lib.split, vec![row, sub(left), sub(right)])
        }
    }
}

/// Writes the proof: only the facts and atoms the certificates use,
/// renumbered; then checks it as the kernel will.
#[allow(clippy::too_many_arguments)]
fn emit(
    cx: &mut Ctx,
    lib: &Lib,
    goal: &Goal,
    expected: &Value,
    sides: Option<Sides>,
    quoted: &[Quoted],
    fact_of_row: &[(usize, usize)],
    quoter: &Quoter,
    certs: &[Cert],
    span: Span,
) -> Result<Term> {
    let mut inputs: BTreeSet<usize> = BTreeSet::new();
    let mut split_facts: BTreeSet<usize> = BTreeSet::new();
    let mut atoms: BTreeSet<usize> = BTreeSet::new();
    for cert in certs {
        used_inputs(cert, &mut inputs, &mut split_facts, &mut atoms);
    }
    let mut used_facts: BTreeSet<usize> = inputs.iter().map(|&i| fact_of_row[i].0).collect();
    used_facts.extend(split_facts);
    if let Some(sides) = &sides {
        sides.atoms(&mut atoms);
    }
    for &f in &used_facts {
        quoted[f].atoms(&mut atoms);
    }
    let mut atom_map = AtomMap {
        new: vec![None; quoter.atoms.len()],
        int: quoter.atoms.iter().map(|a| a.int).collect(),
        nats: 0,
        ints: 0,
    };
    let (mut nat_atoms, mut int_atoms) = (Vec::new(), Vec::new());
    for &old in &atoms {
        let atom = &quoter.atoms[old];
        if atom.int {
            atom_map.new[old] = Some(atom_map.ints);
            atom_map.ints += 1;
            int_atoms.push(atom.written.clone());
        } else {
            atom_map.new[old] = Some(atom_map.nats);
            atom_map.nats += 1;
            nat_atoms.push(atom.written.clone());
        }
    }
    let map = &atom_map.new;
    // Each kept fact's first row number, in the kept facts' order.
    let mut first_row: Vec<Option<usize>> = vec![None; quoted.len()];
    let mut fact_map: Vec<Option<usize>> = vec![None; quoted.len()];
    let mut next = 0;
    for (k, &f) in used_facts.iter().enumerate() {
        first_row[f] = Some(next);
        fact_map[f] = Some(k);
        next += quoted[f].row_count();
    }
    let input_map: Vec<Option<usize>> = fact_of_row
        .iter()
        .map(|&(f, offset)| first_row[f].map(|r| r + offset))
        .collect();
    let env = lib.ctor(lib.mk_env, vec![lib.list(nat_atoms), lib.list(int_atoms)]);
    let fact_terms: Vec<Term> = used_facts
        .iter()
        .map(|&f| quoted[f].term(lib, map))
        .collect();
    let facts = lib.list(fact_terms.clone());
    let mut proofs = Term::ctor(lib.unit, 0, Vec::new());
    for &f in used_facts.iter().rev() {
        proofs = Term::ctor(lib.and, 0, vec![quoted[f].fact.proof.clone(), proofs]);
    }
    let cert_terms: Vec<Term> = certs
        .iter()
        .map(|c| cert_term(lib, c, &input_map, &fact_map, &atom_map))
        .collect();
    let nat_sides =
        |a: &NTerm, b: &NTerm| vec![a.renumber(map).term(lib), b.renumber(map).term(lib)];
    let int_sides =
        |a: &ITerm, b: &ITerm| vec![a.renumber(map).term(lib), b.renumber(map).term(lib)];
    // The goals the certificates refute, and for an equation the theorem
    // that puts the two together with its sides.
    let (goals, equation) = match (goal, &sides) {
        (Goal::Eq(..), Some(Sides::Nat(a, b))) => (
            vec![
                lib.ctor(lib.gle, nat_sides(a, b)),
                lib.ctor(lib.gle, nat_sides(b, a)),
            ],
            Some((lib.prove_eq, nat_sides(a, b))),
        ),
        (Goal::IEq(..), Some(Sides::Int(a, b))) => (
            vec![
                lib.ctor(lib.gile, int_sides(a, b)),
                lib.ctor(lib.gile, int_sides(b, a)),
            ],
            Some((lib.prove_int_eq, int_sides(a, b))),
        ),
        (_, Some(Sides::Nat(a, b))) => (vec![lib.ctor(lib.gle, nat_sides(a, b))], None),
        (_, Some(Sides::Int(a, b))) => {
            let which = match goal {
                Goal::ILt(..) => lib.gilt,
                Goal::INotLe(..) => lib.ginotle,
                Goal::INotLt(..) => lib.ginotlt,
                _ => lib.gile,
            };
            (vec![lib.ctor(which, int_sides(a, b))], None)
        }
        (_, None) => (vec![lib.ctor(lib.gvoid, Vec::new())], None),
    };
    let term = match &equation {
        Some((which, ab)) => {
            let mut args = vec![env.clone(), facts.clone()];
            args.extend(ab.iter().cloned());
            args.extend([
                cert_terms[0].clone(),
                cert_terms[1].clone(),
                Term::Refl,
                Term::Refl,
                proofs,
            ]);
            apps(Term::Def(*which), args)
        }
        None => apps(
            Term::Def(lib.prove),
            vec![
                env.clone(),
                facts.clone(),
                goals[0].clone(),
                cert_terms[0].clone(),
                Term::Refl,
                proofs,
            ],
        ),
    };
    // The pre-check: the checker accepts, each fact's meaning is its proof's
    // type, and the whole proves the goal.
    for (g, c) in goals.iter().zip(&cert_terms) {
        let ok = cx.eval(&apps(
            Term::Def(lib.check),
            vec![facts.clone(), g.clone(), c.clone()],
        ))?;
        if !is_ctor(cx, &ok, lib.tru)? {
            return Err(internal(
                span,
                "`Std.Omega.check` refuses the certificate".into(),
            ));
        }
    }
    for (&f, t) in used_facts.iter().zip(&fact_terms) {
        let meaning = cx.eval(&apps(
            Term::Def(lib.fact_holds),
            vec![env.clone(), t.clone()],
        ))?;
        let prop = &quoted[f].fact.prop;
        if !means(cx, &meaning, prop)? {
            return Err(internal(
                span,
                format!(
                    "the fact from `{}` is quoted as `{}`, which isn't its type `{}`",
                    quoted[f].fact.origin,
                    cx.show(&meaning),
                    cx.show(&quoted[f].fact.prop)
                ),
            ));
        }
    }
    let proved = match equation {
        Some((which, ab)) => {
            let mut args = vec![env.clone(), facts.clone()];
            args.extend(ab);
            lemma_result(cx, which, &args, 5)?
        }
        None => lemma_result(
            cx,
            lib.prove,
            &[env.clone(), facts.clone(), goals[0].clone()],
            3,
        )?,
    };
    if !means(cx, &proved, expected)? {
        return Err(internal(
            span,
            format!(
                "the quoted goal means `{}`, not the goal `{}`",
                cx.show(&proved),
                cx.show(expected)
            ),
        ));
    }
    Ok(term)
}

/// Whether `quoted`, what a quoted fact or goal computes to, is the
/// proposition `prop` it was quoted from, as the kernel will compare them.
///
/// Unification is tried first, since it also solves an unknown left in
/// either. But two atoms found the same by conversion ([`same_atom`]) are
/// written once, as the first, and conversion has a rule unification
/// lacks: two calls stuck on a `case` are equal when their case trees are,
/// whatever arguments the trees ignore (`Bool.ifThenElse.time c t f …`
/// for two different `t`s, SW-5780). So what unification refuses is
/// compared by conversion before the proof is called wrong.
fn means(cx: &Ctx, quoted: &Value, prop: &Value) -> Result<bool> {
    // A type stuck on an unknown solved since (`?1 x`, in a field projection,
    // say) computes once read again.
    Ok(cx.unify(quoted, prop)?
        || cx.unify(quoted, &cx.eval(&cx.quote_folded(prop)?)?)?
        || cx.conv_now(quoted, prop)?)
}

/// `Bool.orLeft` or `Bool.orRight` applied to the two sides, which are
/// implicit, and the proof of the side that holds.
fn or_intro(lemma: DefId, sides: Vec<Term>, proof: Term) -> Term {
    let applied = sides.into_iter().fold(Term::Def(lemma), |f, side| {
        Term::app_icit(f, side, Icit::Implicit)
    });
    Term::app(applied, proof)
}

/// The type `which` proves once given `args` and then `rest` more
/// arguments its result doesn't depend on.
fn lemma_result(cx: &Ctx, which: DefId, args: &[Term], rest: usize) -> Result<Value> {
    let g = cx.g();
    let mut ty = g.def(which).ty_value().clone();
    for arg in args {
        let Value::Pi(_, _, _, cod, _) = force(&g, ty)? else {
            return Err(internal(
                cx.span,
                "`Std.Omega.prove` has fewer parameters than expected".into(),
            ));
        };
        ty = cod.apply(&g, cx.eval(arg)?)?;
    }
    // The certificates and proofs: the result doesn't depend on them.
    let mut remaining = rest;
    while remaining > 0 {
        let Value::Pi(_, _, dom, cod, _) = force(&g, ty)? else {
            return Err(internal(
                cx.span,
                "`Std.Omega.prove` has fewer parameters than expected".into(),
            ));
        };
        ty = cod.apply(&g, cx.fresh_var(&dom))?;
        remaining -= 1;
    }
    Ok(ty)
}

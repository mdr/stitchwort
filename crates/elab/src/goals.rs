//! Goal holes, `?` (docs/proposals/lsp-goal-holes.md §4).
//!
//! A `?` checked against a type `T` becomes a fresh *frozen* metavariable
//! (`MetaStore::frozen_metas`) applied to the variables in scope: unification
//! never solves it, so nothing fills the hole in by accident. The goal (where
//! it is, `T`, and the names in scope) is noted, and checking carries on, so
//! every hole in a declaration is reported.
//!
//! The goals are printed at the end of the declaration, while the
//! metavariables in them are solved, as the navigation recorder prints
//! types (`nav.rs`); the ones an undone attempt noted are dropped with it
//! (`undo.rs`), and a hole checked twice keeps the last.
//!
//! A declaration with an open goal can never be finished: zonking a term
//! that still has a goal's metavariable in it fails with
//! [`UNFINISHED`] ([`Elaborator::zonk_around`]), so it's never sent to the
//! kernel. The module then reports the declaration as *unfinished*, not as
//! an error (`module.rs`); what uses it is unfinished too.

use std::rc::Rc;
use stitchwort_core::ProofMark;

use stitchwort_core::globals::HashKey;
use stitchwort_core::globals::State;
use stitchwort_core::partial::Primitive;
use stitchwort_core::pretty::{Declaration, NameScope};
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, force, quote_shown_within_words};
use stitchwort_core::{Ev, Icit, Name, Sort, Term, Value, pretty};
use stitchwort_syntax::{Diagnostic, FileId, GoalData, Hypothesis, Kind, Span, computes_to_shown};

use crate::Elaborator;
use crate::check::{Ctx, TakenDisplay};
use crate::scope::Resolved;
use crate::state::Tables;

/// The code of the error that stands for "unfinished": a term with an open
/// goal in it, or one that uses an unfinished declaration. The module turns
/// it into the declaration being unfinished, and never reports it as an
/// error; where it can't (an expression typed into `eval`), it reads as
/// one.
pub(crate) const UNFINISHED: &str = "E-UNFINISHED";

/// A goal noted, not printed yet.
#[derive(Clone)]
pub(crate) struct Pending {
    pub(crate) span: Span,
    /// The frozen metavariable standing for the hole.
    pub(crate) meta: usize,
    /// Whether it is an *error hole*: a missing expression where a syntax
    /// error left none ([`stitchwort_syntax::ast::Expr::Missing`]), not a
    /// `?`. It isn't printed as a goal, and nothing that mentions it is
    /// reported (docs/proposals/syntax-error-recovery.md §4.2).
    pub(crate) error: bool,
    expected: Value,
    /// The type checked against, as it is (`expected` may be a display
    /// form of it), for [`GoalSnapshot`].
    pub(crate) target: Value,
    /// The context's display names, for printing.
    pub(crate) names: Vec<Name>,
    /// The entries of the context shown.
    context: Vec<Entry>,
    /// The context's own variables not shown (a compiler-made `%x`, a `_`):
    /// each one's level and type, for [`GoalSnapshot`].
    hidden: Vec<(usize, Value)>,
    /// How many hypotheses a later one of the same name replaced, and
    /// nothing shown mentions, aren't listed ([`drop_superseded`]).
    superseded: usize,
    /// The goal as the arm it is in is written, if that differs from what
    /// the leaf checked ([`crate::arm_display`]); [`Pending::context`] and
    /// the rest stay as the leaf has them, for the snapshot and the
    /// assumption.
    arm: Option<Box<ArmGoal>>,
    /// What the hole is in: "`addZero`".
    owner: String,
    /// What a lemma of the goal is named after: the declaration's name less
    /// its namespace (`addZero`); `None` in a test or an expression, or for
    /// a name that isn't a plain one.
    lemma_base: Option<String>,
    /// Whether the goal is a proposition, if that was known when the hole
    /// was checked: a lemma of it is then a `theorem`, else a `def`.
    prop: Option<bool>,
    /// The definition being elaborated, whose recursive call is the
    /// induction hypothesis at the goal (SW-993).
    owner_def: Option<stitchwort_core::DefId>,
    /// What the definition's parameters stand for at the goal: the
    /// context's first variables as they are there (`Cons x rest` for a
    /// list a case split took apart), at most one for each of its type's
    /// binders.
    owner_args: Vec<Value>,
    /// The levels of the unnamed guards' facts in scope, listed under the
    /// context with the arm's facts ([`Ctx::guard_facts`]).
    guard_facts: Vec<usize>,
    /// The written types of some of those facts ([`Ctx::guard_written`]).
    guard_written: Vec<(usize, Rc<Term>)>,
    /// How many variables are in scope at the hole.
    pub(crate) level: usize,
    /// The variables the hole's metavariable is applied to, in that order:
    /// each one's level and type, and whether the compiler made it (`%…`).
    /// Its assumption takes them as parameters ([`Elaborator::assume_goals`]).
    pub(crate) applied: Vec<(usize, Value, bool)>,
    /// [`Goals::alternative`] where the hole was checked.
    alternative: Option<Rc<str>>,
    /// The declaration's statement as written, if the hole is checked
    /// against it ([`Ctx::statement`]).
    statement: Option<Rc<AsStated>>,
    /// The goal's type as a call of a `Prop` definition, where it was
    /// checked against one that forcing unfolded (`Parse.Follows a b`, whose
    /// value is a `∀`): what the user wrote, shown in place of the unfolding.
    named: Option<Value>,
    /// The proofs a generalised `match` took out of the goal, in scope where
    /// it was noted: shown as written, `h n` for `%proof` (SW-6899).
    taken: Option<TakenDisplay>,
}

/// A goal's statement as written ([`Ctx::statement`]), and the values its
/// variables have at the goal.
struct AsStated {
    statement: Rc<crate::check::Statement>,
    env: Vec<Value>,
}

/// A goal at an arm, as the arm is written ([`Pending::arm`]).
#[derive(Clone)]
struct ArmGoal {
    expected: Value,
    /// What it computes to, if the leaf's value for a variable the arm
    /// left alone was folded back into the variable.
    computed: Option<Value>,
    context: Vec<Entry>,
    hidden: Vec<(usize, Value)>,
    superseded: usize,
    /// The note on a goal at an arm checked several times, and the case.
    cases: Option<(usize, Option<String>)>,
    /// Whether the goal is the arm's as written, not one case's.
    as_written: bool,
    /// What the arm's variables are known not to be, as `m ≠ 5`.
    facts: Vec<String>,
    /// [`Pending::statement`], with the arm's values for the variables.
    statement: Option<Rc<AsStated>>,
}

#[derive(Clone)]
struct Entry {
    /// As shown: `n`, or `n✝` for one that can't be referred to here.
    name: String,
    ty: Value,
    /// For a `let` of data, its value.
    value: Option<Value>,
    /// For a `let` whose written type names an earlier `let`: that type as
    /// written, in the context before it, which `ty` has unfolded.
    written: Option<Term>,
    /// Its level in the context.
    level: usize,
}

/// A goal printed: its diagnostic, and the lemma it makes, less the
/// lemma's name ([`Elaborator::take_goals`] numbers them).
#[derive(Clone)]
struct Found {
    span: Span,
    diagnostic: Diagnostic,
    /// [`Pending::lemma_base`].
    base: Option<String>,
    /// The lemma's keyword, and what follows its name.
    lemma: Option<(&'static str, String)>,
    /// For a hole in the body of an arm with or-pattern alternatives, each
    /// alternative's goal as shown, so that one message lists them all
    /// ([`merge_alternative_goals`]).
    alternatives: Vec<(Rc<str>, String)>,
}

/// `found`, a goal printed at the span `earlier` was, as one message that
/// also lists the other alternatives' goals when the two are from different
/// alternatives of an or-pattern's arm and their goals differ: the body is
/// checked once per alternative (D3694), and the last alone would hide the
/// others. The label stays the last alternative's goal, which the index's
/// goal data describes. Otherwise `found` replaces `earlier`, as a goal
/// checked again does.
fn merge_alternative_goals(earlier: Found, found: &mut Found) {
    let (alternative, shown) = match found.alternatives.as_slice() {
        [(a, s)] if !earlier.alternatives.is_empty() => (a.clone(), s.clone()),
        _ => return,
    };
    let mut all = earlier.alternatives;
    all.retain(|(a, _)| *a != alternative);
    all.push((alternative.clone(), shown.clone()));
    found.alternatives = all;
    let others: Vec<String> = (found.alternatives.iter())
        .filter(|(_, s)| *s != shown)
        .map(|(a, s)| {
            let indented: Vec<String> = s.lines().map(|l| format!("    {l}")).collect();
            format!("  in {a}:\n{}", indented.join("\n"))
        })
        .collect();
    if others.is_empty() {
        return;
    }
    let d = &mut found.diagnostic;
    d.notes.retain(|n| !n.starts_with("this arm is checked in"));
    d.add_note(format!(
        "this arm is checked once for each of its {} alternatives; the goal above is the one \
         in {alternative}, and the others are:\n{}",
        found.alternatives.len(),
        others.join("\n")
    ));
}

/// The goals of the declaration being checked.
#[derive(Clone, Default)]
pub(crate) struct Goals {
    pub(crate) pending: Vec<Pending>,
    /// Whether a message has shown an error hole ([`Pending::error`]) since
    /// [`Elaborator::take_error_hole_shown`] last asked: the printer notes
    /// it through the elaborator's `Shown`.
    error_hole_shown: std::cell::Cell<bool>,
    /// Whether the printer has shown any unknown since a goal began to be
    /// printed ([`GoalData::has_unknown`]).
    unknown_shown: std::cell::Cell<bool>,
    /// The local definitions whose calls the printer has shown since
    /// [`Elaborator::naming_locals`] began to make an error.
    locals_shown: std::cell::RefCell<Vec<String>>,
    /// Printed: one per span, the last checked there.
    found: Vec<Found>,
    /// The context asked for at a position ([`Elaborator::probe_context`]).
    probe: Probe,
    /// The splits of the case tree on the way to the leaf being checked.
    pub(crate) split_path: Option<std::rc::Rc<crate::arm_display::Split>>,
    /// The arm being checked, if its goals need showing as written
    /// (`arm_display.rs`).
    pub(crate) arm: Option<std::rc::Rc<crate::arm_display::Arm>>,
    /// The or-pattern alternatives that chose the leaf being checked, as
    /// written, if it has any.
    pub(crate) alternative: Option<Rc<str>>,
    /// The names those alternatives bind, with where each is written: a
    /// use in the body has its type there too, so hover shows each
    /// alternative's own ([`Elaborator::note_local`]).
    pub(crate) alternative_binders: Vec<(String, stitchwort_syntax::Span)>,
    /// How many names were in scope once the arm's pattern variables were:
    /// a name in scope at or after this is the body's own (a `let`), not an
    /// alternative's binder, whatever it is called.
    pub(crate) alternative_scope_end: usize,
    /// The expressions the `match`es being checked match on
    /// ([`crate::arm_display::note_scrutinees`]).
    pub(crate) scrutinees: Vec<crate::arm_display::Scrutinee>,
    /// What the checker found out that the lints read back
    /// (`crate::lint`).
    pub(crate) lint_facts: crate::lint::LintFacts,
}

/// The context at a position, asked for before checking: the smallest
/// expression containing it notes its type and the names in scope, printed
/// at the end of the declaration with the goals.
#[derive(Clone, Default)]
struct Probe {
    want: Option<(FileId, u32)>,
    pending: Option<ProbePending>,
    found: Option<ContextAt>,
    /// Completion after a `.`: where the name after it starts
    /// ([`Elaborator::probe_members`]), and what can be written there.
    members_at: Option<(FileId, u32)>,
    /// A file to be checked, not replayed from the check cache, for what
    /// only checking records ([`Elaborator::check_afresh`]).
    afresh: Option<FileId>,
    members: Option<Vec<crate::nav::ScopeName>>,
    /// The text of the declaration the probed position is in: its steps
    /// are recorded, and only its ([`Elaborator::probe_declaration`]).
    within: Option<Span>,
    steps: Vec<StepPending>,
    printed: Vec<StepAt>,
    /// The declaration the answer is in, as goals head it.
    declaration: Option<String>,
    /// The equation of the rewrite rule matched last, as used.
    rule: Option<Value>,
}

#[derive(Clone)]
pub(crate) struct ProbePending {
    span: Span,
    ty: Value,
    checked: bool,
    proof: bool,
    /// The type found for the expression, when it was also checked
    /// against `ty` (inferred, then compared).
    found: Option<Value>,
    names: Vec<Name>,
    context: Vec<Entry>,
    facts: Unnamed,
    /// The proofs a generalised `match` took out of the goal, in scope where
    /// it was noted: shown as written, `h n` for `%proof` (SW-6922).
    taken: Option<TakenDisplay>,
}

/// The facts without a name at a probed point, listed as a `?` there would
/// list them ([`fact_lines`]).
#[derive(Clone)]
struct Unnamed {
    /// [`Pending::hidden`], among which the guards' facts are.
    hidden: Vec<(usize, Value)>,
    /// [`Pending::guard_facts`].
    guards: Vec<usize>,
    /// [`Pending::guard_written`].
    written: Vec<(usize, Rc<Term>)>,
    /// [`ArmGoal::facts`].
    known: Vec<String>,
    /// [`Pending::superseded`].
    superseded: usize,
}

impl Unnamed {
    fn guards(&self) -> Guards<'_> {
        Guards {
            hidden: &self.hidden,
            levels: &self.guards,
            written: &self.written,
        }
    }
}

/// The unnamed guards' facts at a point, to print
/// ([`Elaborator::print_guards`]).
struct Guards<'a> {
    hidden: &'a [(usize, Value)],
    levels: &'a [usize],
    written: &'a [(usize, Rc<Term>)],
}

/// The lines between the names in scope and the goal: what the arms above
/// rule out (`k ≠ 5`), then the guards' facts as they print (`_: p n`).
fn fact_lines(known: &[String], guards: &[String]) -> Vec<String> {
    (known.iter().cloned())
        .chain(guards.iter().map(|fact| format!("_: {fact}")))
        .collect()
}

/// What is told where [`Pending::superseded`] isn't none.
fn superseded_note(superseded: usize) -> Option<String> {
    let (n, are, them) = match superseded {
        0 => return None,
        1 => ("1 earlier hypothesis".to_string(), "isn't", "it"),
        n => (format!("{n} earlier hypotheses"), "aren't", "them"),
    };
    Some(format!(
        "{n} hidden by a later one of the same name (as a `match` or `rewrite … at` binds) \
         {are} listed, as nothing shown mentions {them}"
    ))
}

/// A step of a proof: a place where the goal changes
/// (docs/proposals/goal-at-any-point.md §3.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StepForm {
    /// `match e with`: its goal, before any arm.
    Match,
    /// `| pattern =>`: the arm's goal, with its pattern's variables.
    Arm,
    /// A rule of `rewrite r1, r2 then t`, or of `rewrite … at h`.
    RewriteRule,
    /// One rewrite of `rewrite repeatedly [rules]`, by the rule it names.
    RepeatedRule,
    /// A line `_ R e` of a `calc`.
    CalcLine,
    /// A lambda's parameter.
    Lambda,
    /// `let x := v`.
    Let,
    /// The `then` or `else` of `if h: c`.
    If,
}

impl StepForm {
    /// The name `goal --at --json` and the editor use.
    pub fn name(self) -> &'static str {
        match self {
            StepForm::Match => "match",
            StepForm::Arm => "arm",
            StepForm::RewriteRule => "rewriteRule",
            StepForm::RepeatedRule => "rewriteRepeatedly",
            StepForm::CalcLine => "calcLine",
            StepForm::Lambda => "lambda",
            StepForm::Let => "let",
            StepForm::If => "if",
        }
    }
}

/// A step, as the form noting it knows it (`Elaborator::note_step`).
#[derive(Clone)]
pub(crate) struct StepNote {
    pub form: StepForm,
    /// The text the step answers for: an arm's pattern up to its body, a
    /// rule, a calc line up to its proof, a parameter, a `let`'s name.
    pub head: Span,
    /// Which of how many (0-based): a rule of its `rewrite`, a line of its
    /// `calc`, `then` (0) or `else` (1); a `match` gives its number of arms.
    pub index: Option<(usize, usize)>,
    /// The goal before the step, when it has one of its own; an arm takes
    /// its `match`'s.
    pub before: Option<Value>,
    pub after: Value,
    /// A `calc` line's statement as elaborated, for its as-written print:
    /// [`StepNote::after`] is evaluated, so a right side like
    /// `if True then Win else …` has computed away, while the line must
    /// still show it (SW-2942).
    pub after_term: Option<Term>,
    /// The levels the step binds.
    pub adds: Vec<usize>,
    /// A rewrite rule's equation, as used.
    pub rule: Option<Value>,
    /// A `match`'s arms' heads, which number its arms' steps.
    pub parts: Vec<Span>,
    /// For a rule of `rewrite … at h`: `h`, whose type before and after
    /// are what changes.
    pub target: Option<String>,
    /// Other places the step answers for: a `rewrite`'s keyword, `at` and
    /// `then` (the rule itself is [`StepNote::head`]).
    pub extra: Vec<Span>,
}

#[derive(Clone)]
struct StepPending {
    note: StepNote,
    proof: bool,
    names: Vec<Name>,
    context: Vec<Entry>,
    facts: Unnamed,
    /// The proofs a generalised `match` took out of the goal, in scope where
    /// the step was noted: shown as written, `h n` for `%proof` (SW-6922).
    taken: Option<TakenDisplay>,
}

/// A step printed: see [`StepNote`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepAt {
    pub form: StepForm,
    pub head: Span,
    pub index: Option<(usize, usize)>,
    pub before: Option<String>,
    pub after: String,
    /// `before` and `after` as written, when that prints differently
    /// (D3522); the two above are then what they compute to.
    pub before_written: Option<String>,
    pub after_written: Option<String>,
    /// Whether the goals are propositions.
    pub proof: bool,
    /// The names in scope after the step.
    pub locals: Vec<Hypothesis>,
    /// [`ContextAt::facts`], after the step.
    pub facts: Vec<String>,
    /// [`ContextAt::notes`], after the step.
    pub notes: Vec<String>,
    /// Those of `locals` the step added.
    pub adds: Vec<String>,
    pub rule: Option<String>,
    pub target: Option<String>,
    parts: Vec<Span>,
    /// Places besides `head` the step answers for (`StepNote::extra`).
    extra: Vec<Span>,
}

/// What is known at a position of a file: see [`Elaborator::probe_context`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContextAt {
    /// The smallest expression containing the position (or touching it).
    pub span: Span,
    /// Its type: the one it was checked against (`checked`), else the one
    /// found for it.
    pub ty: String,
    /// `ty` as written, when that prints differently (D3522); `ty` is then
    /// what it computes to.
    pub ty_written: Option<String>,
    pub checked: bool,
    /// Whether `ty` is a proposition (the expression is a proof): the
    /// editor shows `⊢ ty` for a proof and `expected ty` for a program.
    pub proof: bool,
    /// The type found for the expression, when it differs from the one it
    /// was checked against (`ty`).
    pub found: Option<String>,
    /// The names in scope there, as a goal lists them (a variable before
    /// anything whose type mentions it).
    pub locals: Vec<Hypothesis>,
    /// The facts there that have no name, a line each (`_: p n`, `k ≠ 5`),
    /// as a `?` there lists them.
    pub facts: Vec<String>,
    /// What a `?` there would be told of its list: how many hypotheses are
    /// left out of it.
    pub notes: Vec<String>,
    /// The declaration it is in, as written (`addZero`).
    pub declaration: Option<String>,
    /// The step at the position, if it is on one; `ty`, `locals` and `facts`
    /// are then the goal after it and what is in scope there.
    pub step: Option<StepAt>,
    /// Every step of the declaration, in source order.
    pub steps: Vec<StepAt>,
}

/// `value` printed as written (no call computed), unless that is the same
/// text as `shown`, its computed print (D3522).
fn written_unless_same(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    predicates: &[bool],
    value: &Value,
    shown: &str,
) -> Option<String> {
    pretty::value_for_goal_as_written(g, scope, names, predicates, value)
        .filter(|w| w != shown && !shows_helper(w))
}

/// `value` as a goal prints it, in a context of `level` variables: each proof a
/// generalised `match` took out of the goal written as it was (`h n`), not by
/// the compiler-made name of the variable standing for it (`proof`) (SW-6899),
/// and a `decreasing` definition's step as its body
/// ([`crate::check::steps_as_bodies`]). Display only.
fn taken_value(taken: Option<&TakenDisplay>, g: &Ev, level: usize, value: &Value) -> Value {
    let shown = match taken.and_then(|t| t.value(g, value)) {
        Some(shown) => shown,
        None => value.clone(),
    };
    crate::check::steps_as_bodies(g, level, &shown).unwrap_or(shown)
}

/// [`taken_value`] for a term already read back (a `let`'s type as written).
fn taken_term(taken: Option<&TakenDisplay>, g: &Ev, level: usize, term: &Term) -> Term {
    let shown = match taken.and_then(|t| t.term(g, term)) {
        Some(shown) => shown,
        None => term.clone(),
    };
    crate::check::steps_as_bodies_term(g, level, &shown).unwrap_or(shown)
}

/// The statement as written ([`Pending::statement`]), with what the goal's
/// patterns made of its variables put in, unless that prints as `shown` or
/// isn't the goal `expected`: the first of the statements it was made from
/// ([`crate::check::Statement::outer`]) that is. A value can't give back a
/// call to a native with numbers (`0 < 1`): it computes at once, never kept
/// as a call, so only the statement's term can.
fn stated_unless_same(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    predicates: &[bool],
    s: &AsStated,
    expected: &Value,
    shown: &str,
) -> Option<String> {
    let mut statement = Some(&s.statement);
    while let Some(st) = statement {
        if let Some(line) = stated(g, scope, names, predicates, st, &s.env, expected)
            && line != shown
            && !shows_helper(&line)
        {
            return Some(line);
        }
        statement = st.outer.as_ref();
    }
    None
}

/// Statement `st` printed with `env`'s values for its variables, if it is
/// the goal `expected`.
fn stated(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    predicates: &[bool],
    st: &crate::check::Statement,
    env: &[Value],
    expected: &Value,
) -> Option<String> {
    let level = env.len();
    if st.level > level {
        return None;
    }
    // Checked aside, on a budget of its own: a goal with a huge normal
    // form must not run out the declaration's budget for a display.
    let same = g.machine.budget.aside(crate::assume::side_limits(), || {
        stitchwort_core::value::eval(g, &env[..st.level], &st.term)
            .is_ok_and(|v| stitchwort_core::value::conv(g, level, &v, expected).unwrap_or(false))
    });
    if !same {
        return None;
    }
    let own = |l: usize| matches!(&env[l], Value::Neutral(Head::Var(m, _, _), spine) if *m == l && spine.is_empty());
    let variable = |l: usize| -> crate::Result<Term> {
        if own(l) {
            return Ok(Term::Var(level - 1 - l));
        }
        Ok(crate::check::quote_folded(g, level, &env[l])?)
    };
    let term = crate::lift::replace_with(g, &st.term, st.level, &variable, &|_, _| None).ok()?;
    // A lambda applied where it is written is the elaborator's (a lazy
    // operand, `b <= a + 3` under `&&`), not the source's.
    let lambda = |t: &Term| match t.strip_loc() {
        Term::Ann(t, _) => matches!(t.strip_loc(), Term::Lam(..)),
        t => matches!(t, Term::Lam(..)),
    };
    let redex = |t: &Term| matches!(t, Term::App(f, ..) if lambda(f));
    if term.subterms().any(|(t, _)| redex(t)) {
        return None;
    }
    // A hole's type left to inference (`(x => x) ?`) is a metavariable here,
    // solved by now, and prints as `_`: no more of the statement as written
    // than the goal's own print.
    if term.subterms().any(|(t, _)| matches!(t, Term::Meta(_))) {
        return None;
    }
    Some(pretty::term_for_goal_in(g, scope, names, predicates, &term))
}

/// Whether `goal` is exactly the proposition `False = True`: what the `Bool`
/// `False` written in a statement is read as (docs/proposals/bool-as-
/// proposition.md §4). A goal like that has no proof, and a note pointing at
/// `Void` helps (SW-2901).
fn is_false_eq_true(g: &Ev, goal: &Value) -> bool {
    let reg = g.env.registry();
    let (Some((bool_data, false_ix)), Some((_, true_ix))) =
        (reg.ctor(Builtin::False), reg.ctor(Builtin::True))
    else {
        return false;
    };
    let is_ctor = |v: &Value, ix: usize| {
        matches!(
            force(g, v.clone()),
            Ok(Value::Ctor(d, c, _)) if d == bool_data && c == ix
        )
    };
    let Ok(Value::Eq(ty, lhs, rhs)) = force(g, goal.clone()) else {
        return false;
    };
    matches!(
        force(g, (*ty).clone()),
        Ok(Value::Data(d, _)) if d == bool_data
    ) && is_ctor(&lhs, false_ix)
        && is_ctor(&rhs, true_ix)
}

/// Whether `goal` is a comparison of numbers or an equation between two, as
/// `arithmetic` proves.
fn compares_numbers(g: &Ev, goal: &Value) -> bool {
    let reg = g.env.registry();
    let Ok(Value::Eq(ty, lhs, _)) = force(g, goal.clone()) else {
        return false;
    };
    let compared = [Builtin::Leq, Builtin::IntLeq, Builtin::IntLess];
    let number = |d| {
        [Builtin::Nat, Builtin::Int]
            .iter()
            .any(|&b| reg.is_data(b, d))
    };
    match (force(g, (*ty).clone()), force(g, (*lhs).clone())) {
        (Ok(Value::Data(d, _)), _) if number(d) => true,
        (_, Ok(Value::Neutral(Head::Def(id), _))) => compared.iter().any(|&b| reg.is_def(b, id)),
        _ => false,
    }
}

/// Whether `computed` is `written` with parts left out as `…` and nothing
/// else changed: a `computes to` line would then say less than the line
/// above it.
fn only_leaves_out(computed: &str, written: &str) -> bool {
    let parts: Vec<&str> = computed.split('…').collect();
    let [first, between @ .., last] = &parts[..] else {
        return false;
    };
    let Some(mut rest) = written.strip_prefix(first) else {
        return false;
    };
    for part in between {
        match rest.find(part) {
            Some(at) => rest = &rest[at + part.len()..],
            None => return false,
        }
    }
    rest.ends_with(last)
}

/// Whether `computed` differs from `written` only in functions named in one
/// and spelt out in the other, `ran (x => c x)` for `ran c`. A function given
/// where a wider row is expected is a lambda round a move between rows, which
/// is shown as the function; where the wider row adds nothing, the move
/// computes away and leaves the bare lambda.
pub(crate) fn only_spells_out(computed: &str, written: &str) -> bool {
    computed != written && functions_named(computed) == functions_named(written)
}

/// `text` with each `(x => f x)`, `f` a name, written `f`.
fn functions_named(text: &str) -> String {
    let named = |inside: &str| {
        let (x, call) = inside.split_once(" => ")?;
        let f = call.strip_suffix(x)?.strip_suffix(' ')?;
        let is_name = |s: &str| !s.is_empty() && !s.contains(|c: char| " ()[]{},`".contains(c));
        (is_name(x) && is_name(f) && f != x).then(|| f.to_string())
    };
    let mut out = String::new();
    let mut rest = text;
    while let Some(open) = rest.find('(') {
        out.push_str(&rest[..open]);
        let after = &rest[open + 1..];
        let lambda = (after.find([')', '(']))
            .filter(|end| after[*end..].starts_with(')'))
            .and_then(|end| Some((named(&after[..end])?, end)));
        match lambda {
            Some((f, end)) => {
                out.push_str(&f);
                rest = &after[end + 1..];
            }
            None => {
                out.push('(');
                rest = after;
            }
        }
    }
    out + rest
}

#[cfg(test)]
mod spelt_out {
    use super::only_spells_out;

    #[test]
    fn only_a_function_named_or_spelt_out_is_no_difference() {
        assert!(only_spells_out("ran 1 (x => c x) = 5", "ran 1 c = 5"));
        assert!(only_spells_out("f (g (n => A.b n))", "f (g A.b)"));
        for (computed, written) in [
            ("ran 1 c = 5", "ran 1 c = 5"),
            ("ran 2 (x => c x) = 5", "ran 1 c = 5"),
            ("ran (x => c y) = 5", "ran c = 5"),
            ("ran (x => c x x) = 5", "ran c = 5"),
            ("ran (x => x x) = 5", "ran x = 5"),
            ("ran (x => c (x)) = 5", "ran c = 5"),
        ] {
            assert!(!only_spells_out(computed, written), "{computed}");
        }
    }
}

/// Whether `text` names a compiler-made helper (`Fail.%elim`, `%match1`):
/// written out, a goal is longer and no clearer than what it computes to,
/// so it is only shown computed.
fn shows_helper(text: &str) -> bool {
    text.split('%')
        .skip(1)
        .any(|after| after.starts_with(|c: char| c.is_alphanumeric() || c == '_'))
}

/// What `a == b` decides an equation by, for printing a statement outside a
/// goal (`stitchwort doc`) as written: [`GoalScope`]'s
/// [`NameScope::eq_decision`] alone, searching as at `span`.
pub struct EqDecider<'e>(&'e Elaborator, Span);

impl NameScope for EqDecider<'_> {
    fn names(&self, _written: &str, _declaration: Declaration) -> bool {
        false
    }

    fn full_name(&self, declaration: Declaration) -> String {
        self.0.full_name(declaration)
    }

    fn begin_printing(&self) {
        self.0.begin_printing();
    }

    fn end_printing(&self) {
        self.0.end_printing();
    }

    fn eq_decision(&self, ty: &Term) -> Option<Term> {
        GoalScope {
            e: self.0,
            span: self.1,
        }
        .eq_decision(ty)
    }

    fn is_default_dictionary(
        &self,
        data: stitchwort_core::DataId,
        param: usize,
        earlier: &[&Term],
        arg: &Term,
    ) -> bool {
        GoalScope {
            e: self.0,
            span: self.1,
        }
        .is_default_dictionary(data, param, earlier, arg)
    }
}

impl Elaborator {
    /// See [`EqDecider`].
    pub fn eq_decider(&self, span: Span) -> EqDecider<'_> {
        EqDecider(self, span)
    }
}

/// The names in scope where a goal at `span` is printed: the file's, as for
/// a message, and also what `a == b` elaborates to there, so that a decided
/// equation is printed as the `a == b` that gives it back.
pub(crate) struct GoalScope<'e> {
    pub(crate) e: &'e Elaborator,
    pub(crate) span: Span,
}

impl NameScope for GoalScope<'_> {
    fn names(&self, written: &str, declaration: Declaration) -> bool {
        self.e.names(written, declaration)
    }

    fn full_name(&self, declaration: Declaration) -> String {
        self.e.full_name(declaration)
    }

    fn aliases(&self, full: &str) -> Vec<String> {
        self.e.aliases(full)
    }

    fn method(
        &self,
        projection: stitchwort_core::DefId,
    ) -> Option<(stitchwort_core::DefId, String)> {
        self.e.method_of(projection)
    }

    fn ctor_name(&self, d: stitchwort_core::DataId, c: usize) -> Option<String> {
        self.e.ctor_qualified(d, c)
    }

    fn begin_printing(&self) {
        self.e.begin_printing();
    }

    fn end_printing(&self) {
        self.e.end_printing();
    }

    /// Whether `arg` is what instance search finds for `data`'s `auto`
    /// parameter `param` given the `earlier` arguments, for ones that mention
    /// no variable: the search `a == b` and an omitted argument make
    /// (`solve_tree` on a fresh placeholder), compared with `arg` by
    /// unification. Everything the search did is undone. Asking the search,
    /// not a table of registered instances, keeps "the default" the one the
    /// elaborator would pick.
    fn is_default_dictionary(
        &self,
        data: stitchwort_core::DataId,
        param: usize,
        earlier: &[&Term],
        arg: &Term,
    ) -> bool {
        let closed = |ty: &Term| {
            ty.subterms().all(|(t, binders)| match t {
                Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) => *i < binders,
                Term::Meta(_) => false,
                _ => true,
            })
        };
        if !closed(arg) || !earlier.iter().all(|t| closed(t)) {
            return false;
        }
        let key = format!("{data:?} {param} {earlier:?} {arg:?}");
        let world = (
            self.e.ev().env.def_count(),
            self.e.tables.instances.count(),
            self.e.unit.module.first_def,
        );
        let env = &self.e.kernel.env;
        {
            let mut known = self.e.caches.default_dictionaries.borrow_mut();
            if known.world != world {
                known.answers.clear();
                known.world = world;
            }
            if let Some(&(same, filled)) = known.answers.get(&key) {
                crate::reads::note_memo_hit(filled, env);
                return same;
            }
        }
        let filled = crate::reads::recording(env);
        let mut cx = Ctx::new(self.e, self.span);
        let mut same = false;
        let mut settled = false;
        let _ = crate::undo::transaction(&mut cx, |cx| {
            let g = cx.g();
            let mut params = Vec::new();
            for t in earlier {
                params.push(cx.eval(t)?);
            }
            let ty = stitchwort_core::value::eval(&g, &params, &g.data(data).params()[param].1)?;
            let meta = crate::check::implicit_arg(cx, Icit::Auto, &ty);
            cx.e.solve_tree(&meta, true)?;
            let (found, given) = (cx.eval(&meta)?, cx.eval(arg)?);
            same = cx.unify(&found, &given)?;
            settled = true;
            Ok(None::<()>)
        });
        if settled {
            let mut known = self.e.caches.default_dictionaries.borrow_mut();
            known.answers.insert(key, (same, filled));
        }
        same
    }

    /// What `a == b` decides `a = b` by, for a `ty` that mentions no
    /// variable: `decide_eq_of`, as `a == b` finds it
    /// (`numbers::equation`, `bind::decide_written`), on placeholder
    /// sides; what it applies to the sides (`Nat.decEq`, or `List.decEq
    /// [Nat] (x y => Nat.decEq x y)` with the items' decision), if that's
    /// all it is and the placeholders are nowhere else. Everything the
    /// search did is undone.
    fn eq_decision(&self, ty: &Term) -> Option<Term> {
        let closed = ty.subterms().all(|(t, binders)| match t {
            Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) => *i < binders,
            Term::Meta(_) => false,
            _ => true,
        });
        if !closed {
            return None;
        }
        let mut cx = Ctx::new(self.e, self.span);
        let mut found = None;
        crate::undo::transaction(&mut cx, |cx| {
            let ty = cx.eval(ty)?;
            let side = Term::Sort(Sort::Prop);
            let decision = crate::interfaces::decide_eq_of(cx, &ty, side.clone(), side.clone())?;
            let decision = cx.e.zonk(&decision, 0)?;
            let is_side = |t: &Term| matches!(t, Term::Sort(_));
            if let Term::App(f, y, Icit::Explicit) = decision.strip_loc()
                && let Term::App(f, x, Icit::Explicit) = f.strip_loc()
                && is_side(x.strip_loc())
                && is_side(y.strip_loc())
                && matches!(f.spine().0.strip_loc(), Term::Def(_))
                && !f.subterms().any(|(t, _)| is_side(t))
            {
                found = Some((**f).clone());
            }
            Ok(None::<()>)
        })
        .ok()?;
        found
    }
}

/// The goal of a `match reify` `return` clause's `?`, written in terms of
/// the statement: its folded form, with the computation replaced by the
/// variable the clause binds, and the thunk by one that returns it. Only
/// what is shown: the hole's type, as checked, is the computed goal.
fn display_goal(cx: &Ctx) -> Option<Value> {
    let shown = cx.reify_display.as_ref()?;
    if shown.hole != cx.span {
        return None;
    }
    let result = cx.lookup(&shown.result)?;
    let level = cx.level();
    let base = shown.base;
    let done =
        |under: usize| Term::ctor(shown.comp, 0, vec![Term::Var(level + under - 1 - result)]);
    let hook = |t: &Term, under: usize| {
        if crate::matching::same_shifted(&shown.computation, t, under, 0) {
            return Some(done(under));
        }
        // A thunk of the computation, `() => y`: shown `_ => y`, as the
        // printer shows a thunk written in the source.
        let Term::Lam(_, icit, body, _) = t.strip_loc() else {
            return None;
        };
        let applied_thunk = match (shown.thunk, body.strip_loc()) {
            (Some(thunk), Term::App(f, _, _)) => {
                matches!(f.strip_loc(), Term::Var(ix) if *ix == under + base - thunk)
            }
            _ => false,
        };
        (applied_thunk || crate::matching::same_shifted(&shown.computation, body, under + 1, 0))
            .then(|| {
                Term::Lam(
                    "_".into(),
                    *icit,
                    std::rc::Rc::new(done(under + 1)),
                    ProofMark::Unknown,
                )
            })
    };
    let term = crate::lift::replace_with(
        &cx.g(),
        &shown.folded,
        base,
        &|l| Ok(Term::Var(level - 1 - l)),
        &hook,
    )
    .ok()?;
    cx.eval(&term).ok()
}

/// Whether a variable of this name is the fact of an `if`'s test
/// (`check::TEST_FACT`).
fn is_test_fact(name: &str) -> bool {
    name == crate::check::TEST_FACT
}

/// `?` checked against `expected`: the hole's frozen metavariable, applied
/// to the variables in scope (those a case split hasn't replaced), as a
/// term. Notes the goal.
pub(crate) fn hole(cx: &Ctx, expected: &Value) -> Term {
    hole_of(cx, expected, None, false)
}

/// Whether `value` is a call of a definition whose result is a proposition
/// (`Parse.Follows a b`), as opposed to one that computes a `Bool` or a
/// number.
pub(crate) fn is_prop_call(g: &Ev, value: &Value) -> bool {
    let Value::Call(id, ..) = value else {
        return false;
    };
    let mut ty = g.def(*id).ty().strip_loc();
    while let Term::Pi(_, _, _, cod, _) = ty {
        ty = cod.strip_loc();
    }
    matches!(ty, Term::Sort(stitchwort_core::Sort::Prop))
}

/// [`hole`] for a goal checked against `named`, the type before it was
/// forced, if that is a call.
pub(crate) fn hole_named(cx: &Ctx, expected: &Value, named: &Value) -> Term {
    let named = is_prop_call(&cx.g(), named).then(|| named.clone());
    hole_of(cx, expected, named, false)
}

/// A missing expression ([`stitchwort_syntax::ast::Expr::Missing`]) checked
/// against `expected`: a hole like `?`'s, flagged as an error hole
/// ([`Pending::error`]). A term with one in it is never finished, so it
/// never reaches the kernel; the declaration has failed already, for its
/// syntax error.
pub(crate) fn error_hole(cx: &Ctx, expected: &Value) -> Term {
    hole_of(cx, expected, None, true)
}

fn hole_of(cx: &Ctx, expected: &Value, named: Option<Value>, error: bool) -> Term {
    let g = cx.g();
    let m = cx.metas().new_meta(cx.span);
    cx.metas().freeze_meta(m);
    let mut term = Term::Meta(m);
    // Each variable as its hypothesis is named, `n✝` for one that can't be
    // referred to here, numbered where two would be alike (SW-1000).
    let shown_names = cx.shown_names(true);
    let mut applied = Vec::new();
    for (level, value) in cx.env.iter().enumerate() {
        let own =
            matches!(value, Value::Neutral(Head::Var(l, _, _), s) if *l == level && s.is_empty());
        if own {
            term = Term::app(term, Term::Var(cx.level() - 1 - level));
            applied.push((
                level,
                cx.types[level].clone(),
                cx.names[level].starts_with('%') && !is_test_fact(&cx.names[level]),
            ));
        }
    }
    let guard_facts = guard_levels(cx);
    let Listed {
        context,
        hidden,
        superseded,
    } = listed(
        cx,
        &shown_names,
        (&cx.env, &cx.types),
        expected,
        None,
        &guard_facts,
    );
    let prop = match force(&g, expected.clone()) {
        Ok(Value::Neutral(Head::Meta(_), _)) | Err(_) => None,
        Ok(_) => crate::rewrite::is_proof_type(cx, expected).ok(),
    };
    let shown = display_goal(cx);
    let arm = match shown {
        Some(_) => None,
        None if error => None,
        None => arm_goal(cx, expected, &shown_names),
    };
    let statement = match shown {
        Some(_) => None,
        None => as_stated(cx, &cx.env),
    };
    let (owner, lemma_base) = cx.e.goal_owner();
    let owner_def = cx.e.owner_def();
    let owner_args = match owner_def {
        Some(d) => {
            let mut binders = 0;
            let mut t = g.def(d).ty().strip_loc();
            while let Term::Pi(_, _, _, cod, _) = t {
                binders += 1;
                t = cod.strip_loc();
            }
            cx.env.iter().take(binders).cloned().collect()
        }
        None => Vec::new(),
    };
    let alternative = cx.e.goals.borrow().alternative.clone();
    cx.e.goals.borrow_mut().pending.push(Pending {
        span: cx.span,
        meta: m,
        error,
        expected: shown.unwrap_or_else(|| expected.clone()),
        target: expected.clone(),
        names: shown_names,
        context,
        hidden,
        superseded,
        arm,
        owner,
        lemma_base,
        prop,
        owner_def,
        owner_args,
        guard_facts,
        guard_written: cx.guard_written.clone(),
        level: cx.level(),
        applied,
        alternative,
        statement,
        named,
        taken: cx.taken_display(),
    });
    term
}

/// The statement as written, if the hole at `cx` is checked against it
/// ([`Ctx::statement`]), with `env` the values of the variables there.
fn as_stated(cx: &Ctx, env: &[Value]) -> Option<Rc<AsStated>> {
    let s = cx.statement.as_ref()?;
    (s.at == cx.span).then(|| {
        Rc::new(AsStated {
            statement: s.clone(),
            env: env.to_vec(),
        })
    })
}

/// The goal at `cx` as its arm is written, if it differs from the leaf's or
/// the arm is checked at several leaves ([`crate::arm_display`]).
fn arm_goal(cx: &Ctx, expected: &Value, shown_names: &[Name]) -> Option<Box<ArmGoal>> {
    let view = crate::arm_display::view(cx, expected)?;
    // The count matters where the goal depends on the case: a proof, or a
    // goal the arm's patterns or the case tree's splits changed.
    let says_cases = view.cases > 1
        && (view.goal.is_some()
            || view.depends
            || crate::rewrite::is_proof_type(cx, expected).unwrap_or(false));
    let cases = says_cases
        .then(|| crate::arm_display::case_note(cx))
        .flatten()
        .or_else(|| says_cases.then_some((view.cases, None)));
    let shown = view.goal.clone().unwrap_or_else(|| expected.clone());
    let Listed {
        context,
        hidden,
        superseded,
    } = listed(
        cx,
        shown_names,
        (&view.env, &view.types),
        &shown,
        view.computed.as_ref(),
        &[],
    );
    let facts = shown_facts(&view.facts, &context);
    if !view.changed && cases.is_none() && facts.is_empty() {
        return None;
    }
    Some(Box::new(ArmGoal {
        expected: shown,
        computed: view.computed,
        context,
        hidden,
        superseded,
        cases,
        as_written: view.goal.is_some(),
        facts,
        statement: as_stated(cx, &view.env),
    }))
}

/// What is in scope at a point, as a goal lists it.
struct Listed {
    /// In dependency order.
    context: Vec<Entry>,
    /// [`Pending::hidden`].
    hidden: Vec<(usize, Value)>,
    /// [`Pending::superseded`].
    superseded: usize,
}

/// What a goal lists at `cx`, for a `?` and for a probed point alike: the
/// variables with the values and types `scope` gives them, less those that
/// say nothing about `goal`. `also` and `facts` are as for
/// [`drop_split_leftovers`].
fn listed(
    cx: &Ctx,
    shown_names: &[Name],
    scope: (&[Value], &[Value]),
    goal: &Value,
    also: Option<&Value>,
    facts: &[usize],
) -> Listed {
    let (mut context, mut hidden) = scope_entries(cx, shown_names, scope.0, scope.1);
    let superseded = drop_superseded(cx, goal, &mut context, &mut hidden);
    drop_split_leftovers(cx, goal, also, facts, &mut context, &mut hidden);
    Listed {
        context: dependency_order(&cx.g(), cx.level(), context),
        hidden,
        superseded,
    }
}

/// The levels of the unnamed facts in scope at `cx` that a goal lists: the
/// guards' and the tests', and what the case of a `cases` says, `p n =
/// False` (the term after its `then` may rest on it).
fn guard_levels(cx: &Ctx) -> Vec<usize> {
    let mut levels = cx.guard_facts.clone();
    levels.extend((0..cx.level()).filter(|&l| is_test_fact(&cx.names[l])));
    levels.extend(crate::cases::case_equations(cx).unwrap_or_default());
    levels
}

/// The arm's facts as lines (`m ≠ 5`), for the variables the goal lists
/// under the name the arm gives them: a fact about one it doesn't show
/// can't be used by name.
fn shown_facts(facts: &[crate::arm_display::ArmFact], context: &[Entry]) -> Vec<String> {
    let mut lines: Vec<String> = Vec::new();
    for fact in facts {
        let Some(entry) = context.iter().find(|e| e.level == fact.level) else {
            continue;
        };
        let line = format!("{} ≠ {}", entry.name, fact.literal);
        if !lines.contains(&line) {
            lines.push(line);
        }
    }
    lines
}

/// The variables in scope at `cx` as a goal lists them (not yet in
/// dependency order), and the context's own variables it leaves out:
/// each one's level and type.
fn scope_entries(
    cx: &Ctx,
    shown_names: &[Name],
    env: &[Value],
    types: &[Value],
) -> (Vec<Entry>, Vec<(usize, Value)>) {
    let mut context = Vec::new();
    let mut hidden = Vec::new();
    for (level, value) in env.iter().enumerate() {
        let own =
            matches!(value, Value::Neutral(Head::Var(l, _, _), s) if *l == level && s.is_empty());
        let is_let = cx.lets[level].is_some();
        let name = &cx.names[level];
        // A variable a case split has replaced by a constructor is gone; a
        // compiler-made one (`%…`), or one bound as `_`, means nothing to the
        // reader.
        if !(own || is_let) || name.starts_with('%') || &**name == "_" {
            if own {
                hidden.push((level, types[level].clone()));
            }
            continue;
        }
        let name = shown_names[level].to_string();
        let ty = types[level].clone();
        // The proof that a known character is one, bound by the `_` a char
        // or text pattern stands for, says nothing a proof needs.
        if own && name.contains('✝') && known_char_proof(cx, &ty) {
            hidden.push((level, ty));
            continue;
        }
        // A proof's value is its proof term: only its statement is shown.
        // A prefix pattern's `rest` is the text of the characters left,
        // which would show as `rest` itself.
        let shows_value = is_let
            && !crate::rewrite::is_proof_type(cx, &ty).unwrap_or(false)
            && !text_rest_let(cx, level);
        context.push(Entry {
            name,
            ty,
            value: shows_value.then(|| value.clone()),
            written: names_a_let(cx, level),
            level,
        });
    }
    (context, hidden)
}

/// The type of the `let` at `level` as written, if it names an earlier
/// `let`: the value's type has the `let`'s value in its place, so a goal
/// would show `n + n = n + n` for `twice = n + n`.
fn names_a_let(cx: &Ctx, level: usize) -> Option<Term> {
    let def = cx.lets[level].as_ref()?;
    (0..level)
        .any(|earlier| cx.lets[earlier].is_some() && def.ty.mentions(level - 1 - earlier))
        .then(|| def.ty.clone())
}

/// Whether the `let` at `level` is the one a text prefix pattern's `rest`
/// is bound by: `MkText` of the characters the match compiler named
/// [`stitchwort_core::pretty::TEXT_REST`].
fn text_rest_let(cx: &Ctx, level: usize) -> bool {
    let Some(def) = &cx.lets[level] else {
        return false;
    };
    let Term::Ctor(_, _, args) = def.value.strip_loc() else {
        return false;
    };
    matches!(args.as_slice(), [arg] if matches!(arg.strip_loc(),
        Term::Var(ix) if level.checked_sub(ix + 1).is_some_and(|l|
            cx.names[l].starts_with(stitchwort_core::pretty::TEXT_REST))))
}

/// Whether `ty` is the type of `MkChar`'s proof field for a known code,
/// `Char.isScalar 100 = True`: what a char pattern's `_` binds. A code that
/// isn't a scalar (a spelled-out `MkChar 55296 _`) has a false statement,
/// which stays visible.
fn known_char_proof(cx: &Ctx, ty: &Value) -> bool {
    let g = cx.g();
    let Some((d, c)) = g
        .env
        .registry()
        .ctor(stitchwort_core::registry::Builtin::MkChar)
    else {
        return false;
    };
    let Some((_, field)) = g.data(d).ctors()[c].fields.get(1) else {
        return false;
    };
    let Term::Eq(_, test, holds) = field.strip_loc() else {
        return false;
    };
    let (Term::Def(is_scalar), _) = test.spine() else {
        return false;
    };
    let Some(quoted) = quote_shown_within_words(&g, cx.level(), ty) else {
        return false;
    };
    let Term::Eq(_, lhs, rhs) = quoted.strip_loc() else {
        return false;
    };
    let (head, args) = lhs.spine();
    matches!(head.strip_loc(), Term::Def(d) if d == is_scalar)
        && matches!(args.as_slice(), [arg] if matches!(arg.strip_loc(),
            Term::Nat(n) if u32::try_from(n.as_ref().clone()).ok().and_then(char::from_u32).is_some()))
        && matches!(
            (rhs.strip_loc(), holds.strip_loc()),
            (Term::Ctor(d1, c1, _), Term::Ctor(d2, c2, _)) if d1 == d2 && c1 == c2
        )
}

/// Takes out of `context` the hypotheses a later one of the same name
/// replaced (a `match` on them, or `rewrite … at`, binds a new one:
/// `cases::stale`) that neither the target nor a hypothesis listed
/// mentions, so that a goal after several `match`es lists each hypothesis
/// once, not every earlier version as `read✝` (SW-1000). How many of those
/// taken out were proofs: a value's earlier copy, as `cases b` leaves of `b`,
/// holds no fact the reader could miss. Those bound by a `λ` stay in
/// `hidden`, for [`GoalSnapshot`].
fn drop_superseded(
    cx: &Ctx,
    expected: &Value,
    context: &mut Vec<Entry>,
    hidden: &mut Vec<(usize, Value)>,
) -> usize {
    let g = cx.g();
    let level = cx.level();
    let stale: Vec<usize> = (context.iter())
        .filter(|e| crate::cases::stale(cx, e.level))
        .map(|e| e.level)
        .collect();
    if stale.is_empty() {
        return 0;
    }
    // The levels the target and the other hypotheses mention; all of them
    // if one can't be read back.
    let mut mentioned: Vec<usize> = Vec::new();
    let mut values = vec![expected];
    for e in context.iter().filter(|e| !stale.contains(&e.level)) {
        values.push(&e.ty);
        values.extend(e.value.as_ref());
    }
    for v in values {
        match quote_shown_within_words(&g, level, v).and_then(|t| levels_in(&t, level)) {
            Some(levels) => mentioned.extend(levels),
            None => return 0,
        }
    }
    let mut proofs = 0;
    context.retain(|e| {
        let keep = !stale.contains(&e.level) || mentioned.contains(&e.level);
        if !keep {
            if crate::rewrite::is_proof_type(cx, &e.ty).unwrap_or(true) {
                proofs += 1;
            }
            if e.value.is_none() && cx.lets[e.level].is_none() {
                hidden.push((e.level, e.ty.clone()));
            }
        }
        keep
    });
    proofs
}

/// Takes out of the goal's hypotheses the variables a pattern match's split
/// left behind that nothing shown mentions: unnamed (`tail✝`, `code✝`,
/// `valid✝`), which a proof can't refer to, and which neither the target
/// nor any hypothesis that stays depends on, as in the catch-all arm after
/// text literals, other than a proof that says more than the split did. They stay in `hidden`, as for [`drop_superseded`].
/// `also` is a second value shown with the goal (what it computes to), which
/// keeps the cells it mentions, and `facts` the levels of the unnamed facts
/// listed under the context, which keep theirs.
fn drop_split_leftovers(
    cx: &Ctx,
    expected: &Value,
    also: Option<&Value>,
    facts: &[usize],
    context: &mut Vec<Entry>,
    hidden: &mut Vec<(usize, Value)>,
) {
    let g = cx.g();
    let level = cx.level();
    let leftover = |e: &Entry| {
        e.value.is_none()
            && cx.lets[e.level].is_none()
            && e.name.contains('✝')
            && cx.name_of_level(e.level).is_none()
    };
    if !context.iter().any(leftover) {
        return;
    }
    let read = |v: &Value| -> Option<Vec<usize>> {
        quote_shown_within_words(&g, level, v).and_then(|t| levels_in(&t, level))
    };
    let mut mentioned = match read(expected) {
        Some(l) => l,
        None => return,
    };
    // What the goal computes to is shown too, so the cells it mentions stay.
    if let Some(also) = also {
        match read(also) {
            Some(l) => mentioned.extend(l),
            None => return,
        }
    }
    for (_, ty) in hidden.iter().filter(|(l, _)| facts.contains(l)) {
        match read(ty) {
            Some(l) => mentioned.extend(l),
            None => return,
        }
    }
    for e in context.iter().filter(|e| !leftover(e)) {
        for v in std::iter::once(&e.ty).chain(e.value.as_ref()) {
            match read(v) {
                Some(l) => mentioned.extend(l),
                None => return,
            }
        }
    }
    // A leftover stays if something shown mentions it, or if it is a proof
    // that says something beyond the split: about no variable (`Char.isScalar
    // 55296`, from a spelled-out `MkChar 55296 _`) or about one that stays
    // (`h✝: n ≠ 5`). Only data, and proofs about dropped cells
    // (`valid✝: Char.isScalar code✝`), are cells of the split. One that stays
    // brings its type's variables with it.
    let cells: Vec<usize> = (context.iter().filter(|e| leftover(e)))
        .map(|e| e.level)
        .collect();
    let mut kept: Vec<usize> = Vec::new();
    loop {
        let before = kept.len();
        for e in context.iter().filter(|e| leftover(e)) {
            if kept.contains(&e.level) {
                continue;
            }
            let Some(about) = read(&e.ty) else { return };
            let says_more = crate::rewrite::is_proof_type(cx, &e.ty).unwrap_or(false)
                && (about.is_empty()
                    || about.iter().any(|l| !cells.contains(l) || kept.contains(l)));
            if mentioned.contains(&e.level) || says_more {
                kept.push(e.level);
                mentioned.extend(about);
            }
        }
        if kept.len() == before {
            break;
        }
    }
    context.retain(|e| {
        let keep = !leftover(e) || kept.contains(&e.level);
        if !keep {
            hidden.push((e.level, e.ty.clone()));
        }
        keep
    });
}

/// The context's entries in an order that shows a variable before a
/// hypothesis whose type (or value) mentions it, keeping the context's own
/// order elsewhere. A `match`'s equation is bound before the pattern
/// variables it mentions, and a case split can refine a hypothesis with a
/// later variable; either way, the goal must not read as if the variable
/// were free in it. This is the order [`GoalSnapshot`] uses.
fn dependency_order(g: &Ev, level: usize, context: Vec<Entry>) -> Vec<Entry> {
    let known: Vec<usize> = context.iter().map(|e| e.level).collect();
    let mut needs: Vec<Vec<usize>> = Vec::with_capacity(context.len());
    for e in &context {
        let mut need = match quote_shown_within_words(g, level, &e.ty)
            .and_then(|term| levels_in(&term, level))
        {
            Some(levels) => levels,
            None => return context,
        };
        if let Some(value) = &e.value {
            let Some(levels) =
                quote_shown_within_words(g, level, value).and_then(|term| levels_in(&term, level))
            else {
                return context;
            };
            need.extend(levels);
        }
        need.retain(|l| *l != e.level && known.contains(l));
        needs.push(need);
    }
    let mut slots: Vec<Option<Entry>> = context.into_iter().map(Some).collect();
    let mut order = Vec::with_capacity(slots.len());
    let mut placed: Vec<usize> = Vec::new();
    while order.len() < slots.len() {
        let Some(next) = (0..slots.len())
            .find(|i| slots[*i].is_some() && needs[*i].iter().all(|l| placed.contains(l)))
        else {
            // Not well-founded (which a well-typed context isn't): keep
            // what is left in its own order rather than lose it.
            order.extend(slots.into_iter().flatten());
            break;
        };
        let entry = slots[next].take().expect("chosen unfilled");
        placed.push(entry.level);
        order.push(entry);
    }
    order
}

/// The error a term with an open goal in it gives when it's finished
/// ([`UNFINISHED`]).
pub(crate) fn open_goal(span: Span) -> Diagnostic {
    Diagnostic::error(UNFINISHED, "this isn't finished: it has an open goal, `?`")
        .with_kind(Kind::OpenGoal)
        .with_label(span, "write what goes here in place of the `?`")
}

/// The error for something that uses an unfinished declaration, at `span`
/// if known ([`UNFINISHED`]).
pub(crate) fn uses_unfinished(span: Option<Span>) -> Diagnostic {
    let d = Diagnostic::error(
        UNFINISHED,
        "this isn't finished: it uses a declaration with an open goal, `?`",
    )
    .with_kind(Kind::OpenGoal);
    match span {
        Some(span) => d.with_label(span, "this uses a declaration that isn't finished"),
        None => d,
    }
}

/// The error for a computation that reached open goal `id`, a `?` standing
/// for data, which has no value to compute with: the run stops there
/// (D3777).
pub(crate) fn reached(e: &Elaborator, id: stitchwort_core::DefId) -> Diagnostic {
    let owner = e.goal_owner_name(id).unwrap_or_default();
    Diagnostic::error(
        "E-UNREACHABLE",
        format!("reached a `?`: `{owner}` isn't written yet"),
    )
    .with_label(e.assumption_span(id), "this `?` was reached")
}

/// The kernel refused a declaration because `terms` (its bodies and types)
/// use a failed declaration: if every failed declaration they use is
/// unfinished, the refusal becomes [`UNFINISHED`]. `own` are the
/// declarations being admitted, failed by the refusal itself.
pub(crate) fn unfinished_dependency<'t>(
    g: &Ev,
    tables: &Tables,
    terms: impl IntoIterator<Item = &'t Term>,
    own: &[HashKey],
    error: Diagnostic,
) -> Diagnostic {
    if error.code != "E-FAILED-DEPENDENCY" {
        return error;
    }
    let terms: Vec<&Term> = terms.into_iter().collect();
    crate::module::note_failed_in(g, &terms, own);
    if tables.unfinished_count() == 0 {
        return error;
    }
    let mut used = Vec::new();
    for term in terms {
        for (t, _) in term.subterms() {
            let (key, state) = match t {
                Term::Def(id) if id.0 < g.env.def_count() => {
                    (HashKey::Def(*id), g.def(*id).state())
                }
                Term::Data(d, _) | Term::Ctor(d, _, _) | Term::Case(_, d, _)
                    if d.0 < g.env.data_count() =>
                {
                    (HashKey::Data(*d), g.data(*d).state())
                }
                _ => continue,
            };
            if state != State::Failed || own.contains(&key) {
                continue;
            }
            if !tables.is_unfinished(key) {
                return error;
            }
            used.push(key);
        }
    }
    if used.is_empty() {
        return error;
    }
    for key in used {
        if let HashKey::Def(id) = key {
            note_used_unfinished(id);
        }
    }
    uses_unfinished(error.primary_span())
}

thread_local! {
    /// The unfinished definitions the declarations being checked use, as
    /// found where a use of one became [`UNFINISHED`]: a declaration that
    /// waits for an open goal makes its users wait for the same goals
    /// (`Elaborator::blocked_on`). Here rather than on the elaborator
    /// because the kernel's refusals are reworded where only the tables are
    /// at hand ([`unfinished_dependency`]). The module empties it at the
    /// start of each component and reads it at the end; an undone attempt's
    /// entries can only name more goals for a component that is unfinished
    /// anyway.
    static USED_UNFINISHED: std::cell::RefCell<Vec<stitchwort_core::DefId>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Notes that the declaration being checked uses unfinished definition
/// `id` (`USED_UNFINISHED`).
pub(crate) fn note_used_unfinished(id: stitchwort_core::DefId) {
    USED_UNFINISHED.with(|u| u.borrow_mut().push(id));
}

/// The unfinished definitions noted since the last call, emptying the list
/// (`USED_UNFINISHED`).
pub(crate) fn take_used_unfinished() -> Vec<stitchwort_core::DefId> {
    USED_UNFINISHED.with(|u| std::mem::take(&mut *u.borrow_mut()))
}

impl Elaborator {
    /// Whether metavariable `m` is an open goal's.
    pub(crate) fn is_goal(&self, m: usize) -> bool {
        self.goals.borrow().pending.iter().any(|p| p.meta == m)
    }

    /// Whether metavariable `m` is an error hole's, or the unknown type of
    /// one whose type nothing said ([`Pending::error`]).
    pub(crate) fn is_error_hole(&self, m: usize) -> bool {
        let Ok(goals) = self.goals.try_borrow() else {
            return false;
        };
        goals.pending.iter().any(|p| {
            p.error
                && (p.meta == m
                    || matches!(&p.target, Value::Neutral(Head::Meta(t), spine) if *t == m && spine.is_empty()))
        })
    }

    /// Whether the declaration being checked has an error hole.
    pub(crate) fn has_error_holes(&self) -> bool {
        self.goals.borrow().pending.iter().any(|p| p.error)
    }

    /// Whether `value` mentions an error hole, its unknowns' solutions put
    /// in.
    pub(crate) fn mentions_error_hole(cx: &Ctx, value: &Value) -> bool {
        let Ok(term) = crate::interfaces::scanned(cx, value) else {
            return false;
        };
        let Ok(term) = cx.e.zonk_keeping(&term, cx.level(), &|_| true) else {
            return false;
        };
        term.subterms()
            .any(|(t, _)| matches!(t, Term::Meta(m) if cx.e.is_error_hole(*m)))
    }

    /// Notes that the printer showed an unsolved unknown as `_` or `_name`
    /// ([`GoalData::has_unknown`]).
    pub(crate) fn note_unknown_printed(&self) {
        if let Ok(goals) = self.goals.try_borrow() {
            goals.unknown_shown.set(true);
        }
    }

    /// Notes that the printer showed a call of the local definition `name`.
    pub(crate) fn note_local_shown(&self, name: &str) {
        if let Ok(goals) = self.goals.try_borrow() {
            let mut shown = goals.locals_shown.borrow_mut();
            if !shown.iter().any(|n| n == name) {
                shown.push(name.to_string());
            }
        }
    }

    /// The error that `make` words from the sides of a comparison, with the
    /// local definitions whose calls it printed for that
    /// ([`stitchwort_syntax::Detail::locals_shown`]).
    pub(crate) fn naming_locals(&self, make: impl FnOnce() -> Diagnostic) -> Diagnostic {
        let taken = || match self.goals.try_borrow() {
            Ok(goals) => goals.locals_shown.take(),
            Err(_) => Vec::new(),
        };
        taken();
        let d = make();
        d.with_locals_shown(taken())
    }

    /// Notes that a message showed metavariable `m`: if it is an error
    /// hole's, the message is about the hole, not the program.
    pub(crate) fn note_meta_shown(&self, m: usize) {
        if self.is_error_hole(m)
            && let Ok(goals) = self.goals.try_borrow()
        {
            goals.error_hole_shown.set(true);
        }
    }

    /// `print`, whose text is no message: what the printer notes of one is
    /// taken back.
    pub(crate) fn shown_unnoted<T>(&self, print: impl FnOnce() -> T) -> T {
        let shown = || {
            let goals = self.goals.borrow();
            (goals.unknown_shown.get(), goals.error_hole_shown.get())
        };
        let (unknown, error_hole) = shown();
        // Set, so that the printer doesn't look for failed definitions.
        let mentioned = self.decl.failed_mentioned.replace(true);
        let stuck = self.decl.stuck_on_goal.borrow().clone();
        let matches = self.decl.matches_shown.borrow().len();
        let out = print();
        self.decl.failed_mentioned.set(mentioned);
        self.decl.stuck_on_goal.replace(stuck);
        self.decl.matches_shown.borrow_mut().truncate(matches);
        let goals = self.goals.borrow();
        goals.unknown_shown.set(unknown);
        goals.error_hole_shown.set(error_hole);
        out
    }

    /// Whether a message showed an error hole since the last call.
    pub(crate) fn take_error_hole_shown(&self) -> bool {
        self.goals.borrow().error_hole_shown.replace(false)
    }

    /// Whether a goal noted, not printed yet, is at `span`.
    pub(crate) fn has_goal_at(&self, span: Span) -> bool {
        self.goals.borrow().pending.iter().any(|p| p.span == span)
    }

    /// How many goals are noted and not printed: a
    /// [`crate::undo::Snapshot`] keeps it, to drop the ones an undone
    /// attempt noted.
    pub(crate) fn pending_goals(&self) -> usize {
        self.goals.borrow().pending.len()
    }

    /// Whether a goal noted after the first `len` is a proposition's.
    pub(crate) fn proof_goal_since(&self, len: usize) -> bool {
        let goals = self.goals.borrow();
        (goals.pending.iter().skip(len)).any(|p| !p.error && p.prop == Some(true))
    }

    /// Drops the goals noted after the first `len`: their attempt was
    /// undone, and their metavariables with it.
    pub(crate) fn drop_goals_since(&self, len: usize) {
        self.goals.borrow_mut().pending.truncate(len);
    }

    /// What a goal noted now is in, for its heading; and what a lemma of it
    /// is named after (`Pending::lemma_base`).
    fn goal_owner(&self) -> (String, Option<String>) {
        let item = self
            .unit
            .module
            .item
            .or(self.unit.module.current.first().copied());
        match item.and_then(|i| self.unit.module.items.get(i)) {
            Some(item) if item.kind == crate::module::Kind::Test => (item.name.clone(), None),
            Some(item) => {
                let last = item.name.rsplit('.').next().unwrap_or(&item.name);
                let base = is_identifier(last).then(|| last.to_string());
                (format!("`{}`", item.name), base)
            }
            None => ("this expression".to_string(), None),
        }
    }

    /// The definition of the item being elaborated: the first its
    /// declaration made (not a lifted helper), if it is a definition.
    fn owner_def(&self) -> Option<stitchwort_core::DefId> {
        let item = self.unit.module.item?;
        if self.unit.module.items.get(item)?.kind != crate::module::Kind::Def {
            return None;
        }
        (self.unit.module.item_defs.get(&item)?.iter().copied()).min_by_key(|id| id.0)
    }

    /// Prints the goals noted, while the metavariables in them still have
    /// their solutions. A goal at a span already printed replaces it.
    pub(crate) fn flush_goals(&self) {
        self.flush_probe();
        let mut pending = std::mem::take(&mut self.goals.borrow_mut().pending);
        // An error hole is no goal of the program's.
        pending.retain(|p| !p.error);
        if pending.is_empty() {
            return;
        }
        // Printing a goal that mentions a failed declaration isn't an error
        // message showing it (`Decl::failed_mentioned`).
        let mentioned = self.decl.failed_mentioned.get();
        let stuck = self.decl.stuck_on_goal.take();
        let printed: Vec<Found> = pending
            .iter()
            .map(|p| {
                let (printed, snapshot) =
                    self.printing_as_checked(|| (self.print_goal(p), self.goal_snapshot_of(p)));
                if let Some(snapshot) = snapshot {
                    let mut kept = self.present.goal_snapshots.borrow_mut();
                    kept.retain(|(span, _)| *span != p.span);
                    if kept.len() >= MAX_SNAPSHOTS {
                        kept.remove(0);
                    }
                    kept.push((p.span, std::rc::Rc::new(snapshot)));
                }
                printed
            })
            .collect();
        self.decl.failed_mentioned.set(mentioned);
        *self.decl.stuck_on_goal.borrow_mut() = stuck;
        let mut goals = self.goals.borrow_mut();
        for mut found in printed {
            if let Some(i) = goals.found.iter().position(|f| f.span == found.span) {
                let earlier = goals.found.remove(i);
                merge_alternative_goals(earlier, &mut found);
            }
            goals.found.push(found);
        }
    }

    /// By level, whether each variable of the context (shown or `hidden`)
    /// has a type ending in `Prop`, for the printer to write a quantifier
    /// over `p n` as `∀`. Each type is read back at the whole context's
    /// depth, not its variable's level: a match refines a hypothesis to
    /// mention the branch's fields, bound after it.
    fn predicate_flags(
        &self,
        depth: usize,
        context: &[Entry],
        hidden: &[(usize, Value)],
    ) -> Vec<bool> {
        let g = &self.ev();
        let mut flags = vec![false; depth];
        let typed = context
            .iter()
            .map(|e| (e.level, &e.ty))
            .chain(hidden.iter().map(|(l, t)| (*l, t)));
        for (level, ty) in typed {
            if level < depth {
                flags[level] = pretty::is_predicate_type(g, depth, ty);
            }
        }
        flags
    }

    /// The patterns that split a variable of type `ty` (see
    /// [`Elaborator::constructor_patterns`]), if its type, unfolded, is a
    /// data type.
    fn split_patterns_of(&self, ty: &Value) -> Option<Vec<String>> {
        let g = &self.ev();
        match stitchwort_core::value::force(g, ty.clone()).ok()? {
            Value::Data(d, _) => self.constructor_patterns(d),
            _ => None,
        }
    }

    /// `context` printed, each type with the alias it was named by, if any
    /// (`counts: Counts`, SW-858), else as written with what it computes
    /// to (D3954): the goal's rule ([`written_unless_same`]).
    fn print_hypotheses(
        &self,
        scope: &GoalScope,
        names: &[Name],
        context: &[Entry],
        taken: Option<&TakenDisplay>,
    ) -> Vec<Hypothesis> {
        let g = &self.ev();
        let predicates = self.predicate_flags(names.len(), context, &[]);
        let show = |v: &Value| {
            pretty::value_for_goal(
                g,
                scope,
                names,
                &predicates,
                &taken_value(taken, g, names.len(), v),
            )
        };
        context
            .iter()
            .map(|e| {
                let (ty, computed) = if let Some(term) = &e.written {
                    let before = e.level.min(names.len());
                    let term = taken_term(taken, g, before, term);
                    let ty = pretty::term_for_goal_in(
                        g,
                        scope,
                        &names[..before],
                        &predicates[..before.min(predicates.len())],
                        &term,
                    );
                    (ty, None)
                } else {
                    let ty = (crate::dot::meta_name_in(self, names.len(), &e.ty)
                        .ok()
                        .flatten())
                    .unwrap_or_else(|| e.ty.clone());
                    let ty = taken_value(taken, g, names.len(), &ty);
                    let computed = show(&ty);
                    match written_unless_same(g, scope, names, &predicates, &ty, &computed) {
                        Some(written) => (written, Some(computed)),
                        None => (computed, None),
                    }
                };
                Hypothesis {
                    name: e.name.clone(),
                    ty,
                    computed,
                    value: e.value.as_ref().map(show),
                    splits: self
                        .split_patterns_of(&e.ty)
                        .map(|patterns| self.reachable_patterns(e.level, context, patterns)),
                }
            })
            .collect()
    }

    /// The unnamed guards' facts printed, each as written where it was bound,
    /// as a hypothesis's type is.
    fn print_guards(
        &self,
        scope: &GoalScope,
        names: &[Name],
        predicates: &[bool],
        taken: Option<&TakenDisplay>,
        guards: &Guards,
    ) -> Vec<String> {
        let g = &self.ev();
        (guards.hidden.iter())
            .filter(|(l, _)| guards.levels.contains(l))
            .map(
                |(l, ty)| match guards.written.iter().find(|(w, _)| w == l) {
                    Some((_, term)) if *l <= names.len() => pretty::term_for_goal_in(
                        g,
                        scope,
                        &names[..*l],
                        &predicates[..(*l).min(predicates.len())],
                        &taken_term(taken, g, *l, term),
                    ),
                    _ => pretty::value_for_goal(
                        g,
                        scope,
                        names,
                        predicates,
                        &taken_value(taken, g, names.len(), ty),
                    ),
                },
            )
            .collect()
    }

    /// `patterns` (one for each constructor of the type of the variable at
    /// `level`, in order) less the ones a hypothesis rules out: with `h: x =
    /// C …` in `context`, splitting `x` only has the case of `C`, since the
    /// others would be arms the checker calls unreachable (`W-UNREACHABLE`).
    fn reachable_patterns(
        &self,
        level: usize,
        context: &[Entry],
        patterns: Vec<String>,
    ) -> Vec<String> {
        let g = &self.ev();
        let is_variable = |v: &Value| matches!(v, Value::Neutral(Head::Var(l, _, _), spine) if *l == level && spine.is_empty());
        let fixed = context.iter().find_map(|h| {
            let Value::Eq(_, a, b) = force(g, h.ty.clone()).ok()? else {
                return None;
            };
            let (a, b) = (force(g, (*a).clone()).ok()?, force(g, (*b).clone()).ok()?);
            match (&a, &b) {
                (v, Value::Ctor(_, c, _)) | (Value::Ctor(_, c, _), v) if is_variable(v) => Some(*c),
                _ => None,
            }
        });
        match fixed {
            Some(c) if c < patterns.len() => vec![patterns[c].clone()],
            _ => patterns,
        }
    }

    /// Asks for the context at byte `offset` of `file` (docs/proposals/
    /// editor-and-playground-roadmap.md §2, item 2): while the file is
    /// checked, the smallest expression containing the offset notes its
    /// type and the names in scope there, as a goal does. Call before
    /// loading the file; read the answer with
    /// [`Elaborator::take_probed_context`] after.
    pub fn probe_context(&self, file: FileId, offset: u32) {
        let mut goals = self.goals.borrow_mut();
        goals.probe = Probe {
            want: Some((file, offset)),
            ..Probe::default()
        };
    }

    /// Asks for what can follow the `.` before byte `offset` of `file`, the
    /// start of the name after it (completion; the editor writes a dummy
    /// name there so that the text parses): while the file is checked, the
    /// receiver's members, or the namespace's ([`crate::dot`]'s rule). Call
    /// before loading the file; read the answer with
    /// [`Elaborator::take_probed_members`] after.
    pub fn probe_members(&self, file: FileId, offset: u32) {
        let mut goals = self.goals.borrow_mut();
        goals.probe = Probe {
            members_at: Some((file, offset)),
            ..Probe::default()
        };
    }

    /// Has the namespace of `file` checked rather than replayed from the
    /// check cache, for what is recorded only as it is checked
    /// ([`Elaborator::record_expansions`]). Call before loading the file, in
    /// a session that records navigation: without it, single proofs are
    /// replayed too.
    pub fn check_afresh(&self, file: FileId) {
        self.goals.borrow_mut().probe = Probe {
            afresh: Some(file),
            ..Probe::default()
        };
    }

    /// Ends what [`Elaborator::check_afresh`] asked for.
    pub(crate) fn end_check_afresh(&self) {
        self.goals.borrow_mut().probe.afresh = None;
    }

    /// What [`Elaborator::probe_members`] found, once: none if checking
    /// never reached the `.`.
    pub fn take_probed_members(&self) -> Option<Vec<crate::nav::ScopeName>> {
        std::mem::take(&mut self.goals.borrow_mut().probe).members
    }

    /// Whether the name at `span` (a name after a `.`, or a dotted name
    /// it ends) is the one after the probed `.`: if so, the probe is taken,
    /// so the receiver's own names, elaborated next, aren't.
    pub(crate) fn take_members_probe(&self, span: Span) -> bool {
        let mut goals = self.goals.borrow_mut();
        let Some((file, at)) = goals.probe.members_at else {
            return false;
        };
        let hit = span.file == file && span.start <= at && at <= span.end;
        if hit {
            goals.probe.members_at = None;
        }
        hit
    }

    pub(crate) fn found_members(&self, members: Vec<crate::nav::ScopeName>) {
        self.goals.borrow_mut().probe.members = Some(members);
    }

    /// Whether one of `files` is asked about: a context, the members after a
    /// `.`, or what only checking it records.
    pub(crate) fn probes_one_of(&self, files: &[crate::project::SourceUnit]) -> bool {
        let probe = &self.goals.borrow().probe;
        let at = probe.want.or(probe.members_at).map(|(file, _)| file);
        let Some(probed) = at.or(probe.afresh) else {
            return false;
        };
        files.iter().any(|f| f.file == Some(probed))
    }

    /// What [`Elaborator::probe_context`] found, once: none if neither an
    /// expression checked nor a step contains the position (it is in a
    /// signature, a comment, a declaration that didn't parse).
    pub fn take_probed_context(&self) -> Option<ContextAt> {
        self.flush_goals();
        let probe = std::mem::take(&mut self.goals.borrow_mut().probe);
        let (file, at) = probe.want?;
        let mut steps = probe.printed;
        // A step checked twice (an arm compiled again) keeps the last.
        let mut seen = stitchwort_core::collections::HashSet::default();
        steps.reverse();
        steps.retain(|s| seen.insert((s.form, s.head.start, s.head.end)));
        steps.sort_by_key(|s| (s.head.start, std::cmp::Reverse(s.head.end)));
        number_arms(&mut steps);
        let step = (steps.iter())
            .filter(|s| s.head.file == file && s.head.start <= at && at < s.head.end)
            .min_by_key(|s| s.head.end - s.head.start)
            .or_else(|| {
                // A rule's `rewrite`, `at` or `then`: the first rule's step,
                // as `steps` are in source order.
                (steps.iter()).find(|s| {
                    (s.extra.iter()).any(|r| r.file == file && r.start <= at && at < r.end)
                })
            })
            .cloned();
        let mut found = match (probe.found, &step) {
            (_, Some(step)) => ContextAt {
                span: step.head,
                ty: step.after.clone(),
                ty_written: step.after_written.clone(),
                checked: true,
                proof: step.proof,
                found: None,
                locals: step.locals.clone(),
                facts: step.facts.clone(),
                notes: step.notes.clone(),
                declaration: None,
                step: None,
                steps: Vec::new(),
            },
            (Some(found), None) => found,
            (None, None) => return None,
        };
        found.declaration = probe.declaration;
        found.step = step;
        found.steps = steps;
        Some(found)
    }

    /// Notes the declaration of `module` the probed position is in, if
    /// any: its steps are recorded while it is checked. Its text is that of
    /// every declaration of its name (a signature and its equations).
    pub(crate) fn probe_declaration(&self, module: &stitchwort_syntax::ast::Module) {
        use stitchwort_syntax::ast::Decl;
        let mut goals = self.goals.borrow_mut();
        let Some((file, at)) = goals.probe.want else {
            return;
        };
        let name = |d: &Decl| match d {
            Decl::Signature { name, .. }
            | Decl::Equation { name, .. }
            | Decl::Data { name, .. }
            | Decl::Ability { name, .. }
            | Decl::Rules { name, .. } => Some(name.text.clone()),
            Decl::Test { .. } => None,
        };
        let inside = |d: &Decl| d.span().file == file && d.span().start <= at && at <= d.span().end;
        let Some(hit) = module.decls.iter().find(|d| inside(d)) else {
            return;
        };
        let mut span = hit.span();
        if let Some(written) = name(hit) {
            for d in &module.decls {
                if d.span().file == file && name(d).as_ref() == Some(&written) {
                    span = span.to(d.span());
                }
            }
        }
        goals.probe.within = Some(span);
    }

    /// Whether a step at `head` is recorded: it is in the probed
    /// declaration, and written there (not generated, and not empty, as
    /// what a declaration generates can be at an empty span).
    pub(crate) fn records_steps(&self, head: Span) -> bool {
        let goals = self.goals.borrow();
        let Some(within) = goals.probe.within else {
            return false;
        };
        head.file == within.file
            && head.start < head.end
            && within.start <= head.start
            && head.end <= within.end
            && !(self.present.nav.as_ref()).is_some_and(|nav| nav.borrow().generated > 0)
    }

    /// Notes a step, with the names in scope after it in `cx`; call when
    /// [`Elaborator::records_steps`] says so.
    pub(crate) fn note_step(&self, cx: &Ctx, note: StepNote) {
        let names = cx.shown_names(true);
        let guards = guard_levels(cx);
        let Listed {
            context,
            hidden,
            superseded,
        } = listed(cx, &names, (&cx.env, &cx.types), &note.after, None, &guards);
        let known = shown_facts(&crate::arm_display::facts(cx), &context);
        let facts = Unnamed {
            hidden,
            guards,
            written: cx.guard_written.clone(),
            known,
            superseded,
        };
        let proof = crate::rewrite::is_proof_type(cx, &note.after).unwrap_or(false);
        self.goals.borrow_mut().probe.steps.push(StepPending {
            note,
            proof,
            names,
            context,
            facts,
            taken: cx.taken_display(),
        });
    }

    /// A rewrite rule matched, as used: its equation with its unknowns
    /// solved, for the step [`Elaborator::take_rule`] notes.
    pub(crate) fn note_rule(&self, rule: Value) {
        self.goals.borrow_mut().probe.rule = Some(rule);
    }

    pub(crate) fn take_rule(&self) -> Option<Value> {
        self.goals.borrow_mut().probe.rule.take()
    }

    pub(crate) fn pending_steps(&self) -> usize {
        self.goals.borrow().probe.steps.len()
    }

    /// Drops the steps noted after the first `len`: their attempt was
    /// undone.
    pub(crate) fn drop_steps_since(&self, len: usize) {
        self.goals.borrow_mut().probe.steps.truncate(len);
    }

    pub(crate) fn drop_probe_pending(&self) {
        self.goals.borrow_mut().probe.pending = None;
    }

    /// The probe's pending context, to put back with
    /// [`Elaborator::restore_probe_pending`]. `None` unless a probe is
    /// running and has found something, so cheap to take. Boxed so that the
    /// [`crate::undo::Snapshot`] a deep recursion holds a copy of at every
    /// level stays small.
    pub(crate) fn probe_pending(&self) -> Option<Box<ProbePending>> {
        self.goals.borrow().probe.pending.clone().map(Box::new)
    }

    /// Puts back the pending context an undone attempt may have replaced
    /// with one whose metavariables no longer exist.
    pub(crate) fn restore_probe_pending(&self, pending: Option<Box<ProbePending>>) {
        self.goals.borrow_mut().probe.pending = pending.map(|boxed| *boxed);
    }

    /// Pauses the context probe ([`Elaborator::probe_context`]) while code
    /// nobody wrote is checked; give the result to
    /// [`Elaborator::restore_context_probe`].
    pub(crate) fn take_context_probe(&self) -> Option<(FileId, u32)> {
        self.goals.borrow_mut().probe.want.take()
    }

    pub(crate) fn restore_context_probe(&self, want: Option<(FileId, u32)>) {
        self.goals.borrow_mut().probe.want = want;
    }

    /// The expression at `span`, of type `ty` (checked against it if
    /// `checked`), in `cx`: kept if it is the smallest so far to contain
    /// the probed position. Also called on entry to a check, so that an
    /// expression that fails has its goal.
    #[inline]
    pub(crate) fn note_probe(&self, cx: &Ctx, span: Span, ty: &Value, checked: bool) {
        let Some((file, at)) = self.goals.borrow().probe.want else {
            return;
        };
        if span.file != file || span.start > at || at > span.end {
            return;
        }
        self.note_probed(cx, span, ty, checked);
    }

    /// [`Elaborator::note_probe`] for an expression that contains the
    /// probed position. Out of line: every check calls `note_probe`, and its
    /// frame is under every nested check.
    #[inline(never)]
    fn note_probed(&self, cx: &Ctx, span: Span, ty: &Value, checked: bool) {
        // What a declaration generates is written nowhere.
        if (self.present.nav.as_ref()).is_some_and(|nav| nav.borrow().generated > 0) {
            return;
        }
        // At an arm, the goal as the arm is written (`crate::arm_display`).
        let view = crate::arm_display::view(cx, ty);
        let known = view.as_ref().map_or(Vec::new(), |v| v.facts.clone());
        let view = view.filter(|v| v.changed);
        let mut goals = self.goals.borrow_mut();
        let mut found = None;
        if let Some(p) = &mut goals.probe.pending {
            if p.span.end - p.span.start < span.end - span.start {
                return;
            }
            // The same expression noted again: once on entry to its check,
            // once with the type inferred for it, once checked. Both the
            // type expected and the type found are kept.
            if p.span == span {
                match (p.checked, checked) {
                    (true, false) => {
                        p.found = Some(ty.clone());
                        return;
                    }
                    (false, true) => found = Some(p.ty.clone()),
                    (true, true) => found = p.found.clone(),
                    (false, false) => {}
                }
            }
        }
        let names = cx.shown_names(true);
        let (env, types) = match &view {
            Some(v) => (&v.env[..], &v.types[..]),
            None => (&cx.env[..], &cx.types[..]),
        };
        let ty = view.as_ref().and_then(|v| v.goal.as_ref()).unwrap_or(ty);
        let guards = guard_levels(cx);
        let computed = view.as_ref().and_then(|v| v.computed.as_ref());
        // An arm as written keeps no cell for a guard's sake, as in
        // `arm_goal`.
        let keep: &[usize] = if view.is_some() { &[] } else { &guards };
        let Listed {
            context,
            hidden,
            superseded,
        } = listed(cx, &names, (env, types), ty, computed, keep);
        let facts = Unnamed {
            hidden,
            guards,
            written: cx.guard_written.clone(),
            known: shown_facts(&known, &context),
            superseded,
        };
        goals.probe.pending = Some(ProbePending {
            span,
            ty: ty.clone(),
            checked,
            proof: crate::rewrite::is_proof_type(cx, ty).unwrap_or(false),
            found,
            names,
            context,
            facts,
            taken: cx.taken_display(),
        });
    }

    /// Prints the context and steps a probe noted, while their
    /// metavariables have their solutions.
    fn flush_probe(&self) {
        let (pending, steps) = {
            let mut goals = self.goals.borrow_mut();
            let probe = &mut goals.probe;
            (probe.pending.take(), std::mem::take(&mut probe.steps))
        };
        if pending.is_none() && steps.is_empty() {
            return;
        }
        let g = &self.ev();
        let (printed, found) = self.printing_as_checked(|| {
            let mut printed = Vec::new();
            for s in &steps {
                let scope = GoalScope {
                    e: self,
                    span: s.note.head,
                };
                let predicates = self.predicate_flags(s.names.len(), &s.context, &s.facts.hidden);
                let taken = s.taken.as_ref();
                let guards = s.facts.guards();
                let guards = self.print_guards(&scope, &s.names, &predicates, taken, &guards);
                let show = |v: &Value| {
                    pretty::value_for_goal(
                        g,
                        &scope,
                        &s.names,
                        &predicates,
                        &taken_value(taken, g, s.names.len(), v),
                    )
                };
                let written = |v: &Value| {
                    written_unless_same(
                        g,
                        &scope,
                        &s.names,
                        &predicates,
                        &taken_value(taken, g, s.names.len(), v),
                        &show(v),
                    )
                };
                let locals = self.print_hypotheses(&scope, &s.names, &s.context, taken);
                let adds = (s.context.iter())
                    .filter(|e| s.note.adds.contains(&e.level))
                    .map(|e| e.name.clone())
                    .collect();
                let after = show(&s.note.after);
                let after_written = match &s.note.after_term {
                    Some(term) => {
                        let term = taken_term(taken, g, s.names.len(), term);
                        let line =
                            pretty::term_for_goal_in(g, &scope, &s.names, &predicates, &term);
                        (line != after && !shows_helper(&line)).then_some(line)
                    }
                    None => written(&s.note.after),
                };
                printed.push(StepAt {
                    form: s.note.form,
                    head: s.note.head,
                    index: s.note.index,
                    before: s.note.before.as_ref().map(show),
                    before_written: s.note.before.as_ref().and_then(written),
                    after,
                    after_written,
                    proof: s.proof,
                    locals,
                    facts: fact_lines(&s.facts.known, &guards),
                    notes: superseded_note(s.facts.superseded).into_iter().collect(),
                    adds,
                    rule: s.note.rule.as_ref().map(show),
                    target: s.note.target.clone(),
                    parts: s.note.parts.clone(),
                    extra: s.note.extra.clone(),
                });
            }
            let found = pending.map(|p| {
                let scope = GoalScope {
                    e: self,
                    span: p.span,
                };
                let taken = p.taken.as_ref();
                let locals = self.print_hypotheses(&scope, &p.names, &p.context, taken);
                let predicates = self.predicate_flags(p.names.len(), &p.context, &p.facts.hidden);
                let guards = p.facts.guards();
                let guards = self.print_guards(&scope, &p.names, &predicates, taken, &guards);
                let show = |v: &Value| {
                    pretty::value_for_goal(
                        g,
                        &scope,
                        &p.names,
                        &predicates,
                        &taken_value(taken, g, p.names.len(), v),
                    )
                };
                let ty = show(&p.ty);
                let ty_written = written_unless_same(
                    g,
                    &scope,
                    &p.names,
                    &predicates,
                    &taken_value(taken, g, p.names.len(), &p.ty),
                    &ty,
                );
                let found = p.found.as_ref().map(show).filter(|f| *f != ty);
                ContextAt {
                    span: p.span,
                    ty,
                    ty_written,
                    checked: p.checked,
                    proof: p.proof,
                    found,
                    locals,
                    facts: fact_lines(&p.facts.known, &guards),
                    notes: superseded_note(p.facts.superseded).into_iter().collect(),
                    declaration: None,
                    step: None,
                    steps: Vec::new(),
                }
            });
            (printed, found)
        });
        let owner = self.goal_owner().0;
        let owner = owner.trim_matches('`').to_string();
        let mut goals = self.goals.borrow_mut();
        let probe = &mut goals.probe;
        probe.printed.extend(printed);
        if let Some(found) = found {
            probe.found = Some(found);
        }
        probe.declaration = Some(owner);
    }

    /// Where two handlers that the goal `p`, shown as `lines`, shows alike
    /// differ ([`crate::shown_apart::handlers`]).
    fn handlers_note(&self, p: &Pending, scope: &GoalScope, lines: &[String]) -> Option<String> {
        let g = &self.ev();
        let taken = p.taken.as_ref();
        let read = |value: &Value| {
            let value = taken_value(taken, g, p.names.len(), value);
            let budget = &g.machine.budget;
            let read = budget.aside(budget.limits(), || {
                let level = p.names.len();
                let computed =
                    stitchwort_core::value::quote_shown_computed_at_most(g, level, &value, 50_000)?;
                let written = stitchwort_core::value::quote_as_written_shown(g, level, &value)?;
                Ok::<_, stitchwort_core::ResourceError>(
                    computed.into_iter().chain([written]).collect(),
                )
            });
            read.unwrap_or_default()
        };
        let mut stated: Vec<crate::shown_apart::Stated> = (p.context.iter())
            .filter(|e| e.written.is_none())
            .map(|e| crate::shown_apart::Stated {
                whose: format!("`{}`", e.name),
                terms: read(&e.ty),
            })
            .collect();
        stated.push(crate::shown_apart::Stated {
            whose: "the goal".to_string(),
            terms: read(&p.expected),
        });
        crate::shown_apart::handlers(g, scope, &p.names, &stated, lines)
    }

    fn print_goal(&self, leaf: &Pending) -> Found {
        // A goal at an arm shows the arm as written: its context and goal in
        // place of the leaf's.
        let arm = leaf.arm.as_deref();
        let viewed;
        let p = match arm {
            Some(a) => {
                viewed = Pending {
                    expected: a.expected.clone(),
                    context: a.context.clone(),
                    hidden: a.hidden.clone(),
                    superseded: a.superseded,
                    arm: None,
                    statement: a.statement.clone(),
                    ..leaf.clone()
                };
                &viewed
            }
            None => leaf,
        };
        let computed = arm.and_then(|a| a.computed.as_ref());
        let g = &self.ev();
        let scope = GoalScope {
            e: self,
            span: p.span,
        };
        let predicates = self.predicate_flags(p.names.len(), &p.context, &p.hidden);
        let taken = p.taken.as_ref();
        let show = |v: &Value| {
            pretty::value_for_goal(
                g,
                &scope,
                &p.names,
                &predicates,
                &taken_value(taken, g, p.names.len(), v),
            )
        };
        let hypotheses = self.print_hypotheses(&scope, &p.names, &p.context, taken);
        let mut lines: Vec<String> = Vec::new();
        for h in &hypotheses {
            lines.push(match &h.value {
                Some(value) => format!("{}: {} := {}", h.name, h.ty, value),
                None => format!("{}: {}", h.name, h.ty),
            });
            if let Some(computed) = h.computed.as_deref().and_then(computes_to_shown)
                && !only_leaves_out(computed, &h.ty)
                && !only_spells_out(computed, &h.ty)
            {
                lines.push(format!("  computes to {computed}"));
            }
        }
        if let Ok(goals) = self.goals.try_borrow() {
            goals.unknown_shown.set(false);
        }
        // Forcing leaves a metavariable only if it's unsolved.
        let known = !matches!(
            force(g, p.expected.clone()),
            Ok(Value::Neutral(Head::Meta(_), _))
        );
        let target = if known {
            show(computed.unwrap_or(&p.expected))
        } else {
            "(the type here isn't known yet)".to_string()
        };
        let written = if known {
            let expected = taken_value(taken, g, p.names.len(), &p.expected);
            let by_value =
                || written_unless_same(g, &scope, &p.names, &predicates, &expected, &target);
            let by_statement = || {
                let s = p.statement.as_deref()?;
                stated_unless_same(g, &scope, &p.names, &predicates, s, &p.expected, &target)
            };
            // A `Prop` definition's call, as the goal was checked against
            // it: the unfolding is what the value gives back, so the call
            // is tried before it, after the statement.
            match leaf.named.as_ref().filter(|_| arm.is_none()) {
                Some(named) => by_statement()
                    .or_else(|| {
                        let named = taken_value(taken, g, p.names.len(), named);
                        written_unless_same(g, &scope, &p.names, &predicates, &named, &target)
                    })
                    .or_else(by_value),
                // The statement first: the value has computed a call in a
                // pattern's variables away (`countAbove k []` is `0`),
                // where the statement still writes it.
                None => by_statement().or_else(by_value),
            }
        } else {
            None
        };
        let has_unknown = (self.goals.try_borrow()).is_ok_and(|g| g.unknown_shown.replace(false));
        // Bare types, as the lemma below takes them.
        let guards = self.print_guards(
            &scope,
            &p.names,
            &predicates,
            taken,
            &Guards {
                hidden: &p.hidden,
                levels: &p.guard_facts,
                written: &p.guard_written,
            },
        );
        let facts = fact_lines(arm.map_or(&[], |a| &a.facts), &guards);
        lines.extend(facts.iter().cloned());
        lines.push(format!("⊢ {}", written.as_deref().unwrap_or(&target)));
        if let Some(written) = &written
            && let Some(computed) = computes_to_shown(&target)
            && !only_leaves_out(computed, written)
            && !only_spells_out(computed, written)
        {
            lines.push(format!("  computes to {computed}"));
        }
        let lemma = if known {
            let all_facts: Vec<String> = arm
                .map_or(&[][..], |a| a.facts.as_slice())
                .iter()
                .chain(&guards)
                .cloned()
                .collect();
            // The goal as written first: the pasted lemma reads like the
            // goal shown. Where that text, pasted, isn't the same goal, the
            // computed form, hypotheses and target alike.
            let any_written = written.is_some() || hypotheses.iter().any(|h| h.computed.is_some());
            let computed_hypotheses: Vec<Hypothesis> = (hypotheses.iter())
                .map(|h| Hypothesis {
                    ty: h.computed.clone().unwrap_or_else(|| h.ty.clone()),
                    computed: None,
                    ..h.clone()
                })
                .collect();
            let w = written.as_deref().unwrap_or(&target);
            // The printed text leaves out the proof another `?` stands for,
            // so a lemma may be a statement nothing proves well formed
            // (`xs.getLt a < ys.length`, with nothing bounding `a`): then
            // one that doesn't check isn't offered.
            let holds_goal = self.holds_open_proof(p);
            (any_written || holds_goal)
                .then_some(w)
                .filter(|w| self.written_is_the_goal(p, &hypotheses, &all_facts, w, &target, &show))
                .and_then(|w| {
                    self.lemma_of(p, &hypotheses, &all_facts, w, &show, written.is_none())
                        .ok()
                })
                .or_else(|| {
                    if holds_goal {
                        return None;
                    }
                    self.lemma_of(p, &computed_hypotheses, &all_facts, &target, &show, true)
                        .ok()
                })
        } else {
            None
        };
        let mut diagnostic =
            Diagnostic::goal(format!("in {}", p.owner)).with_label(p.span, lines.join("\n"));
        if known && is_false_eq_true(g, &p.expected) {
            diagnostic = diagnostic.with_note(
                "`False` here is the Bool, so this goal is `False = True`, which has no proof \
                 unless the hypotheses contradict each other; for a proposition with no proof, \
                 write `Void`",
            );
        }
        if let Some(note) = superseded_note(p.superseded) {
            diagnostic = diagnostic.with_note(note);
        }
        if lines
            .iter()
            .any(|l| l.contains("(handle ") && l.contains(" with …)"))
        {
            diagnostic = diagnostic.with_note(
                "`(handle c with …)` is a handler that has started on the computation `c`: \
                 its clauses aren't shown, and what remains is what `c` does next",
            );
            if let Some(note) = self.handlers_note(p, &scope, &lines) {
                diagnostic = diagnostic.with_note(note);
            }
        }
        if let Some(a) = arm
            && let Some((n, _)) = &a.cases
        {
            let which = if a.as_written {
                "the arm as written, not any one case"
            } else {
                "the last of them"
            };
            diagnostic = diagnostic.with_note(format!(
                "this arm is checked in {n} cases; the goal shown is {which}"
            ));
        }
        if let Some(a) = arm
            && !a.facts.is_empty()
        {
            let mut note = "the `≠` lines are known from the arms above; `auto` and `byDecision` \
                            prove them"
                .to_string();
            if compares_numbers(g, &p.expected) {
                note.push_str(", and `arithmetic` uses those about numbers");
            }
            diagnostic = diagnostic.with_note(note);
        }
        diagnostic.detail_mut().goal = Some(GoalData {
            owner: p.owner.to_string(),
            hypotheses,
            facts,
            target,
            written,
            has_unknown,
            prop: p.prop,
            lemma: None,
        });
        let alternatives = match &leaf.alternative {
            Some(a) => vec![(a.clone(), lines.join("\n"))],
            None => Vec::new(),
        };
        Found {
            span: p.span,
            diagnostic,
            base: p.lemma_base.clone(),
            lemma,
            alternatives,
        }
    }

    /// The goal `p`, printed as `hypotheses` and `target`, as a declaration
    /// of its own less its name: its keyword, and what follows the name
    /// (` (n: Nat): n + 0 = n := ?`). Or why not, if it might not mean the
    /// same at the top level of the file (docs/proposals/code-navigation.md,
    /// "Goals"): a `let` of data is in scope (its value would be lost); a
    /// name in it can't be written there (`n✝`, a compiler-made `%x`, a
    /// declaration or constructor that needs an import); it mentions a
    /// variable the goal doesn't show (a `_`), or a hypothesis mentions a
    /// later one; a part isn't shown in full (`…`) or isn't known (`?`);
    /// or whether it's a proposition wasn't known.
    fn lemma_of(
        &self,
        p: &Pending,
        hypotheses: &[Hypothesis],
        facts: &[String],
        target: &str,
        show: &dyn Fn(&Value) -> String,
        computed: bool,
    ) -> Result<(&'static str, String), &'static str> {
        let keyword = match p.prop {
            Some(true) => "theorem",
            Some(false) => "def",
            None => return Err("prop unknown"),
        };
        if p.context.iter().any(|e| e.value.is_some()) {
            return Err("let of data");
        }
        if !hypotheses.iter().all(|h| is_identifier(&h.name)) {
            return Err("unwritable hypothesis name");
        }
        // `%` before a name: a compiler-made one (`n % 2` is fine).
        let unwritable = |text: &str| {
            text.contains(['✝', '?', '…', '\n'])
                || text.contains("(body of ")
                || text.contains("(step of ")
                || text
                    .split('%')
                    .skip(1)
                    .any(|after| after.starts_with(|c: char| c.is_alphanumeric() || c == '_'))
        };
        if unwritable(target)
            || hypotheses.iter().any(|h| unwritable(&h.ty))
            || facts.iter().any(|f| unwritable(f))
        {
            return Err("unwritable text");
        }
        // Every variable the goal mentions is one it shows, a hypothesis's
        // type mentioning only those before it (a case split can refine an
        // earlier one's type with a later one).
        let g = &self.ev();
        let level = p.names.len();
        let levels: Vec<usize> = p.context.iter().map(|e| e.level).collect();
        let mut declarations = Vec::new();
        let mut ctors = Vec::new();
        let mut writable = |v: &Value, shown: &[usize], ascribable: bool| {
            let Ok(term) = pretty::shown(g, level, v) else {
                return false;
            };
            term.subterms().all(|(t, binders)| match t {
                Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) => {
                    *i < binders
                        || (i - binders < level && shown.contains(&(level - 1 - (i - binders))))
                }
                Term::Meta(_) => false,
                // An equation's type isn't written, but inferred from a
                // side: two constructor terms that name no type's parameters
                // leave it open (`Err msg = Err msg`, `[] = []`).
                // The target's own equation is written with an ascription
                // on its left side (below); a nested one isn't.
                Term::Eq(_, a, b) => {
                    !(loose_ctor(g, a) && loose_ctor(g, b)) || (ascribable && binders == 0)
                }
                Term::Def(id) if id.0 < g.env.def_count() => {
                    declarations.push(Declaration::Def(*id));
                    true
                }
                Term::Data(d, _) if d.0 < g.env.data_count() => {
                    declarations.push(Declaration::Data(*d));
                    true
                }
                Term::Ctor(d, c, _) if d.0 < g.env.data_count() => {
                    ctors.push((*d, *c));
                    true
                }
                Term::Def(_) | Term::Data(..) | Term::Ctor(..) => false,
                _ => true,
            })
        };
        if !writable(&p.expected, &levels, true) {
            return Err("target mentions a hidden variable");
        }
        if !(p.context.iter().enumerate()).all(|(k, e)| writable(&e.ty, &levels[..k], false)) {
            return Err("hypothesis mentions a hidden or later variable");
        }
        // Every declaration it names, it names as the top level of the file
        // can. The printer names one by the shortest part of its name that
        // means it here, else by its whole name (`Std.List.count`), which
        // only a declaration the file can't name at all (one internal to the
        // library) fails. One shown as notation (`+`, a record update) isn't
        // named.
        let text: Vec<&str> = std::iter::once(target)
            .chain(hypotheses.iter().map(|h| h.ty.as_str()))
            .chain(facts.iter().map(String::as_str))
            .collect();
        for declaration in declarations {
            let full = self.full_name(declaration);
            let parts: Vec<&str> = full.split('.').collect();
            let resolves = (0..parts.len()).any(|start| {
                let written = parts[start..].join(".");
                self.names(&written, declaration)
                    && matches!(self.resolve(&written), Resolved::Found { .. })
            });
            let shown = |t: &&str| {
                (0..parts.len()).any(|start| mentions_name(t, &parts[start..].join(".")))
            };
            if !resolves && text.iter().any(shown) {
                return Err("names a declaration it can't");
            }
        }
        // A constructor is shown by its own name (`Done y`), unless as a
        // literal or a record.
        for (d, c) in ctors {
            let name = &*g.data(d).ctors()[c].name;
            let resolves = matches!(
                self.resolve(name),
                Resolved::Found { global: crate::Global::Ctor(e, k), .. } if e == d && k == c
            );
            if !resolves && text.iter().any(|t| mentions_name(t, name)) {
                return Err("names a constructor it can't");
            }
        }
        let performs = self.is_computation(&p.expected);
        let result = |target: &str| match performs {
            // The row of a definition's result, which brackets would make a
            // record.
            true => target.to_string(),
            false => bracketed(target),
        };
        // An equation whose two sides leave its type open can't be pasted
        // back as `Err msg = Err msg`: the left side says it, `(Err msg: Result b Text) = Err msg`.
        let ascribed = match force(g, p.expected.clone()) {
            Ok(Value::Eq(ty, a, b))
                if (pretty::shown(g, level, &a).is_ok_and(|t| loose_ctor(g, &t)))
                    && (pretty::shown(g, level, &b).is_ok_and(|t| loose_ctor(g, &t)))
                    && computed =>
            {
                let (ty, a, b) = (show(&ty), show(&a), show(&b));
                let written = format!("({a}: {ty}) = {b}");
                // The printer ascribes a left side with a `Vec` in brackets
                // itself (`([[x, ..v]]: List (Vec Nat (Succ n))) = …`).
                if target == written {
                    return Ok((keyword, lemma_rest(hypotheses, facts, &result(target))));
                }
                if target != format!("{a} = {b}") || unwritable(&ty) {
                    return Err("equation with an open type that can't be ascribed");
                }
                Some(written)
            }
            _ => None,
        };
        let target = ascribed.as_deref().unwrap_or(target);
        Ok((keyword, lemma_rest(hypotheses, facts, &result(target))))
    }

    /// Whether `ty` is the type of a computation, printed with its row first
    /// (`{IO, Partial} Nat`).
    fn is_computation(&self, ty: &Value) -> bool {
        let g = &self.ev();
        let registry = g.env.registry();
        match force(g, ty.clone()) {
            Ok(Value::Data(d, _)) => registry.loaded_data(Builtin::Comp) == Some(d),
            Ok(Value::Neutral(Head::Def(id), _)) => {
                registry.is_def(Builtin::CompIn, id)
                    || registry.is_def(Builtin::CompD, id)
                    || g.env.builtins().primitive(id) == Some(Primitive::Delay)
            }
            _ => false,
        }
    }

    /// Whether the goal `p`, or a type in its context, holds a proof that
    /// rests on an open goal: `ys.getLt (xs.getLt a [ok := ?]) [ok := ?]`'s
    /// second.
    fn holds_open_proof(&self, p: &Pending) -> bool {
        if !self.any_assumption() {
            return false;
        }
        let g = &self.ev();
        let shown = p.context.iter().map(|e| &e.ty);
        let hidden = p.hidden.iter().map(|(_, ty)| ty);
        std::iter::once(&p.target)
            .chain(shown)
            .chain(hidden)
            .any(|v| {
                crate::check::quote_folded(g, p.names.len(), v).is_ok_and(|t| {
                    crate::lift::defs(&t).any(|id| g.def(id).proof() && self.relies_on_goal(id))
                })
            })
    }

    /// Whether the lemma of the goal `p` with its target written as
    /// `written` is the same goal: its statement is elaborated as the
    /// pasted lemma's would be (the hypotheses and facts printed as
    /// `hypotheses` and `facts` its parameters, in that order, then the
    /// target), and compared by conversion with the goal's target, each of
    /// the lemma's parameters standing for the goal's variable it was made
    /// from, and printed as `target`, the goal's. Anything that doesn't
    /// parse, elaborate, or compare is no.
    /// Where the goal rests on another ([`Self::holds_open_proof`]), so is a
    /// statement with an `[auto]` argument that isn't found.
    /// What the elaboration did is undone.
    fn written_is_the_goal(
        &self,
        p: &Pending,
        hypotheses: &[Hypothesis],
        facts: &[String],
        written: &str,
        target: &str,
        show: &dyn Fn(&Value) -> String,
    ) -> bool {
        if hypotheses.len() != p.context.len() {
            return false;
        }
        let holds_goal = self.holds_open_proof(p);
        // The goal's variable each fact stands for: the unnamed guards'
        // (an arm's facts, which are no variables, stand for none).
        let guards: Vec<usize> = p
            .hidden
            .iter()
            .map(|(l, _)| *l)
            .filter(|l| p.guard_facts.contains(l))
            .collect();
        let arm_facts = facts.len().saturating_sub(guards.len());
        // The text is parsed as a file of its own, and everything the
        // elaboration notes for the editor (references, types, warnings) is
        // left out or cut, so nothing lands at a place in the real file.
        let file = stitchwort_syntax::FileId::SCRATCH;
        let parsed = |text: &str| stitchwort_syntax::parse_expression(file, text).ok();
        let mut cx = Ctx::new(self, Span::point(file, 0));
        let g = &self.ev();
        let mut env: Vec<Value> = Vec::new();
        let warnings = self.attempt.lambda_warnings.borrow().len();
        let result = Elaborator::unnoted_in(&mut cx, |cx| {
            crate::undo::transaction(cx, |cx| {
                let metas = cx.metas().metas.borrow().len();
                let queued = cx.e.attempt.queue.len();
                let asked = cx.e.obligations_queued();
                let level = cx.level();
                for (h, e) in hypotheses.iter().zip(&p.context) {
                    let Some(expr) = parsed(&h.ty) else {
                        return Ok(None);
                    };
                    let (ty, _) = crate::check::check_type(cx, &expr)?;
                    let ty = cx.eval(&ty)?;
                    cx.bind(&h.name, ty);
                    env.push(Value::var_unmarked(e.level));
                }
                let names = fact_names(hypotheses, facts.len());
                for (i, (name, fact)) in names.iter().zip(facts).enumerate() {
                    let Some(expr) = parsed(fact) else {
                        return Ok(None);
                    };
                    let (ty, _) = crate::check::check_type(cx, &expr)?;
                    let ty = cx.eval(&ty)?;
                    cx.bind(name, ty);
                    env.push(match i.checked_sub(arm_facts) {
                        Some(k) => Value::var_unmarked(guards[k]),
                        None => Value::Sort(Sort::Prop),
                    });
                }
                let Some(expr) = parsed(written) else {
                    return Ok(None);
                };
                let (term, _) = crate::check::check_type(cx, &expr)?;
                // A literal nothing types is `Nat` by the end of a
                // declaration. The hypotheses are bound here, so their
                // literals are settled with the statement's.
                Elaborator::settle_rule(cx, queued, metas, level)?;
                // A bound another `?` proves in the goal may have no proof
                // from the lemma's hypotheses.
                if holds_goal && cx.e.unprovable_since(asked, true)?.is_some() {
                    return Ok(None);
                }
                let term = cx.e.zonk(&term, cx.level())?;
                if term.subterms().any(|(t, _)| matches!(t, Term::Meta(_))) {
                    return Ok(None);
                }
                // A body is checked against its type's weak head normal form
                // (`0 < 1` is `True = True`), which is what the goal shows.
                let lemma_target = force(g, stitchwort_core::value::eval(g, &env, &term)?)?;
                // Convertible, and printed as the goal is: a lemma stating
                // `Succ k` as `k + 1` is the same term, but not the goal shown.
                let same = stitchwort_core::value::conv(g, p.level, &lemma_target, &p.expected)?
                    && show(&lemma_target) == target;
                Ok(same.then_some(()))
            })
        });
        self.attempt.lambda_warnings.borrow_mut().truncate(warnings);
        matches!(result, Ok(Some(())))
    }

    /// The goals printed since this was last called, in source order, each
    /// lemma named after its declaration and its place among the
    /// declaration's goals (`addZeroGoal2`; `goal1` in a test).
    pub(crate) fn take_goals(&self) -> Vec<Diagnostic> {
        self.flush_goals();
        let mut found = std::mem::take(&mut self.goals.borrow_mut().found);
        found.sort_by_key(|f| (f.span.file.index(), f.span.start));
        let mut counts: Vec<(Option<String>, usize)> = Vec::new();
        found
            .into_iter()
            .map(|f| {
                let n = match counts.iter_mut().find(|(b, _)| *b == f.base) {
                    Some((_, n)) => {
                        *n += 1;
                        *n
                    }
                    None => {
                        counts.push((f.base.clone(), 1));
                        1
                    }
                };
                let mut d = f.diagnostic;
                if let (Some((keyword, rest)), Some(goal)) =
                    (f.lemma, d.detail.as_mut().and_then(|x| x.goal.as_mut()))
                {
                    let name = match &f.base {
                        Some(base) => format!("{base}Goal{n}"),
                        None => format!("goal{n}"),
                    };
                    goal.lemma = Some(format!("{keyword} {name}{rest}"));
                }
                d
            })
            .collect()
    }

    /// Forgets every goal, noted or printed.
    pub(crate) fn clear_goals(&self) {
        // The probe outlives the goals: it spans the declarations of a file.
        let mut goals = self.goals.borrow_mut();
        let probe = std::mem::take(&mut goals.probe);
        *goals = Goals {
            probe,
            ..Goals::default()
        };
    }
}

/// Whether `text` has `name` in it as a whole name: `List.count` is in
/// `List.count xs`, but not in `Std.List.counts`.
fn mentions_name(text: &str, name: &str) -> bool {
    let part_of_name = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '.' | '%');
    text.match_indices(name).any(|(at, _)| {
        !text[..at].ends_with(part_of_name) && !text[at + name.len()..].starts_with(part_of_name)
    })
}

/// Whether `name` can be written as a plain name: `n`, `xs'`, `h_1`.
fn is_identifier(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next().is_some_and(|c| c.is_alphabetic() || c == '_')
        && chars.all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
        && name != "_"
}

/// How many goals' [`GoalSnapshot`]s an elaborator keeps, the latest.
const MAX_SNAPSHOTS: usize = 256;

/// A goal as the elaborator had it at its `?` (SW-989), for `search --at`:
/// the context's variables and the target as terms, not as printed text, so
/// a goal is searched, and proofs checked at it, whether or not its printed
/// form reads back as the same statement (a hypothesis refined to mention a
/// later pattern variable, a `✝` or compiler-made name, a lifted `%match`,
/// a lambda whose binder the printer captured).
pub struct GoalSnapshot {
    /// The variables, each one's type mentioning only those before it:
    /// the context's order, except that a hypothesis a case split refined
    /// to mention a later variable (`h: line < 3` before `line`) comes
    /// after it.
    pub(crate) vars: Vec<SnapVar>,
    /// The number of variables in scope at the `?`: the terms below are in
    /// that context.
    pub(crate) level: usize,
    pub(crate) target: Term,
    /// The definition the goal is in (SW-993): a call of it is the
    /// induction hypothesis.
    pub(crate) owner: Option<stitchwort_core::DefId>,
    /// What its parameters stand for at the goal (`Pending::owner_args`),
    /// in this context; empty if one couldn't be kept.
    pub(crate) owner_args: Vec<Term>,
}

impl GoalSnapshot {
    /// Whether it mentions a definition numbered `defs` or up.
    pub(crate) fn mentions_from(&self, defs: usize) -> bool {
        let terms = (self.vars.iter())
            .flat_map(|v| std::iter::once(&v.ty).chain(&v.value))
            .chain(std::iter::once(&self.target))
            .chain(&self.owner_args);
        self.owner.is_some_and(|id| id.0 >= defs)
            || (terms.into_iter()).any(|t| crate::lift::defs(t).any(|id| id.0 >= defs))
    }

    /// The definition the goal is in, if it is in one.
    pub fn owner(&self) -> Option<stitchwort_core::DefId> {
        self.owner
    }

    /// A goal of `target` in an empty context, for tests that build terms
    /// the elaborator can't (too deep to elaborate).
    #[cfg(feature = "test-bypass")]
    #[doc(hidden)]
    pub fn target_for_tests(target: Term) -> GoalSnapshot {
        GoalSnapshot {
            vars: Vec::new(),
            level: 0,
            target,
            owner: None,
            owner_args: Vec::new(),
        }
    }
}

pub(crate) struct SnapVar {
    /// Its level at the `?`.
    pub(crate) level: usize,
    /// As shown: `n`, or `n✝`, `%x`, `_` for one a proof can't name.
    pub(crate) name: Name,
    /// Whether a proof can refer to it by `name`.
    pub(crate) writable: bool,
    pub(crate) ty: Term,
    /// For a `let` of data, its value.
    pub(crate) value: Option<Term>,
}

/// The levels `term`, in a context of `level` variables, mentions; `None`
/// if it has an unknown in it.
pub(crate) fn levels_in(term: &Term, level: usize) -> Option<Vec<usize>> {
    let mut out = Vec::new();
    for (t, binders) in term.subterms() {
        match t {
            Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) if *i >= binders => {
                out.push(level.checked_sub(1 + (i - binders))?);
            }
            Term::Meta(_) => return None,
            _ => {}
        }
    }
    Some(out)
}

impl Elaborator {
    /// The goal `p` as terms ([`GoalSnapshot`]), if it can be: every part
    /// known (no unknown left in it), mentioning only variables of the
    /// context, in an order where each type mentions only those before.
    fn goal_snapshot_of(&self, p: &Pending) -> Option<GoalSnapshot> {
        let g = &self.ev();
        let level = p.names.len();
        let quote = |v: &Value| crate::check::quote_folded(g, level, v).ok();
        let mut vars: Vec<SnapVar> = Vec::new();
        for e in &p.context {
            vars.push(SnapVar {
                level: e.level,
                writable: is_identifier(&e.name),
                name: e.name.as_str().into(),
                ty: quote(&e.ty)?,
                value: match &e.value {
                    Some(v) => Some(quote(v)?),
                    None => None,
                },
            });
        }
        for (l, ty) in &p.hidden {
            vars.push(SnapVar {
                level: *l,
                name: p.names[*l].clone(),
                writable: false,
                ty: quote(ty)?,
                value: None,
            });
        }
        let target = quote(&p.target)?;
        // What each mentions, of the variables kept.
        let known: Vec<usize> = vars.iter().map(|v| v.level).collect();
        let owner_args: Vec<Term> = (p.owner_args.iter())
            .map(|v| {
                let t = quote(v)?;
                levels_in(&t, level)?
                    .iter()
                    .all(|l| known.contains(l))
                    .then_some(t)
            })
            .collect::<Option<Vec<Term>>>()
            .unwrap_or_default();
        let mut needs: Vec<Vec<usize>> = Vec::new();
        for v in &vars {
            let mut n = levels_in(&v.ty, level)?;
            if let Some(value) = &v.value {
                n.extend(levels_in(value, level)?);
            }
            n.retain(|l| *l != v.level);
            if !n.iter().all(|l| known.contains(l)) {
                return None;
            }
            needs.push(n);
        }
        if !levels_in(&target, level)?.iter().all(|l| known.contains(l)) {
            return None;
        }
        // Each in turn: the lowest level whose needs are placed.
        let mut order: Vec<usize> = Vec::new();
        let mut placed: Vec<usize> = Vec::new();
        while order.len() < vars.len() {
            let next = (0..vars.len())
                .filter(|i| !order.contains(i))
                .filter(|i| needs[*i].iter().all(|l| placed.contains(l)))
                .min_by_key(|i| vars[*i].level)?;
            order.push(next);
            placed.push(vars[next].level);
        }
        let mut slots: Vec<Option<SnapVar>> = vars.into_iter().map(Some).collect();
        let vars = (order.into_iter())
            .map(|i| slots[i].take().expect("placed once"))
            .collect();
        Some(GoalSnapshot {
            vars,
            level,
            target,
            owner: p.owner_def,
            owner_args,
        })
    }

    /// The snapshot of the goal whose `?` is at `span`, if one was taken
    /// (among the latest goals this elaborator printed).
    pub fn goal_snapshot(&self, span: Span) -> Option<std::rc::Rc<GoalSnapshot>> {
        (self.present.goal_snapshots.borrow().iter())
            .rev()
            .find(|(s, _)| *s == span)
            .map(|(_, snapshot)| snapshot.clone())
    }

    /// A context with `snapshot`'s variables bound in its order (a `let` of
    /// data as the `let`; one a proof can't name, hidden), its target there,
    /// and how each was bound.
    pub(crate) fn enter_snapshot<'e>(
        &'e self,
        snapshot: &GoalSnapshot,
        span: Span,
    ) -> crate::Result<(Ctx<'e>, Value, Vec<SnapBinder>)> {
        let g = &self.ev();
        let mut cx = Ctx::new(self, span);
        // What stands for each variable at the `?`, by its level there.
        let mut env: Vec<Value> = vec![Value::Sort(Sort::Prop); snapshot.level];
        let mut binders = Vec::new();
        for v in &snapshot.vars {
            let ty = stitchwort_core::value::eval(g, &env, &v.ty)?;
            let ty_term = cx.quote_or_written(&ty)?;
            match &v.value {
                Some(value) => {
                    let value = stitchwort_core::value::eval(g, &env, value)?;
                    let value = cx.quote_or_written(&value)?;
                    let name = v.writable.then_some(&*v.name);
                    cx.define(name, v.name.clone(), ty, ty_term.clone(), value.clone())?;
                    binders.push(SnapBinder::Let(v.name.clone(), ty_term, value));
                }
                None => {
                    if v.writable {
                        cx.bind(&v.name, ty);
                    } else {
                        cx.bind_hidden(v.name.clone(), ty);
                    }
                    binders.push(SnapBinder::Lam(v.name.clone(), ty_term));
                }
            }
            env[v.level] = cx.env.last().expect("just bound").clone();
        }
        let target = stitchwort_core::value::eval(g, &env, &snapshot.target)?;
        Ok((cx, target, binders))
    }
}

/// How [`Elaborator::enter_snapshot`] bound a variable, for the closed term
/// the kernel checks.
pub(crate) enum SnapBinder {
    Lam(Name, Term),
    Let(Name, Term, Term),
}

/// `body`, of type `ty`, terms under `binders`, as one closed term:
/// `((x: A) => let y: B := v; body) : (x: A) → let y: B := v; ty`.
pub(crate) fn close_over(binders: &[SnapBinder], body: Term, ty: Term) -> Term {
    let (mut body, mut ty) = (body, ty);
    for b in binders.iter().rev() {
        match b {
            SnapBinder::Lam(name, a) => {
                body = Term::Lam(
                    name.clone(),
                    Icit::Explicit,
                    std::rc::Rc::new(body),
                    ProofMark::Unknown,
                );
                ty = Term::Pi(
                    name.clone(),
                    Icit::Explicit,
                    std::rc::Rc::new(a.clone()),
                    std::rc::Rc::new(ty),
                    ProofMark::Unknown,
                );
            }
            SnapBinder::Let(name, a, v) => {
                body = Term::let_(name.clone(), a.clone(), v.clone(), body);
                ty = Term::let_(name.clone(), a.clone(), v.clone(), ty);
            }
        }
    }
    Term::Ann(std::rc::Rc::new(body), std::rc::Rc::new(ty))
}

/// Gives each arm the `match` it is in: its number among the `match`'s
/// arms, and the `match`'s goal as the arm's goal before. `steps` are in
/// source order, so a `match` comes before its arms.
fn number_arms(steps: &mut [StepAt]) {
    let matches: Vec<(Vec<Span>, Option<String>)> = (steps.iter())
        .filter(|s| s.form == StepForm::Match)
        .map(|s| (s.parts.clone(), Some(s.after.clone())))
        .collect();
    for step in steps.iter_mut().filter(|s| s.form == StepForm::Arm) {
        for (parts, goal) in &matches {
            if let Some(i) = parts.iter().position(|p| p.start == step.head.start) {
                step.index = Some((i, parts.len()));
                if step.before.is_none() {
                    step.before = goal.clone();
                }
            }
        }
    }
}

/// The names a lemma gives a goal's `count` facts: `h`, `h2`, …, clear of the
/// goal's own names.
fn fact_names(hypotheses: &[Hypothesis], count: usize) -> Vec<String> {
    let mut n = 0;
    (0..count)
        .map(|_| {
            loop {
                n += 1;
                let name = if n == 1 {
                    "h".to_string()
                } else {
                    format!("h{n}")
                };
                if !hypotheses.iter().any(|h| h.name == name) {
                    break name;
                }
            }
        })
        .collect()
}

/// `ty` as it is written after a `:`: one that starts with a record update,
/// `{ p | gold = 3 } = p`, would read there as a block, so it goes in
/// brackets.
fn bracketed(ty: &str) -> String {
    match ty.starts_with('{') {
        true => format!("({ty})"),
        false => ty.to_string(),
    }
}

/// A lemma's text after its name: its hypotheses, then the facts (as more
/// hypotheses), then `result`, its type as it is written there,
/// ` (n: Nat): n + 0 = n := ?`.
fn lemma_rest(hypotheses: &[Hypothesis], facts: &[String], result: &str) -> String {
    let mut rest = String::new();
    for h in hypotheses {
        rest.push_str(&format!(" ({}: {})", h.name, bracketed(&h.ty)));
    }
    for (name, fact) in fact_names(hypotheses, facts.len()).iter().zip(facts) {
        rest.push_str(&format!(" ({name}: {fact})"));
    }
    rest.push_str(&format!(": {result} := ?"));
    rest
}

/// Whether `term` is a constructor application whose type can't be worked
/// out from the term itself: a parameter of its data type that none of the
/// constructor's fields mentions (`Err msg`'s success type, `[]`'s element
/// type), or a field typed by a parameter that is such a term. Written alone, it needs the type
/// from where it is used.
fn loose_ctor(g: &Ev, term: &Term) -> bool {
    match term {
        Term::Loc(_, t) => loose_ctor(g, t),
        Term::Ctor(d, c, args) => {
            let params = g.data(*d).params().len();
            let fields = &g.data(*d).ctors()[*c].fields;
            let mentioned = |j: usize| {
                fields.iter().enumerate().any(|(k, (_, ty))| {
                    ty.subterms().any(|(t, binders)| {
                        matches!(t, Term::Var(i)
                            if *i >= binders && i - binders == k + params - 1 - j)
                    })
                })
            };
            // A field of a fixed type (`MkText`'s `List Char`) gets its type
            // from the constructor; one typed by a parameter gives it.
            let typed_by_parameter = |k: usize| {
                fields[k]
                    .1
                    .subterms()
                    .any(|(t, binders)| matches!(t, Term::Var(i) if *i >= binders + k))
            };
            (0..params).any(|j| !mentioned(j))
                || (args.iter().enumerate()).any(|(k, a)| typed_by_parameter(k) && loose_ctor(g, a))
        }
        _ => false,
    }
}

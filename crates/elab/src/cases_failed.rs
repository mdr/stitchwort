//! The tries of a `cases` that failed after a long search, kept while their
//! declaration is checked, so that the same question isn't searched again
//! (SW-8137).
//!
//! A proof that fails is elaborated again in other ways: each enclosing
//! `match` once more without the partial unfold ([`crate::unfold_path`]), a
//! pattern `let` as projections and then as a `match`
//! ([`crate::patlet`]), the whole body with other rules for its unknowns
//! (`Elaborator::with_local_retries`). Each way checks every `cases` inside
//! again, and one that ran out of its 20 million steps took them all again:
//! inside seven `match`es, over thirty times.
//!
//! What those ways change can change what a `cases` is asked: its goal, or
//! the facts in scope. Then it is another question, and is searched. Where
//! they left both as they were, a `cases` with no `t` and no named values
//! has nothing else to differ in: it elaborates nothing the proof wrote.
//! So a try is known to fail only if everything its search reads is alike
//! ([`Question`]): the goal, the type and the value of every variable, by
//! their terms, the try's own kind, and whether the partial unfold is on.
//!
//! Not kept, so searched every time:
//! - a `cases … then t` and `cases x, y`: how `t` elaborates depends on the
//!   very rules the retries change;
//! - one inside another `cases`' `t`, whose cases are part of that search;
//! - a question that mentions an unknown not solved, which may be solved
//!   the next time, or a definition made since the declaration's check
//!   began: a retry makes its helpers afresh, under the same numbers;
//! - a try that failed in fewer than [`WORTH_KEEPING`] steps;
//! - any from a check in which a `match` took fields, once the body is checked
//!   without that ([`crate::cases_followed`]): a split takes them too;
//! - one that used up what an attempt at the body has for tries of its kind
//!   (`KnownArms::whole_left`): the next attempt has them afresh, and it may
//!   get further.

use std::rc::Rc;

use stitchwort_core::value::{eval, force, quote_folded_at_most, same_term};
use stitchwort_core::{Term, Value};
use stitchwort_syntax::{Diagnostic, Span};

use crate::auto::Marks;
use crate::cases::{Wants, Way};
use crate::check::{Ctx, Result};

/// The evaluation steps a failed try took for it to be kept: about 30 ms,
/// well above what reading the question back costs.
pub(crate) const WORTH_KEEPING: u64 = 1_000_000;

/// The most nodes a question kept has, all its terms together.
pub(crate) const QUESTION_NODES: u64 = 200_000;

/// How many levels deep a type with unknowns may be, for its question to be
/// kept: a literal list in one is as deep as it is long.
const RENAMED_DEEP: usize = 500;

/// The most nodes the type of an unknown value in a question has.
const UNKNOWN_NODES: u64 = 2_000;

/// The failed tries of the declaration being checked
/// (`state::Decl::failed_cases`).
#[derive(Default)]
pub(crate) struct FailedCases {
    tries: Vec<FailedTry>,
    /// How many definitions there were when the declaration's check began.
    pub(crate) defs: usize,
}

/// A try of one `cases` as written.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Asked {
    pub(crate) span: Span,
    /// Which of the tries `cases` makes.
    pub(crate) way: Way,
}

struct FailedTry {
    asked: Asked,
    unfold_path: (bool, bool),
    as_written: bool,
    /// It left something to try where nothing else is left
    /// ([`crate::further::Checks::allowed_alone`]): it may do better there.
    more_alone: bool,
    question: Question,
    found: Found,
}

/// What a failed try gave.
#[derive(Clone)]
pub(crate) struct Found {
    pub(crate) error: Diagnostic,
    /// What its messages marked the declaration with.
    pub(crate) marks: Marks,
    pub(crate) out_of_cases: bool,
    pub(crate) split_or: bool,
    /// The other tries worth making.
    pub(crate) wants: Wants,
    /// The steps it took of those the attempt at the body has for such tries
    /// ([`crate::known_arms::KnownArms::whole_left`]).
    pub(crate) whole: u64,
}

/// What a `cases` is asked: the goal, and each variable's type and value.
pub(crate) struct Question {
    /// Shared by the arms of `match`es that left the goal alone
    /// ([`Question::share_goal`]).
    goal: Rc<Term>,
    /// How many nodes all its terms have, and the goal alone.
    nodes: u64,
    goal_nodes: u64,
    variables: Vec<Variable>,
    /// The unknowns in them, by the number they have there, if it may have any
    /// ([`open_question_of`]).
    unknowns: Vec<Unknown>,
}

struct Variable {
    /// Its name, if it can be referred to: `cases` reads only the facts
    /// that can.
    name: Option<String>,
    ty: Term,
    standing: Standing,
}

/// What a variable stands for.
enum Standing {
    /// Itself.
    Itself,
    /// A proof, whichever one: a goal or a type that computes with it has
    /// it computed already.
    Proof,
    Value(Term),
}

impl Question {
    pub(crate) fn nodes(&self) -> u64 {
        self.nodes
    }

    /// How many nodes the goal alone has.
    pub(crate) fn goal_nodes(&self) -> u64 {
        self.goal_nodes
    }

    /// The unknowns in it ([`open_question_of`]).
    pub(crate) fn unknowns(&self) -> impl Iterator<Item = usize> {
        self.unknowns.iter().map(|unknown| unknown.at)
    }

    /// Compares `unknowns` in it from now on, which are its own and then others
    /// that what is beside it mentions; `None` if one can't be compared.
    pub(crate) fn has_also(&mut self, cx: &Ctx, unknowns: &[usize]) -> Option<()> {
        if unknowns.len() > self.unknowns.len() {
            self.unknowns = Unknown::read_all(cx, unknowns)?;
        }
        Some(())
    }

    /// Where the goal is kept.
    pub(crate) fn goal(&self) -> *const Term {
        Rc::as_ptr(&self.goal)
    }

    /// Takes `other`'s copy of the goal, if it is the same. Whether it did.
    pub(crate) fn share_goal(&mut self, other: &Question) -> bool {
        let same = self.same_goal(other);
        if same {
            self.goal = other.goal.clone();
        }
        same
    }

    pub(crate) fn same(&self, other: &Question) -> bool {
        self.same_variables(other) && self.same_goal(other)
    }

    pub(crate) fn same_goal(&self, other: &Question) -> bool {
        Rc::ptr_eq(&self.goal, &other.goal) || same_term(&self.goal, &other.goal)
    }

    /// Whether the variables are the same, and the unknowns in it all.
    pub(crate) fn same_variables(&self, other: &Question) -> bool {
        self.variables.len() == other.variables.len()
            && self.unknowns.len() == other.unknowns.len()
            && (self.unknowns.iter().zip(&other.unknowns)).all(|(a, b)| a.same(b))
            && (self.variables.iter().zip(&other.variables)).all(|(a, b)| {
                a.name == b.name
                    && same_term(&a.ty, &b.ty)
                    && match (&a.standing, &b.standing) {
                        (Standing::Itself, Standing::Itself)
                        | (Standing::Proof, Standing::Proof) => true,
                        (Standing::Value(a), Standing::Value(b)) => same_term(a, b),
                        _ => false,
                    }
            })
    }
}

impl FailedCases {
    pub(crate) fn is_empty(&self) -> bool {
        self.tries.is_empty() && self.defs == 0
    }

    /// A declaration's check begins, with `defs` definitions made before.
    pub(crate) fn begin(&mut self, defs: usize) {
        self.tries.clear();
        self.defs = defs;
    }

    /// The next check of the body isn't to go by these tries.
    pub(crate) fn forget_tries(&mut self) {
        self.tries.clear();
    }
}

/// What the try `asked` of the goal gave when it was made before, with
/// everything it reads as it is now; `None` if it wasn't, or didn't fail.
pub(crate) fn known(cx: &Ctx, asked: Asked, goal: &Value) -> Option<Found> {
    let here = |t: &FailedTry| {
        t.asked == asked
            && t.unfold_path == crate::unfold_path::searches()
            && t.as_written == cx.parts_as_written
            && !(t.more_alone && cx.e.decl.further.alone())
            && t.question.variables.len() == cx.level()
    };
    if !cx.e.decl.failed_cases.borrow().tries.iter().any(here) {
        return None;
    }
    let question = question(cx, goal)?;
    let kept = cx.e.decl.failed_cases.borrow();
    let found = (kept.tries.iter()).find(|t| here(t) && t.question.same(&question));
    found.map(|t| t.found.clone())
}

/// Keeps what the try `asked` of the goal gave, where that can be told from
/// another question. The context is as the try found it, and `lines` how many
/// lines the declaration had then ([`crate::case_path::CaseLines`]).
/// `more_alone` is [`FailedTry::more_alone`].
pub(crate) fn keep(
    cx: &Ctx,
    asked: Asked,
    goal: &Value,
    found: Found,
    lines: usize,
    more_alone: bool,
) {
    if let Some(question) = question(cx, goal) {
        let defs = cx.e.decl.failed_cases.borrow().defs;
        (cx.e.decl.case_lines.borrow_mut()).keep(lines, defs);
        cx.e.decl.failed_cases.borrow_mut().tries.push(FailedTry {
            asked,
            unfold_path: crate::unfold_path::searches(),
            as_written: cx.parts_as_written,
            more_alone,
            question,
            found,
        });
    }
}

/// Whether `term` says the same the next time: it mentions no unknown, and
/// no definition numbered `defs` or up; and how many nodes were looked at.
pub(crate) fn lasts(term: &Term, defs: usize) -> (bool, u64) {
    let mut nodes = 0;
    let lasts = term.subterms().all(|(t, _)| {
        nodes += 1;
        !matches!(t, Term::Meta(_)) && !matches!(t, Term::Def(id) if id.0 >= defs)
    });
    (lasts, nodes)
}

/// The goal and the context read back; `None` where they mention what may
/// be something else the next time (the module's list), or are too large or
/// too costly to read ([`aside`]).
pub(crate) fn question(cx: &Ctx, goal: &Value) -> Option<Question> {
    question_of(cx, goal, QUESTION_NODES)
}

/// [`question`], of at most `most` nodes.
pub(crate) fn question_of(cx: &Ctx, goal: &Value, most: u64) -> Option<Question> {
    question_with(cx, goal, most, false).map(|(question, _)| question)
}

/// [`question_of`], which may have unknowns in it: two such questions are the
/// same if they differ only in which unknowns these are, and a check then goes
/// the same way for both. So all that is recorded of an unknown by its number is
/// compared ([`Unknown`]), or has to be nothing.
pub(crate) fn open_question_of(cx: &Ctx, goal: &Value, most: u64) -> Option<Question> {
    let (mut question, unknowns) = question_with(cx, goal, most, true)?;
    question.unknowns = Unknown::read_all(cx, &unknowns)?;
    Some(question)
}

/// An unknown in a question.
struct Unknown {
    /// Its number, which isn't compared.
    at: usize,
    /// How many of the others are older: of two, the newer is solved.
    older: usize,
    kind: UnknownKind,
    /// What is noted of it as a row ([`crate::effects::noted_of_row`]).
    noted: String,
}

enum UnknownKind {
    Type,
    Row,
    Divergence,
    /// Of any other type, as the program an argument written `_` stands for
    /// (SW-9341).
    Value(Box<OfType>),
    /// What a `match` gives whose helper isn't lifted yet.
    Match(Box<ToLift>),
}

impl UnknownKind {
    fn same(&self, other: &UnknownKind) -> bool {
        match (self, other) {
            (UnknownKind::Type, UnknownKind::Type)
            | (UnknownKind::Row, UnknownKind::Row)
            | (UnknownKind::Divergence, UnknownKind::Divergence) => true,
            (UnknownKind::Value(a), UnknownKind::Value(b)) => a.same(b),
            (UnknownKind::Match(a), UnknownKind::Match(b)) => a.same(b),
            _ => false,
        }
    }
}

/// What is known of an unknown value: its type, and the variables it may be
/// made of.
struct OfType {
    /// [`Meta::ty`](crate::state::Meta::ty), with the unknowns in it numbered as
    /// in the question ([`renamed`]).
    ty: Term,
    applied: usize,
    depth: usize,
    scope: Option<Rc<[usize]>>,
    ignorable: Option<Rc<[bool]>>,
    /// What a message may say of it: where it was made, and the parameter of
    /// which call it stands for.
    made: Span,
    named: [Option<Rc<str>>; 2],
    callee: Option<stitchwort_core::DefId>,
    context: Option<usize>,
    /// Whether it is a `_`, and one for a proof.
    written: [bool; 2],
}

/// A `match` still to be lifted ([`crate::lift::Draft`]), which a frozen unknown
/// stands for: one written, or one that a `cases` made to show what is equal in
/// two equal lists. Unification never solves that, so it is equal only to
/// itself, as any other unknown is numbered; and while the body is checked only
/// these are read of what it stands for, by [`crate::lift::uses_innermost`] and
/// by what asks whether there is such a `match`. One that gives a proposition is
/// decided by its arms, in their context ([`crate::decide_match`]), so only one
/// that gives data or a proof is compared.
struct ToLift {
    made: Span,
    /// How many variables its context has, and how many of those the call is
    /// given.
    variables: [usize; 2],
    /// What it passes for the others, its body and its goal, with their unknowns
    /// numbered as in the question.
    terms: Vec<Term>,
    in_body: bool,
}

impl ToLift {
    /// What `at` stands for; `None` if that gives neither data nor a proof, or if
    /// more is known of it than is compared.
    fn read(cx: &Ctx, at: usize, all: &mut Vec<usize>) -> Option<ToLift> {
        let drafts = cx.e.attempt.drafts.borrow();
        let not_compared = |why: &str| {
            crate::retries::note_unknown(cx, at, why);
            None
        };
        let Some(draft) = drafts.iter().find(|draft| draft.meta == at) else {
            return not_compared("it is frozen, and no helper is to be lifted for it");
        };
        let plain = draft.local.is_none()
            && draft.update.is_none()
            && draft.unfolding.is_none()
            && !draft.motive_later
            && !draft.proof
            && !draft.decision;
        if !plain {
            return not_compared("it stands for a helper that isn't only a `match`");
        }
        let inside = draft.env.len();
        let terms = aside(cx, || {
            let goal = force(&cx.g(), eval(&cx.g(), &draft.env, &draft.goal)?)?;
            if !matches!(goal, Value::Eq(..) | Value::Data(..)) {
                return Ok(None);
            }
            let passed = draft.extra.iter().map(|term| (term, draft.base));
            let mut left = UNKNOWN_NODES as usize;
            let mut terms = Vec::with_capacity(draft.extra.len() + 2);
            for (term, level) in passed.chain([(&draft.body, inside), (&draft.goal, inside)]) {
                let term = cx.e.zonk_keeping(term, level, &|_| true)?;
                let nodes = term.subterms().take(left + 1).count();
                let Some(still) = left.checked_sub(nodes) else {
                    return Ok(None);
                };
                left = still;
                terms.push(term);
            }
            Ok(Some(terms))
        });
        let Some(terms) = terms else {
            return not_compared("it stands for a `match` of no data and no proof, or a large one");
        };
        let defs = cx.e.decl.failed_cases.borrow().defs;
        if terms.iter().any(|term| made_since(term, defs)) {
            return not_compared("the `match` it stands for names a definition made since");
        }
        let terms: Option<_> = (terms.iter())
            .map(|term| renamed(term, all, RENAMED_DEEP))
            .collect();
        let Some(terms) = terms else {
            return not_compared("the `match` it stands for has an unknown in a case tree");
        };
        Some(ToLift {
            made: draft.span,
            variables: [inside, draft.base],
            terms,
            in_body: draft.in_body,
        })
    }

    fn same(&self, other: &ToLift) -> bool {
        (self.made, self.variables, self.in_body) == (other.made, other.variables, other.in_body)
            && self.terms.len() == other.terms.len()
            && (self.terms.iter().zip(&other.terms)).all(|(a, b)| same_term(a, b))
    }
}

impl OfType {
    /// `None` if its type isn't known, or has to be something else the next
    /// time, or if it is a dictionary, which a search may find. The unknowns in
    /// its type are numbered in `all`, to which new ones are added.
    fn read(
        cx: &Ctx,
        at: usize,
        meta: &crate::state::Meta,
        all: &mut Vec<usize>,
    ) -> Option<OfType> {
        let attempt = &cx.e.attempt;
        let not_compared = |why: &str| {
            crate::retries::note_unknown(cx, at, why);
            None
        };
        if meta.pruned_proposition.is_some() {
            return not_compared("it is a proposition that pruning made");
        }
        if meta.subject.is_some() {
            return not_compared("a value was checked against it");
        }
        if attempt.operator_dictionaries.borrow().contains_key(&at)
            || attempt.local_dictionaries.borrow().contains_key(&at)
        {
            return not_compared("it is a dictionary");
        }
        let Some((ty, applied)) = meta.ty.as_ref() else {
            return not_compared("its type isn't known");
        };
        let Some(depth) = meta.ty_depth else {
            return not_compared("the context of its type isn't known");
        };
        let Some(ty) = aside(cx, || {
            Ok(quote_folded_at_most(&cx.g(), depth, ty, UNKNOWN_NODES)?)
        }) else {
            return not_compared("its type is too large");
        };
        let defs = cx.e.decl.failed_cases.borrow().defs;
        if made_since(&ty, defs) {
            return not_compared("its type names a definition made since");
        }
        let Some(ty) = renamed(&ty, all, RENAMED_DEEP) else {
            return not_compared("its type has an unknown in a case tree, or is too deep");
        };
        Some(OfType {
            ty,
            applied: *applied,
            depth,
            scope: meta.scope.clone(),
            ignorable: meta.ignorable.clone(),
            made: meta.span,
            named: [meta.origin.clone(), meta.param.clone()],
            callee: meta.callee,
            context: meta.context,
            written: [
                attempt.written_holes.borrow().contains(&at),
                attempt.proof_holes.borrow().contains(&at),
            ],
        })
    }

    fn same(&self, other: &OfType) -> bool {
        (
            self.applied,
            self.depth,
            self.made,
            self.callee,
            self.context,
        ) == (
            other.applied,
            other.depth,
            other.made,
            other.callee,
            other.context,
        ) && self.scope == other.scope
            && self.ignorable == other.ignorable
            && self.named == other.named
            && self.written == other.written
            && same_term(&self.ty, &other.ty)
    }
}

impl Unknown {
    /// All of `unknowns`; `None` if one can't be compared.
    fn read_all(cx: &Ctx, unknowns: &[usize]) -> Option<Vec<Unknown>> {
        // Those in their types join them as they are found.
        let mut all = unknowns.to_vec();
        let mut read = Vec::with_capacity(all.len());
        while let Some(&at) = all.get(read.len()) {
            read.push(Unknown::read(cx, at, &mut all)?);
        }
        // Where a look at an unknown is noted, a check not made notes none.
        if let Some(&first) = all.first()
            && cx.metas().is_watching()
        {
            crate::retries::note_unknown(cx, first, "looks at unknowns are noted");
            return None;
        }
        for unknown in &mut read {
            unknown.older = all.iter().filter(|other| **other < unknown.at).count();
        }
        Some(read)
    }

    /// The unknown `at`, one of `all`, to which those in its type are added;
    /// `None` if more is known of it than is compared. [`Unknown::older`] is
    /// told once they are all there.
    fn read(cx: &Ctx, at: usize, all: &mut Vec<usize>) -> Option<Unknown> {
        use stitchwort_core::registry::Builtin;
        let store = cx.metas();
        let metas = store.metas.borrow();
        let meta = metas.get(at)?;
        let registry = cx.g().env.registry();
        let to_lift = meta.ty.is_none() && store.meta_frozen(at);
        let kind = match &meta.ty {
            None if to_lift => UnknownKind::Match(Box::new(ToLift::read(cx, at, all)?)),
            Some((Value::Sort(stitchwort_core::Sort::Type(0)), _)) => UnknownKind::Type,
            Some((Value::Data(d, _), _)) if registry.is_data(Builtin::Row, *d) => UnknownKind::Row,
            Some((Value::Data(d, _), _)) if registry.is_data(Builtin::Divergence, *d) => {
                UnknownKind::Divergence
            }
            _ => UnknownKind::Value(Box::new(OfType::read(cx, at, meta, all)?)),
        };
        let attempt = &cx.e.attempt;
        let value = matches!(kind, UnknownKind::Value(_) | UnknownKind::Match(_));
        let row = matches!(kind, UnknownKind::Row | UnknownKind::Divergence);
        let more = if meta.solution.is_some() {
            Some("it is solved")
        } else if !meta.fallbacks.is_empty() {
            Some("it has values to fall back on")
        } else if meta.instance.is_some() {
            Some("it is an instance")
        } else if to_lift && meta.subject.is_some() {
            Some("a value was checked against it")
        } else if !to_lift && store.meta_frozen(at) {
            Some("it stands for a helper to be lifted whose type is known")
        } else if attempt.parameter_metas.borrow().contains_key(&at) {
            Some("it is a parameter's type")
        } else if attempt.local_metas.borrow().contains_key(&at) {
            Some("it is a local definition's")
        } else if !value
            && (attempt.proof_holes.borrow().contains(&at)
                || attempt.written_holes.borrow().contains(&at))
        {
            Some("it is a type or a row written `_`")
        } else if row && !crate::rows::only_a_parameter(cx.e, at) {
            Some("it is a row that isn't only a parameter")
        } else {
            None
        };
        if let Some(why) = more {
            crate::retries::note_unknown(cx, at, why);
        }
        more.is_none().then(|| Unknown {
            at,
            older: 0,
            kind,
            noted: crate::effects::noted_of_row(cx.e, at),
        })
    }

    fn same(&self, other: &Unknown) -> bool {
        self.older == other.older && self.kind.same(&other.kind) && self.noted == other.noted
    }
}

/// `term` with its unknowns numbered by where they first are in `unknowns`, to
/// which new ones are added. `None` if there is one inside a case tree, or if
/// `term` is more than `deep` levels deep.
// Depth: at most `deep` calls.
fn renamed(term: &Term, unknowns: &mut Vec<usize>, deep: usize) -> Option<Term> {
    let deep = deep.checked_sub(1)?;
    let mut go = |t: &Rc<Term>| renamed(t, unknowns, deep).map(Rc::new);
    Some(match term {
        Term::Meta(m) => {
            let at = unknowns.iter().position(|known| known == m);
            Term::Meta(at.unwrap_or_else(|| {
                unknowns.push(*m);
                unknowns.len() - 1
            }))
        }
        Term::Data(d, args) => Term::Data(*d, args.iter().map(go).collect::<Option<_>>()?),
        Term::Pi(x, i, a, b, mark) => Term::Pi(x.clone(), *i, go(a)?, go(b)?, *mark),
        Term::Lam(x, i, b, mark) => Term::Lam(x.clone(), *i, go(b)?, *mark),
        Term::App(f, a, i) => Term::App(go(f)?, go(a)?, *i),
        Term::Eq(of, a, b) => {
            let of = match of {
                Some(of) => Some(go(of)?),
                None => None,
            };
            Term::Eq(of, go(a)?, go(b)?)
        }
        Term::Ctor(d, c, args) => Term::Ctor(*d, *c, args.iter().map(go).collect::<Option<_>>()?),
        Term::Proj(d, i, of) => Term::Proj(*d, *i, go(of)?),
        Term::Ann(a, of) => Term::Ann(go(a)?, go(of)?),
        Term::J(motive, base, proof, mark) => Term::J(go(motive)?, go(base)?, go(proof)?, *mark),
        Term::Let(x, of, value, b, erased, mark) => {
            Term::Let(x.clone(), go(of)?, go(value)?, go(b)?, *erased, *mark)
        }
        Term::Quot(form, args, erased, mark) => {
            let args = args.iter().map(go).collect::<Option<_>>()?;
            Term::Quot(*form, args, *erased, *mark)
        }
        Term::Loc(at, of) => Term::Loc(*at, go(of)?),
        other if !other.subterms().any(|(t, _)| matches!(t, Term::Meta(_))) => other.clone(),
        _ => return None,
    })
}

/// [`renamed`], of a term beside a question whose unknowns are the first of
/// `unknowns` ([`Question::has_also`]).
pub(crate) fn numbered(term: &Term, unknowns: &mut Vec<usize>) -> Option<Term> {
    renamed(term, unknowns, RENAMED_DEEP)
}

/// Whether `term` mentions a definition numbered `defs` or up.
pub(crate) fn made_since(term: &Term, defs: usize) -> bool {
    (term.subterms()).any(|(t, _)| matches!(t, Term::Def(id) if id.0 >= defs))
}

/// [`question_of`], with its unknowns in the order of [`renamed`] if it may be
/// `open`.
fn question_with(cx: &Ctx, goal: &Value, most: u64, open: bool) -> Option<(Question, Vec<usize>)> {
    let g = cx.g();
    let mut unknowns = Vec::new();
    let question = aside(cx, || {
        let mut left = most;
        let mut read_so_far = 0;
        let defs = cx.e.decl.failed_cases.borrow().defs;
        let mut read = |value: &Value| -> Result<Option<Term>> {
            let Some(term) = quote_folded_at_most(&g, cx.level(), value, left)? else {
                return Ok(None);
            };
            let (closed, nodes) = lasts(&term, defs);
            left = left.saturating_sub(nodes);
            read_so_far += nodes;
            Ok(match closed {
                true => Some(term),
                false if !open || made_since(&term, defs) => None,
                false => renamed(&term, &mut unknowns, RENAMED_DEEP),
            })
        };
        let Some(goal) = read(goal)? else {
            return Ok(None);
        };
        let goal_nodes = goal.subterms().count() as u64;
        let mut variables = Vec::with_capacity(cx.level());
        for l in 0..cx.level() {
            let Some(ty) = read(&cx.types[l])? else {
                return Ok(None);
            };
            let standing = if crate::matching::is_var(&cx.env[l], l) {
                Standing::Itself
            } else if crate::patlet::proposition(cx, &cx.types[l])? {
                Standing::Proof
            } else {
                match read(&cx.env[l])? {
                    Some(value) => Standing::Value(value),
                    None => return Ok(None),
                }
            };
            variables.push(Variable {
                name: cx.name_of_level(l).map(|n| n.to_string()),
                ty,
                standing,
            });
        }
        Ok(Some(Question {
            goal: Rc::new(goal),
            nodes: read_so_far,
            goal_nodes,
            variables,
            unknowns: Vec::new(),
        }))
    })?;
    Some((question, unknowns))
}

/// [`aside`] with at most `steps` steps.
pub(crate) fn aside_within<T>(
    cx: &Ctx,
    steps: u64,
    read: impl FnOnce() -> Result<Option<T>>,
) -> Option<T> {
    let budget = &cx.g().machine.budget;
    let mut steps = steps;
    crate::known_arms::uncounted_note(cx.e, || {
        aside(cx, || Ok(budget.limited(&mut steps, read)?.flatten()))
    })
}

/// `read`, on the side: running out of anything in it is only a question not
/// kept, and its steps don't count towards the declaration's limit.
pub(crate) fn aside<T>(cx: &Ctx, read: impl FnOnce() -> Result<Option<T>>) -> Option<T> {
    let g = cx.g();
    let budget = &g.machine.budget;
    match budget.aside(budget.limits(), || crate::check::within_read_work(&g, read)) {
        Ok(read) => read.flatten(),
        Err(e) => {
            crate::trace::error_dropped(&e, "read on the side");
            crate::undo::recovered(cx);
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Elaborator;
    use crate::cases_followed::Ways;

    /// A split of a `cases` can take fields too, so a try that failed in a
    /// check where a `match` took some says nothing of the check without them.
    /// One from a check started over for an early look alone is still known
    /// (SW-8915).
    #[test]
    fn a_failed_try_is_forgotten_with_the_fields_a_check_took() {
        let known_after = |note: fn(&Elaborator)| {
            let mut e = Elaborator::test_elaborator();
            let mut sources = stitchwort_syntax::SourceMap::new();
            let span = Span::point(sources.add("test", ""), 0);
            let asked = Asked {
                span,
                way: Way::usual(),
            };
            let goal = Value::Sort(stitchwort_core::Sort::Type(0));
            let error = Diagnostic::error("E-TYPE-MISMATCH", "");
            let start = e.kernel.mark();
            let before = e.before_body(Ways::all_if(true));
            let found = Found {
                error: error.clone(),
                marks: Marks::default(),
                out_of_cases: false,
                split_or: false,
                wants: Wants::default(),
                whole: 0,
            };
            keep(&Ctx::new(&e, span), asked, &goal, found, 0, false);
            assert!(known(&Ctx::new(&e, span), asked, &goal).is_some());
            note(&e);
            assert!(e.starts_over(&error, &before, start));
            known(&Ctx::new(&e, span), asked, &goal).is_some()
        };
        assert!(!known_after(|e| e.decl.cases_followed.note_fields()));
        assert!(known_after(|e| e.decl.cases_followed.note_look()));
    }
}

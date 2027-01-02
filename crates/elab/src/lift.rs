//! Lifting: turning a piece of a definition into a generated top-level
//! definition, a *helper* (docs/proposals/syntax-conveniences.md §2).
//!
//! A helper (a lifted `match`, or a local definition) is elaborated where
//! it's written, in the owner's context, and recorded as a [`Draft`].
//! Where it's used, the owner's term has a frozen metavariable
//! (`MetaStore::meta_frozen`) applied to the variables in scope: unification
//! treats it as rigid, so nothing is learnt from it before the helper
//! exists. Once the owner's body (or signature) is elaborated, the drafts
//! are *resolved* together ([`Elaborator::lift`]):
//!
//! 1. solved metavariables are substituted in, and variables a case split
//!    has replaced by a constructor are replaced by it;
//! 2. the captures are computed, for all the drafts at once: the variables
//!    each helper uses, closed under "the variables their types mention"
//!    and "the captures of the helpers it calls" (§2.1, rules 1 to 3). A
//!    call of another draft is its frozen metavariable applied to the
//!    variables in scope, of which only those that helper captures count:
//!    a fixed point, since helpers may call each other;
//! 3. the captures are ordered by their types' dependencies, keeping
//!    context order where possible, and the helper's type is the telescope
//!    of them followed by the result type;
//! 4. the drafts are split into strongly connected components by which
//!    others they call, and each component, after those it calls, is
//!    declared (its frozen metavariables solved with the calls
//!    `owner.go c₁ … cₖ`, every capture passed explicitly), then admitted
//!    on its own if it refers to nothing pending, or else joins the owner's
//!    group, admitted with it (§2.2).

use std::collections::BTreeSet;
use std::rc::Rc;
use stitchwort_core::ProofMark;

use crate::check::quote_folded;
use crate::kernel;
use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::globals::{State, UpdateShown};
use stitchwort_core::registry::Builtin;
use stitchwort_core::term::{Branch, NumArm};
use stitchwort_core::value::{ELIDED, Head, eval, force};
use stitchwort_core::{DefId, Ev, Icit, Name, Sort, Term, Value};
use stitchwort_syntax::{CasesFailure, Diagnostic, Kind, Span};

use crate::Elaborator;
use crate::check::{Ctx, LetDef, Result};

/// Where a variable comes in the order captures are taken: its place in
/// `order`, and variables not listed come after, by level.
pub(crate) fn rank(order: &[usize], level: usize) -> usize {
    order
        .iter()
        .position(|&l| l == level)
        .unwrap_or(order.len() + level)
}

/// A helper elaborated in its owner's context, not yet a definition.
pub(crate) struct Draft {
    /// The frozen metavariable standing for the call.
    pub meta: usize,
    /// The `match`, for error messages. For a local definition it is only
    /// the signature; [`LocalDraft::whole`] is the whole definition.
    pub span: Span,
    /// The context the helper's body was elaborated in. Its first `base`
    /// variables are the context the `match` is in; any after them were
    /// added by the `match` itself (a generalised scrutinee and the like).
    pub env: Vec<Value>,
    pub types: Vec<Value>,
    pub names: Vec<Name>,
    pub base: usize,
    /// For each variable at level `base + i`, what the call passes for it: a
    /// term in the first `base` variables.
    pub extra: Vec<Term>,
    /// The body (a case tree, or for a local definition, its lambdas around
    /// one) and its type, in the whole context.
    pub body: Term,
    pub goal: Term,
    /// How each variable of the context was bound (`Ctx::kinds`): a local
    /// definition's captures keep their kind (§2.1).
    pub kinds: Vec<Icit>,
    /// Which variables of the context are `let`s, with their types and
    /// values (`Ctx::lets`): the helper re-creates those it uses, and a
    /// `match`'s helper also takes those it can as parameters, for the
    /// runtimes to use instead ([`Elaborator::run_body`]).
    pub lets: Vec<Option<Rc<LetDef>>>,
    /// The order the captures are taken in, from where it was written
    /// (`Ctx::order`).
    pub order: Vec<usize>,
    /// For a local definition, what it is; `None` for a `match`.
    pub local: Option<LocalDraft>,
    /// Whether it is a `match` of the owner's own body, elaborated while no
    /// local definition was: one that may be admitted early on its own
    /// (`Elaborator::preadmit`).
    pub in_body: bool,
    /// For the `match` of a record update, what it updates, so a call of
    /// the helper is shown as the update.
    pub update: Option<UpdateDraft>,
    /// For a generalised `match` whose motive check met an unknown that
    /// only its alternatives could solve (an inferred `match`'s type): the
    /// check, made when it is lifted, once they have
    /// (`matching::check_motive_when_lifted`).
    pub motive_later: bool,
    /// For a `match`: the levels its scrutinees are matched at, in the
    /// scrutinees' order, and for each its equation's (`match h: e`), if
    /// named; recorded by the helper's parameter positions once it is
    /// lifted ([`MatchColumns`]).
    pub columns: Option<(Vec<usize>, Vec<Option<usize>>)>,
    /// For a closed computation through sealed definitions, outside their
    /// abstract types' homes (`abstract_types.rs`, §6a rule 3): those it
    /// reaches. The helper, a proof by `byComputing`, is opaque and unfolds
    /// them.
    pub unfolding: Option<Rc<[DefId]>>,
    /// A proof written inside a computing definition, lifted to a sealed
    /// theorem of its own (`owner.%proof1`), so the owner's term mentions
    /// it by its statement alone (docs/proposals/importer-needs.md §3.2).
    pub proof: bool,
    /// For a lifted proof: the variables in scope it captures whether it
    /// uses them or not ([`proof_captures`]), by level.
    pub in_scope: Vec<usize>,
    /// The decision of a `match` whose arms are propositions, drafted where
    /// the `match` is used as a test (`decide_match.rs`). Admitted early
    /// like a `match` of the body, it is kept apart
    /// ([`Preadmitted::decisions`]): nothing written stands where it is.
    pub decision: bool,
}

/// A lifted `match`'s helper's parameters that it matches, one for each
/// scrutinee in order, and each one's equation parameter (`match h: e`),
/// if named: what the equations read (SW-1074), not the parameters' names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct MatchColumns {
    pub cols: Vec<usize>,
    pub eqs: Vec<Option<usize>>,
}

/// A record update's `match` (`shared.rs`): the variable of the record
/// updated and of each field's new value, by level, in the order written.
pub(crate) struct UpdateDraft {
    pub base: usize,
    pub fields: Vec<(Name, usize)>,
}

/// A local definition being lifted (`local.rs`).
pub(crate) struct LocalDraft {
    /// `owner.go`.
    pub key: String,
    /// `go`, as written.
    pub name: String,
    pub theorem: bool,
    /// The whole definition, from `def` to its last arm: a `match` inside is
    /// numbered within it (`owner.go.%match1`).
    pub whole: Span,
    /// Written `@[tailrec]` (docs/proposals/tailrec.md).
    pub tailrec: bool,
    /// A local method, `T.f` (`PrintLabel::method`).
    pub method: bool,
}

/// What resolving a batch gives: the helpers to admit with the owner, and
/// what each draft became (`None` for a lifted proof left where it was
/// written, `Elaborator::inline_proof`).
pub(crate) type Batch = (Vec<(DefId, Term)>, Vec<Option<Resolved>>);

/// What [`uses`] and the search for the drafts a term calls read of it: the
/// variables it mentions, and what it passes to the drafts of its batch it
/// calls. [`Elaborator::captures`] asks this of every draft of a batch again
/// and again, and keeps it rather than the terms, which are large: a `match`
/// inside another is drafted once for each case that reaches it.
struct Mentions {
    /// The term's own first, then an entry for each argument of a call.
    parts: Vec<MentionedPart>,
    /// The drafts of the batch it mentions anywhere.
    drafts: BTreeSet<usize>,
}

#[derive(Default)]
struct MentionedPart {
    /// The levels of the free variables outside the calls below.
    free: BTreeSet<usize>,
    /// Each call of a draft of the batch: its frozen metavariable, and the
    /// entries of its arguments.
    calls: Vec<(usize, std::ops::Range<usize>)>,
}

impl Mentions {
    /// Of `term`, in a context of `depth` variables, where `in_batch` says
    /// which metavariables are drafts of the batch.
    fn of(term: &Term, depth: usize, in_batch: &dyn Fn(usize) -> bool) -> Mentions {
        let mut parts = vec![MentionedPart::default()];
        let mut drafts = BTreeSet::new();
        let mut stack = vec![(term, 0usize, 0usize)];
        while let Some((t, under, part)) = stack.pop() {
            if let Term::App(..) = t.strip_loc() {
                let (head, args) = t.spine();
                if let Term::Meta(m) = head
                    && in_batch(*m)
                {
                    drafts.insert(*m);
                    let first = parts.len();
                    for a in args {
                        stack.push((a, under, parts.len()));
                        parts.push(MentionedPart::default());
                    }
                    let args = first..parts.len();
                    parts[part].calls.push((*m, args));
                    continue;
                }
            }
            match t {
                Term::Var(ix) | Term::Case(ix, ..) | Term::NumCase(ix, ..) if *ix >= under => {
                    parts[part].free.insert(depth - 1 - (ix - under));
                }
                Term::Meta(m) if in_batch(*m) => {
                    drafts.insert(*m);
                }
                _ => {}
            }
            t.for_each_child(|c, u| stack.push((c, under + u, part)));
        }
        Mentions { parts, drafts }
    }

    /// What [`uses`] adds to `out` for the term.
    fn uses(
        &self,
        calls: &dyn Fn(usize) -> Option<(usize, BTreeSet<usize>)>,
        out: &mut BTreeSet<usize>,
    ) {
        let mut stack = vec![0];
        while let Some(part) = stack.pop() {
            let part = &self.parts[part];
            out.extend(&part.free);
            for (m, args) in &part.calls {
                let called = calls(*m);
                stack.extend(args.clone().enumerate().filter_map(|(p, arg)| {
                    let used =
                        (called.as_ref()).is_none_or(|(s, used)| p >= *s || used.contains(&p));
                    used.then_some(arg)
                }));
            }
        }
    }
}

/// What [`Elaborator::captures`] finds for each draft of a batch: its
/// captures in order, and the drafts it mentions.
type Captures = (Vec<Vec<usize>>, Vec<BTreeSet<usize>>);

/// The `let`s each draft's terms are folded back to when unrefined (see
/// [`Elaborator::around`]), by the draft's frozen metavariable: how long the
/// record of solutions was when they were computed (a solution since may
/// change them), how many of the draft's context's levels they cover, and
/// the foldable `let`s among those. Kept only within one lifting (each
/// starts afresh), since a metavariable's number is reused afterwards.
pub(crate) type Arounds = HashMap<usize, (usize, usize, Vec<crate::unify::Around>)>;

/// While one batch is resolved, the unrefined body or goal of a draft
/// ([`Elaborator::unrefine_before`]), by the draft's metavariable, which of
/// the two, the depth, whether `let`s stay variables and the `let` level
/// folded to; with the metavariable epoch and trail length it was made at, so
/// a solution made or taken back since discards it. Only a read-back that never asked
/// which unsolved metavariables to keep is stored, so it doesn't depend on
/// the `keep` of the call that made it. `lift` reads each draft back
/// several times (`captures`, `parts`, `proof_in_spine`), and a long
/// proof is large.
#[derive(Default)]
pub(crate) struct ReadBacks(HashMap<ReadBackKey, ReadBack>);

type ReadBackKey = (usize, bool, usize, bool, usize);

struct ReadBack {
    made: (u64, usize),
    term: Term,
    /// How many nodes `term` has.
    nodes: usize,
}

impl ReadBacks {
    /// How many nodes are kept for the other drafts than the one last read
    /// back: some 10 MB. A batch can have hundreds of large drafts, and all
    /// but a few are read back again only after a solution since.
    const NODES: usize = 100_000;

    fn get(&self, key: &ReadBackKey, now: (u64, usize)) -> Option<&Term> {
        let kept = self.0.get(key)?;
        (kept.made == now).then_some(&kept.term)
    }

    fn insert(&mut self, key: ReadBackKey, now: (u64, usize), term: Term) {
        let nodes = term.subterms().count();
        self.0.retain(|_, kept| kept.made == now);
        let others: usize = (self.0.iter())
            .filter(|(kept, _)| kept.0 != key.0)
            .map(|(_, kept)| kept.nodes)
            .sum();
        if others + nodes > Self::NODES {
            self.0.retain(|kept, _| kept.0 == key.0);
        }
        let made = now;
        self.0.insert(key, ReadBack { made, term, nodes });
    }
}

/// Which helpers a batch's `match`es may turn out to be
/// ([`Elaborator::reuse_helper`]).
#[derive(Clone, Copy)]
pub(crate) enum Reach<'t> {
    /// Only those the batch admits: a `decreasing` definition's step,
    /// whose own helpers are told apart from the calls it makes.
    Batch,
    /// Also those of the definitions the declaration refers to, and of
    /// those the term the batch was drafted in refers to, if at hand.
    Named(Option<&'t Term>),
}

/// The helpers a batch's `match`es may turn out to be
/// ([`Elaborator::reuse_helper`]).
struct Reusing<'t> {
    reach: Reach<'t>,
    /// The helpers of what the declaration refers to, found the first time
    /// one could be reused.
    found: Option<Vec<DefId>>,
    /// The helpers the batch has admitted so far.
    made: Vec<DefId>,
}

/// An argument of a helper's call, with its kind.
type Arg = (Term, Icit);

/// A helper's type, body, and its call's arguments.
type Parts = (Term, Term, Vec<Arg>);

/// A helper once resolved: its definition and captures (levels in the
/// draft's context, in order, with their kinds).
pub(crate) struct Resolved {
    pub id: DefId,
    pub captures: Vec<(usize, Icit, Name)>,
    /// Its key (`owner.go`, `owner.%match2`).
    pub key: String,
}

/// A helper's capture a catch-all arm marked ([`MarkRetries`]): its place
/// among the captures, and the numbers it is known not to be.
struct Marked {
    position: usize,
    numbers: Rc<[num_bigint::BigUint]>,
}

/// The first `n` binders of a type built as nested `Pi`s, and what is under
/// them.
fn peel_pis(ty: &Term, n: usize) -> (Vec<(Name, Icit, Rc<Term>)>, Term) {
    let mut binders = Vec::new();
    let mut t = ty;
    while binders.len() < n
        && let Term::Pi(x, icit, dom, cod, _) = t
    {
        binders.push((x.clone(), *icit, dom.clone()));
        t = cod;
    }
    (binders, t.clone())
}

/// The first `n` binders of a term built as nested lambdas, and what is
/// under them.
fn peel_lams(lam: &Term, n: usize) -> (Vec<(Name, Icit)>, Term) {
    let mut binders = Vec::new();
    let mut t = lam;
    while binders.len() < n
        && let Term::Lam(x, icit, body, _) = t
    {
        binders.push((x.clone(), *icit));
        t = body;
    }
    (binders, t.clone())
}

/// `term`, `depth` variables deep, with `wrap` applied under its leading
/// lambdas and source locations: to the root of its case tree.
fn under_lams(term: Term, depth: usize, wrap: &dyn Fn(Term, usize) -> Term) -> Term {
    enum Layer {
        Lam(Name, Icit, ProofMark),
        Loc(Span),
    }
    let mut layers = Vec::new();
    let mut t = term;
    let mut depth = depth;
    loop {
        let next = match &t {
            Term::Lam(x, icit, body, mark) => {
                layers.push(Layer::Lam(x.clone(), *icit, *mark));
                depth += 1;
                (**body).clone()
            }
            Term::Loc(span, inner) => {
                layers.push(Layer::Loc(*span));
                (**inner).clone()
            }
            _ => break,
        };
        t = next;
    }
    let mut t = wrap(t, depth);
    for layer in layers.into_iter().rev() {
        t = match layer {
            Layer::Lam(x, icit, mark) => Term::Lam(x, icit, Rc::new(t), mark),
            Layer::Loc(span) => Term::Loc(span, Rc::new(t)),
        };
    }
    t
}

/// What was admitted after an attempt at a declaration's body failed, for
/// the next attempts (`Elaborator::preadmit`): local definitions, by key,
/// and `match`es of the body itself (not inside a local definition), by
/// where they are, since a `match` has no name.
#[derive(Default)]
pub(crate) struct Preadmitted {
    pub locals: HashMap<String, Resolved>,
    pub matches: Vec<PreadmittedMatch>,
    /// The lifted proofs admitted early ([`Draft::proof`]), with the helpers
    /// that need them, or alone ([`crate::last_check`]). The next attempt
    /// calls one where it elaborates it again (in a `let`'s value, say:
    /// [`lift_proof`]); one in a `match` admitted is kept for its number.
    pub proofs: Vec<PreadmittedMatch>,
    /// The decisions of `match`es used as tests admitted early
    /// ([`Draft::decision`]), by where the test is: the next attempt, which
    /// meets the proposition as a call of the `match`'s helper, calls them
    /// (`decide_match.rs`).
    pub decisions: Vec<PreadmittedMatch>,
    /// The closed computations through sealed definitions admitted early
    /// ([`Draft::unfolding`]), by where the `byComputing` is: the next
    /// attempt, which elaborates it again, calls the helper whose type is
    /// its goal ([`admitted_sealed`]). One place may have several, for the
    /// goals it was elaborated at.
    pub sealed: Vec<PreadmittedMatch>,
    /// Where the local definitions admitted are, whole.
    pub local_spans: Vec<Span>,
    /// Whether the current attempt called a `match` admitted early before
    /// its goal's ability row, or the type of a number in it, was known, to
    /// compare them once it is.
    pub deferred: std::cell::Cell<bool>,
    /// Whether attempts draft such `match`es afresh instead: set once an
    /// attempt that called one failed and nothing more could be admitted,
    /// so that calling one never refuses what drafting afresh accepts.
    pub declining: bool,
    /// The `match`es of the last attempt that weren't admitted because the
    /// check left for their lifting ([`Draft::motive_later`]) met a lifted
    /// proof, which isn't declared yet.
    pub unstood: Vec<Span>,
    /// A computation through sealed definitions that the last attempt left,
    /// having nothing else to admit.
    pub sealed_left: Option<Span>,
    /// Whether such a computation is admitted alone: only once the body is
    /// refused without, where a `match` is on what it is in (SW-8962).
    pub sealed_alone: bool,
    /// Whether such proofs stand for themselves in those checks, as they do
    /// at the end of the body ([`Elaborator::motives_with_proofs`]). Only
    /// once the body is refused without (SW-8961).
    pub stand: bool,
    /// Whether the current attempt lifted helpers more than once
    /// ([`Elaborator::lift_seeing`]).
    pub lifted_again: std::cell::Cell<bool>,
    /// Whether attempts lift helpers only once: set where one that lifted
    /// again failed, so that lifting again never refuses what is accepted
    /// without.
    pub lifts_once: bool,
    /// What the declaration's attempts learnt about helpers that need a
    /// catch-all arm's marks ([`MarkRetries`]).
    pub marks: MarkRetries,
    /// Where the kernel's declarations were after the last helper kept for
    /// the next attempts, or before the first attempt: those since are a
    /// failed attempt's own (`Elaborator::forget_failed_attempt`).
    pub kept: Option<stitchwort_core::globals::KernelMark>,
}

/// Helpers the kernel refused while a variable they capture was marked by
/// a catch-all arm (`| 3 => … | _ => …`): the mark, which the helper's
/// plain parameter lacks, may be what the body needed
/// (docs/proposals/catch-all-facts-in-helpers.md, SW-7343;
/// docs/reviews/SW-7352-lifted-proof-marks.md). Each is done again on the
/// next attempt in a form that keeps the marks: a `match` or local
/// definition with the facts as parameters ([`Elaborator::with_facts`]), a
/// lifted proof left where it was written. Only after an attempt failed
/// and nothing else could be admitted (`Elaborator::local_retries`), so a
/// declaration that checks never gets here. Spans by where the draft is;
/// the sets only grow, so the attempts end.
#[derive(Default)]
pub(crate) struct MarkRetries {
    /// The `match`es and local definitions lifted with facts.
    pub facts_wanted: Vec<Span>,
    /// The lifted proofs kept in place.
    pub proofs_in_place: Vec<Span>,
    /// Refused so far, each with whether it is a lifted proof.
    pub refused: Vec<(Span, bool)>,
    /// The names of the helpers the attempts given up for these declared. The
    /// helpers themselves are forgotten; the next attempt still numbers its own
    /// past them ([`keys`]), which leaves gaps and does no harm.
    pub taken: HashSet<String>,
}

impl MarkRetries {
    pub(crate) fn is_clear(&self) -> bool {
        self.facts_wanted.is_empty()
            && self.proofs_in_place.is_empty()
            && self.refused.is_empty()
            && self.taken.is_empty()
    }

    /// Moves what was refused and isn't done differently yet into the
    /// sets; whether there was any.
    pub(crate) fn want_refused(&mut self) -> bool {
        let mut added = false;
        for (span, proof) in std::mem::take(&mut self.refused) {
            let set = if proof {
                &mut self.proofs_in_place
            } else {
                &mut self.facts_wanted
            };
            if !set.contains(&span) {
                set.push(span);
                added = true;
            }
        }
        added
    }
}

/// A `match` (or, if the last is `true`, a lifted proof) of a body lifted in
/// another batch, by its prefix and span, with its number if it has one
/// ([`keys`]).
pub(crate) type Numbered = (String, Span, Option<usize>, bool);

/// Something of a declaration's body admitted early, held by where it is
/// in the body: a `match` (in [`Preadmitted::matches`]), or, in the other
/// lists, a lifted proof, the decision of a `match` used as a test, or a
/// closed computation through sealed definitions.
pub(crate) struct PreadmittedMatch {
    /// The declaration's key, which the `match` is numbered under.
    pub owner: String,
    pub span: Span,
    /// Its number under `owner` (`owner.%match2`), kept by the `match`es
    /// numbered after it ([`keys`]).
    pub number: usize,
    pub resolved: Resolved,
}

impl Preadmitted {
    pub(crate) fn len(&self) -> usize {
        self.locals.len() + self.matches.len() + self.decisions.len()
    }

    /// Whether nothing is left in any field, as after [`Self::clear`]: the
    /// check that a declaration's state was reset. Not `len() == 0`, which
    /// leaves out what doesn't count as progress (`sealed`, `proofs`).
    pub(crate) fn is_clear(&self) -> bool {
        self.locals.is_empty()
            && self.matches.is_empty()
            && self.proofs.is_empty()
            && self.decisions.is_empty()
            && self.sealed.is_empty()
            && self.local_spans.is_empty()
            && !self.deferred.get()
            && !self.declining
            && self.unstood.is_empty()
            && self.sealed_left.is_none()
            && !self.sealed_alone
            && !self.stand
            && !self.lifted_again.get()
            && !self.lifts_once
            && self.marks.is_clear()
            && self.kept.is_none()
    }

    pub(crate) fn clear(&mut self) {
        self.locals.clear();
        self.matches.clear();
        self.proofs.clear();
        self.decisions.clear();
        self.sealed.clear();
        self.local_spans.clear();
        self.deferred.set(false);
        self.declining = false;
        self.unstood.clear();
        self.sealed_left = None;
        self.sealed_alone = false;
        self.stand = false;
        self.lifted_again.set(false);
        self.lifts_once = false;
        self.marks = MarkRetries::default();
        self.kept = None;
    }

    /// Whether the next attempt elaborates the code at `span` again: it
    /// isn't in what was admitted.
    pub(crate) fn elaborated_again(&self, span: Span) -> bool {
        !self.local_spans.iter().any(|&whole| within(whole, span))
            && !self.matches.iter().any(|m| within(m.span, span))
    }

    /// The `match` admitted early at `span` in `owner`'s body, if any.
    fn find(&self, owner: &str, span: Span) -> Option<&PreadmittedMatch> {
        self.matches
            .iter()
            .find(|m| m.span == span && m.owner == owner)
    }

    /// The spans of the `match`es and lifted proofs admitted early, with
    /// their prefixes and numbers, for [`keys`].
    pub(crate) fn numbered(&self) -> Vec<Numbered> {
        let entries = |list: &[PreadmittedMatch], proof: bool| -> Vec<Numbered> {
            list.iter()
                .map(|m| (m.owner.clone(), m.span, Some(m.number), proof))
                .collect()
        };
        let mut out = entries(&self.matches, false);
        out.extend(entries(&self.decisions, false));
        out.extend(entries(&self.sealed, false));
        out.extend(entries(&self.proofs, true));
        out
    }

    /// Whether the draft `d` of an attempt is one admitted early already: a
    /// `match` or lifted proof at its span, or for a decision
    /// ([`Draft::decision`]) or a computation through sealed definitions
    /// ([`Draft::unfolding`]), one of those there.
    pub(crate) fn holds(&self, d: &Draft) -> bool {
        let at = |list: &[PreadmittedMatch]| list.iter().any(|m| m.span == d.span);
        match (d.decision, d.unfolding.is_some()) {
            (true, _) => at(&self.decisions),
            (false, true) => at(&self.sealed),
            (false, false) => at(&self.matches) || at(&self.proofs),
        }
    }
}

/// Records a helper whose body `body` of type `goal` was elaborated in `cx`,
/// and gives the term standing for its call, in the context's first `base`
/// variables. `extra` says what's passed for the variables after those.
pub(crate) fn draft(
    cx: &Ctx,
    base: usize,
    extra: Vec<Term>,
    body: Term,
    goal: &Value,
    span: Span,
) -> Result<Term> {
    draft_with(cx, base, extra, body, goal, span, false, None)
}

/// [`draft`], for a `match` whose motive is checked when it is lifted if
/// `motive_later` ([`Draft::motive_later`]), recording its `columns`
/// ([`Draft::columns`]).
#[allow(clippy::too_many_arguments)]
pub(crate) fn draft_with(
    cx: &Ctx,
    base: usize,
    extra: Vec<Term>,
    body: Term,
    goal: &Value,
    span: Span,
    motive_later: bool,
    columns: Option<(Vec<usize>, Vec<Option<usize>>)>,
) -> Result<Term> {
    let _scope = stitchwort_core::open_counts::scope("lift draft");
    if let Some(call) = admitted_match(cx, base, &extra, goal, span)? {
        return Ok(call);
    }
    let goal = cx.quote_folded(goal)?;
    let meta = cx.metas().new_meta(span);
    cx.metas().freeze_meta(meta);
    let mut call = Term::Meta(meta);
    for level in spine(&cx.env[..base], &cx.lets) {
        call = Term::app(call, Term::Var(base - 1 - level));
    }
    cx.e.attempt.drafts.borrow_mut().push(Draft {
        meta,
        span,
        env: cx.env.clone(),
        types: cx.types.clone(),
        names: cx.names.clone(),
        base,
        extra,
        body,
        goal,
        kinds: cx.kinds.clone(),
        lets: cx.lets.clone(),
        order: cx.order.clone(),
        local: None,
        in_body: cx.e.decl.owner.borrow().len() == 1,
        update: None,
        motive_later,
        columns,
        unfolding: None,
        proof: false,
        in_scope: Vec::new(),
        decision: false,
    });
    Ok(call)
}

/// A helper proving the closed equation `goal` by `byComputing`, opaque and
/// unfolding `unfolding` (§6a rule 3, `abstract_types.rs`): its call, a
/// frozen metavariable until the owner's body is done, as for [`draft`].
pub(crate) fn draft_unfolding(cx: &Ctx, goal: &Value, unfolding: Rc<[DefId]>) -> Result<Term> {
    if let Some(call) = admitted_sealed(cx, goal)? {
        return Ok(call);
    }
    let goal = cx.quote_folded(goal)?;
    let meta = cx.metas().new_meta(cx.span);
    cx.metas().freeze_meta(meta);
    let base = cx.level();
    let mut call = Term::Meta(meta);
    for level in spine(&cx.env[..base], &cx.lets) {
        call = Term::app(call, Term::Var(base - 1 - level));
    }
    cx.e.attempt.drafts.borrow_mut().push(Draft {
        meta,
        span: cx.span,
        env: cx.env.clone(),
        types: cx.types.clone(),
        names: cx.names.clone(),
        base,
        extra: Vec::new(),
        body: Term::Refl,
        goal,
        kinds: cx.kinds.clone(),
        lets: cx.lets.clone(),
        order: cx.order.clone(),
        local: None,
        in_body: false,
        update: None,
        motive_later: false,
        columns: None,
        unfolding: Some(unfolding),
        proof: false,
        in_scope: Vec::new(),
        decision: false,
    });
    Ok(call)
}

/// `proof`, a proof of `goal` elaborated in `cx`, as the call of a sealed
/// theorem lifted from the definition whose body is being elaborated
/// ([`Draft::proof`]; docs/proposals/importer-needs.md §3.2), when it is
/// written in a computing definition's own body and isn't a bare variable.
/// Otherwise `proof` itself. The theorem is closed over the variables the
/// proof and its statement use, like any helper, and over every variable in
/// scope ([`proof_captures`]), so its statement doesn't depend on which of
/// them the proof happens to use. So the owner's term, its hash
/// and what an importer must load to read it see the statement only: by
/// rules F and I nothing that checks the owner can tell the call from the
/// proof, and a run erases both.
pub(crate) fn lift_proof(cx: &Ctx, proof: Term, goal: &Value) -> Result<Term> {
    // A proof lifted already (a tactic given as `[decreasing := …]`) is the
    // call of its own theorem.
    let lifted = |m: usize| {
        cx.e.attempt
            .drafts
            .borrow()
            .iter()
            .any(|d| d.proof && d.meta == m)
    };
    if matches!(proof.strip_loc(), Term::Var(_))
        || matches!(proof.strip_loc().spine().0, Term::Meta(m) if lifted(*m))
        || !lifts_proofs(cx)?
        // Inside a proof being lifted: the outer theorem holds it.
        || cx.e.decl.proof_depth.get() > 0
        || cx.mark_of_type(goal) != ProofMark::Proof
        // In a `match` admitted early, with its proofs (`Elaborator::preadmit`).
        || !cx.e.decl.preadmitted.borrow().elaborated_again(cx.span)
    {
        return Ok(proof);
    }
    // Admitted early for a helper that uses the `let` it is in, say.
    if let Some(call) = admitted_here(cx, goal, |p| &p.proofs)? {
        return Ok(call);
    }
    let quoted = cx.quote_folded(goal)?;
    let in_scope = proof_captures(cx)?;
    let meta = cx.metas().new_meta(cx.span);
    cx.metas().freeze_meta(meta);
    let base = cx.level();
    let spine = spine(&cx.env[..base], &cx.lets);
    cx.metas().set_meta_type(meta, goal.clone(), spine.len());
    let mut call = Term::Meta(meta);
    for level in spine {
        call = Term::app(call, Term::Var(base - 1 - level));
    }
    cx.e.attempt.drafts.borrow_mut().push(Draft {
        meta,
        span: cx.span,
        env: cx.env.clone(),
        types: cx.types.clone(),
        names: cx.names.clone(),
        base,
        extra: Vec::new(),
        body: proof,
        goal: quoted,
        kinds: cx.kinds.clone(),
        lets: cx.lets.clone(),
        order: cx.order.clone(),
        local: None,
        in_body: false,
        update: None,
        motive_later: false,
        columns: None,
        unfolding: None,
        proof: true,
        in_scope,
        decision: false,
    });
    Ok(call)
}

/// Runs `elaborate`, the elaboration of a proof of `goal` that
/// [`lift_proof`] is about to lift, so that the proofs `auto` finds and the
/// tactics inside it aren't lifted too: the outer theorem holds them, and a
/// theorem of their own would only add a declaration nothing else uses.
pub(crate) fn inside_proof<T>(
    cx: &mut Ctx,
    goal: &Value,
    elaborate: impl FnOnce(&mut Ctx) -> Result<T>,
) -> Result<T> {
    struct Leave<'a>(&'a std::cell::Cell<usize>);
    impl Drop for Leave<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get() - 1);
        }
    }
    let e = cx.e;
    let inside = lifts_proofs(cx)? && cx.mark_of_type(goal) == ProofMark::Proof;
    if !inside {
        return elaborate(cx);
    }
    e.decl.proof_depth.set(e.decl.proof_depth.get() + 1);
    let _leave = Leave(&e.decl.proof_depth);
    elaborate(cx)
}

/// `arg`, inserted for a parameter of type `dom` that the caller didn't
/// give: if the parameter is an `auto` one and `dom` a proposition (a
/// recursive call's `decreasing` proof, an index's bound), the proof
/// `auto` finds, lifted to a theorem of its own ([`lift_proof`]), so the
/// owner mentions it by its statement only. An implicit parameter's
/// argument, found by unification, stays as it is.
pub(crate) fn auto_proof_arg(cx: &Ctx, icit: Icit, arg: Term, dom: &Value) -> Result<Term> {
    match icit {
        Icit::Auto if !mentions_open_goal(cx, dom)? => {
            // One that is a variable is left in place, not admitted
            // ([`Elaborator::inline_proof`]), so where nothing is to be left
            // unfinished it is given now.
            if cx.e.decl.last_check.finishes()
                && let Some(proof) = crate::cases::by_hypothesis(cx, dom)?
            {
                return Ok(proof);
            }
            lift_proof(cx, arg, dom)
        }
        _ => Ok(arg),
    }
}

/// Whether `goal` mentions an open goal's metavariable, a `?` written
/// earlier in the call (`apartFromFive ?` for `[auto ok: n ≠ 5]`): `auto`
/// can't decide it until the goal is assumed, at the end of the body, so
/// its obligation stays where it was written, waiting with the body's
/// others, rather than in a theorem's draft.
fn mentions_open_goal(cx: &Ctx, goal: &Value) -> Result<bool> {
    if cx.e.pending_goals() == 0 {
        return Ok(false);
    }
    let quoted = cx.quote_folded(goal)?;
    Ok(quoted
        .subterms()
        .any(|(t, _)| matches!(t, Term::Meta(m) if cx.e.is_goal(*m))))
}

/// The variables in scope a lifted proof captures whatever it uses: every
/// variable of `cx` and `let` (not ones a case split replaced), except the
/// compiler's own (`%rec`, `%found`) and those whose type or value mentions
/// one of them or a definition not finished yet (the owner): capturing
/// those would keep the proof from being lifted
/// ([`Elaborator::inline_proof`]), so they are captured only if used. Nor
/// a plain `if`'s proof of its condition (bound as `_`,
/// `check::check_if_in`): a branch that uses it makes the `if` a decided
/// one for `f.unfold` and the equations (`decreasing/plain.rs`,
/// `equations::plain_ifs`), so capturing it would change how they state
/// the `if`, not only the proof.
fn proof_captures(cx: &Ctx) -> Result<Vec<usize>> {
    let mut out = Vec::new();
    let level = cx.level();
    // Whether `term`, under `depth` variables of the context, names a
    // compiler variable or an unfinished definition.
    let excluded = |term: &Term, depth: usize| {
        term.subterms().any(|(t, under)| {
            matches!(t, Term::Var(i) if *i >= under && *i - under < depth
                && cx.names[depth - 1 - (*i - under)].to_string().starts_with('%'))
        }) || defs(term).any(|p| cx.e.kernel.def(p).state() == State::Pending)
    };
    for l in 0..level {
        let def = cx.lets.get(l).and_then(Option::as_ref);
        let name = cx.names[l].to_string();
        if (def.is_none() && !is_var(&cx.env[l], l)) || name.starts_with('%') || name == "_" {
            continue;
        }
        if excluded(&cx.quote_folded(&cx.types[l])?, level)
            || def.is_some_and(|d| excluded(&d.ty, l) || excluded(&d.value, l))
        {
            continue;
        }
        out.push(l);
    }
    Ok(out)
}

/// Whether a tactic's proof of `goal`, checked here, may be lifted to a
/// theorem of its own: unless this says no, [`inside_proof`] and
/// [`lift_proof`] leave it as it is.
pub(crate) fn may_lift(cx: &Ctx, goal: &Value) -> bool {
    cx.e.decl.proof_depth.get() == 0
        && lifts_proofs(cx).unwrap_or(true)
        && cx.mark_of_type(goal) == ProofMark::Proof
}

/// Whether a proof written here is lifted ([`lift_proof`]): in the body of
/// a top-level computing definition (one whose result isn't erased, a
/// `decreasing` definition's step included), outside any local definition,
/// whose own theorem would be sealed already.
fn lifts_proofs(cx: &Ctx) -> Result<bool> {
    Ok(cx.e.decl.owner.borrow().len() == 1 && cx.e.body_erased()? == Some(false))
}

/// The call of the `match` at `span` of the owner's own body, in the
/// context's first `base` variables, if an earlier attempt at the body
/// admitted it (`Elaborator::preadmit`) and it is met again where its
/// helper fits: each variable it captures is the same variable here, and
/// its type at them is `goal`. Otherwise `None`, and it is drafted as on
/// the first attempt: a `match` met in another context than before (an
/// elaboration tried another way), or inside a local definition, whose
/// `match`es are admitted with it.
fn admitted_match(
    cx: &Ctx,
    base: usize,
    extra: &[Term],
    goal: &Value,
    span: Span,
) -> Result<Option<Term>> {
    let owner = cx.e.decl.owner.borrow();
    let [owner] = owner.as_slice() else {
        return Ok(None);
    };
    let preadmitted = cx.e.decl.preadmitted.borrow();
    let Some(m) = preadmitted.find(owner, span) else {
        return Ok(None);
    };
    let Some((term, ty)) = admitted_call(cx, &m.resolved, base, extra)? else {
        return Ok(None);
    };
    if !cx.conv_now(&ty, goal)? {
        // An unknown in the goal may still be set to make them agree: the
        // ability row of a lambda passed to an ability-polymorphic
        // function, defaulted at the end (`xs.find (match | …)`), or the
        // type of a number in an arm (`match m with | Some _ => [2] | …`,
        // itself matched on, which is why it was admitted: SW-8706). They
        // are compared once it is; if the attempt fails, the next one drafts
        // the `match` afresh (`Preadmitted::declining`), as if it hadn't
        // been admitted.
        if preadmitted.declining || !crate::rows::unsolved_until_the_end(cx, goal)? {
            return Ok(None);
        }
        preadmitted.deferred.set(true);
        cx.e.attempt
            .awaiting_helpers
            .borrow_mut()
            .push(AwaitingHelpers {
                env: cx.env.clone(),
                types: cx.types.clone(),
                names: cx.names.clone(),
                span,
                found: ty,
                expected: goal.clone(),
                failure: Failure::Mismatch,
            });
    }
    Ok(Some(term))
}

/// The call of the helper `helper`, admitted early, in the context's first
/// `base` variables, with its type, where `extra` is what a call passes for
/// the variables after those: `None` unless each variable the helper
/// captures is still that variable here, under its name.
fn admitted_call(
    cx: &Ctx,
    helper: &Resolved,
    base: usize,
    extra: &[Term],
) -> Result<Option<(Term, Value)>> {
    if cx.level() != base + extra.len() {
        return Ok(None);
    }
    let g = cx.g();
    let mut term = Term::Def(helper.id);
    let mut ty = kernel::def_ty(&g, helper.id)?;
    for (level, icit, x) in &helper.captures {
        let level = *level;
        if level >= cx.level() || cx.names[level] != *x {
            return Ok(None);
        }
        let arg = if level < base {
            // A variable a case split has replaced isn't one any more.
            if !is_var(&cx.env[level], level) && cx.lets.get(level).is_none_or(Option::is_none) {
                return Ok(None);
            }
            Term::Var(base - 1 - level)
        } else {
            extra[level - base].clone()
        };
        term = Term::app_icit(term, arg, *icit);
        let Value::Pi(_, _, _, cod, _) = force(&g, ty)? else {
            return Ok(None);
        };
        ty = cod.apply(&g, cx.env[level].clone())?;
    }
    Ok(Some((term, ty)))
}

/// The call of the computation through sealed definitions written here in
/// the owner's own body, if an earlier attempt at the body admitted its
/// helper (`Elaborator::preadmit`): the one whose type is `goal`. Otherwise
/// `None`, and it is drafted as on the first attempt.
fn admitted_sealed(cx: &Ctx, goal: &Value) -> Result<Option<Term>> {
    admitted_here(cx, goal, |p| &p.sealed)
}

/// The call of the helper among `of` that was admitted early for what is
/// written here, in the owner's own body, with `goal` for its type.
fn admitted_here(
    cx: &Ctx,
    goal: &Value,
    of: impl FnOnce(&Preadmitted) -> &Vec<PreadmittedMatch>,
) -> Result<Option<Term>> {
    let owner = cx.e.decl.owner.borrow();
    let [owner] = owner.as_slice() else {
        return Ok(None);
    };
    let preadmitted = cx.e.decl.preadmitted.borrow();
    let here = (of(&preadmitted).iter()).filter(|m| m.span == cx.span && m.owner == *owner);
    for m in here {
        if let Some((call, ty)) = admitted_call(cx, &m.resolved, cx.level(), &[])?
            && cx.conv_now(&ty, goal)?
        {
            return Ok(Some(call));
        }
    }
    Ok(None)
}

/// The variables a helper's frozen metavariable, created in `env`, is
/// applied to: those a case split hasn't replaced (as `Ctx::fresh_meta`),
/// and, unlike `fresh_meta`, the `let`s in scope (`lets`), so the call can
/// pass a `let`'s variable, sharing its value, where it passes something
/// that uses it (a generalised scrutinee). The frozen metavariable is never
/// solved by unification, which needs a spine of plain variables; its
/// solution is the call, made in [`Elaborator::resolve_batch`].
pub(crate) fn spine(env: &[Value], lets: &[Option<Rc<LetDef>>]) -> Vec<usize> {
    (0..env.len())
        .filter(|&l| is_var(&env[l], l) || lets.get(l).is_some_and(Option::is_some))
        .collect()
}

pub(crate) fn is_var(value: &Value, level: usize) -> bool {
    matches!(value, Value::Neutral(Head::Var(l, _, _), s) if *l == level && s.is_empty())
}

/// A comparison that holds if the helpers not lifted yet that it meets turn
/// out equal to what they were compared with: compared again, with the
/// context it was made in, once they're lifted.
pub(crate) struct AwaitingHelpers {
    env: Vec<Value>,
    types: Vec<Value>,
    names: Vec<Name>,
    span: Span,
    found: Value,
    expected: Value,
    failure: Failure,
}

/// The error a comparison kept by [`await_helpers`] gives if it fails.
#[derive(Clone, Copy)]
pub(crate) enum Failure {
    /// `found`, where `expected` is expected.
    Mismatch,
    /// `byComputing` for `found = expected`.
    Refl,
}

impl Failure {
    fn error(self, cx: &Ctx, found: &Value, expected: &Value) -> Diagnostic {
        match self {
            Failure::Mismatch => cx.mismatch(expected, found),
            Failure::Refl => crate::check::refl_error(cx, found, expected),
        }
    }
}

/// After `found` failed to unify with `expected`: whether they unify when
/// the drafts' frozen metavariables are taken as equal to what they meet.
/// If so, what that solved stays solved, and the comparison is kept, to be
/// made again once the drafts are lifted
/// ([`Elaborator::compare_awaiting_helpers`]); otherwise nothing changes.
pub(crate) fn await_helpers(
    cx: &mut Ctx,
    found: &Value,
    expected: &Value,
    failure: Failure,
) -> Result<bool> {
    let drafted: HashSet<usize> =
        cx.e.attempt
            .drafts
            .borrow()
            .iter()
            .map(|d| d.meta)
            .collect();
    if drafted.is_empty() {
        return Ok(false);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    if crate::unify::unify_awaiting_helpers(&cx.u_typed(), cx.level(), found, expected, drafted)? {
        cx.e.attempt
            .awaiting_helpers
            .borrow_mut()
            .push(AwaitingHelpers {
                env: cx.env.clone(),
                types: cx.types.clone(),
                names: cx.names.clone(),
                span: cx.span,
                found: found.clone(),
                expected: expected.clone(),
                failure,
            });
        return Ok(true);
    }
    snapshot.restore(cx);
    Ok(false)
}

/// Whether `term` mentions the frozen metavariable of a helper not lifted
/// yet.
pub(crate) fn mentions_draft(cx: &Ctx, term: &Term) -> bool {
    let drafts = cx.e.attempt.drafts.borrow();
    !drafts.is_empty()
        && term
            .subterms()
            .any(|(t, _)| matches!(t, Term::Meta(m) if drafts.iter().any(|d| d.meta == *m)))
}

/// How a message shows the call of a `match`'s helper not lifted yet. Its
/// lifted name (`f.%match1`) is never shown (§2.5) and isn't numbered until
/// the body is done, so it reads as the `match`, as a lifted one's name is
/// reworded ([`Elaborator::explain_lifted`]). Before that rewording runs,
/// only such a call prints this text, which [`draft_note`] relies on.
pub(crate) const DRAFT_SHOWN: &str = "(match …)";

/// Whether unknown `m` stands for a `match` of the body not lifted yet (not
/// a local definition's, which prints by its name).
pub(crate) fn is_match_draft(e: &Elaborator, m: usize) -> bool {
    e.attempt.drafts.try_borrow().is_ok_and(|drafts| {
        drafts
            .iter()
            .any(|d| d.meta == m && d.local.is_none() && !d.proof)
    })
}

/// `d`, the error the body of the declaration `owner` is reported with,
/// with a note if it shows a `match` of the same body ([`DRAFT_SHOWN`]):
/// the body computes through one only once it is admitted, early when the
/// body fails (`Elaborator::preadmit`) or with the body, and one shown is
/// one that couldn't be admitted early, for the reasons `left` gives.
///
/// The text says whether it does, as in [`Elaborator::printed_matches`]. A
/// program's own `"(match …)"`, shown in an error of such a body, gets the note
/// too: it is an ellipsis nobody writes, and a fact noted by the printer would
/// be lost where an error is kept and given again.
pub(crate) fn draft_note(
    d: Diagnostic,
    left: crate::local::MatchesLeft,
    owner: &stitchwort_syntax::ast::Name,
) -> Diagnostic {
    match d.kind {
        Kind::MatchUnfinished => return unfinished_note(d, &left, &owner.text),
        // `local::unfinished` says what to write.
        Kind::LocalUnfinished => return d,
        _ => {}
    }
    let shows = d.message.contains(DRAFT_SHOWN)
        || d.labels.iter().any(|l| l.message.contains(DRAFT_SHOWN))
        || d.notes.iter().any(|n| n.contains(DRAFT_SHOWN));
    if !shows {
        return d;
    }
    let owner = &owner.text;
    let calls = (left.waiting.first()).map(|(_, called)| waits_for(called, owner));
    let unfinished = "it wasn't finished when the body failed (its type, or something in it, \
                      was still to be worked out): writing its type, as in \
                      `let f: Nat → Nat := match …`, may help";
    let why = match (calls, !left.unfinished.is_empty()) {
        (Some(calls), false) => calls,
        (None, true) => unfinished.to_string(),
        (Some(calls), true) => format!("either {calls}; or {unfinished}"),
        (None, false) => format!(
            "the rest of the body computes with it only once it's finished and calls nothing \
             unfinished, such as `{owner}`"
        ),
    };
    d.with_note(format!(
        "`(match …)` is a `match` in this declaration's body; {why}"
    ))
}

/// Why a `match` in the body of `owner` that calls `called`, which is
/// `owner` or defined together with it, doesn't compute there, and what to
/// do about it.
fn waits_for(called: &str, owner: &str) -> String {
    format!(
        "it {} and doesn't compute while `{owner}` is checked: a fact about it needs \
         `{owner}` finished, as a top-level theorem",
        crate::local::calls(called, owner)
    )
}

/// What to write where a `match` was needed before it was finished, when
/// nothing more particular is known.
const FINISHED_FIRST: &str = "a top-level helper with a written signature is finished before the \
                              declaration that calls it: write this `match` as one and call it here";

/// The error for the `match` at `span` of a definition, met before it was
/// lifted ([`Kind::MatchUnfinished`]). In a definition's type (`in_type`)
/// nothing is tried again, so it says what to write; in a body
/// [`draft_note`] does, once it's known why the `match` wasn't finished.
pub(crate) fn unfinished_match(span: Span, in_type: bool) -> Diagnostic {
    let error = Diagnostic::match_motive("a `match` is needed before it is finished")
        .with_kind(Kind::MatchUnfinished)
        .with_label(span, "this `match`")
        .with_note(
            "a `match` inside an expression is made into a definition of its own, and a \
             definition's type can only mention finished ones",
        );
    match in_type {
        true => error.with_note(FINISHED_FIRST),
        false => error,
    }
}

/// The error for the local definition `name`, written at `span` in a
/// definition's body and met before it was lifted
/// ([`Kind::LocalUnfinished`]): [`unfinished_match`]'s for a definition.
pub(crate) fn unfinished_local(span: Span, name: &str) -> Diagnostic {
    Diagnostic::error(
        "E-LOCAL-DEFINITION",
        format!("the local definition `{name}` is needed before it is finished"),
    )
    .with_kind(Kind::LocalUnfinished)
    .with_locals_shown([name.to_string()])
    .with_label(span, "defined here")
    .with_note(
        "a `match` inside an expression is made into a definition of its own, and a \
         definition's type can only mention finished ones",
    )
}

/// `d` with the `match` at `span` marked, unless `marked` has it: two
/// helpers can be of one `match`, and the error may be about the `match`
/// itself ([`unfinished_match`]), which marks it.
fn mark_match(d: Diagnostic, span: Span, marked: &mut Vec<Span>) -> Diagnostic {
    if marked.contains(&span) {
        return d;
    }
    marked.push(span);
    d.with_label(span, "this `match`")
}

/// `error`, met while building the type of the `match` at `span`: if it is
/// that another `match` or a local definition isn't finished, with where
/// that one was needed.
pub(crate) fn needed_by(error: Diagnostic, span: Span) -> Diagnostic {
    let own = error.labels.first().is_some_and(|l| l.span == span);
    if !error.kind.is_unfinished() || own {
        return error;
    }
    error.with_label(
        span,
        "needed by this `match`, whose own type or expression mentions it",
    )
}

/// `d`, that a `match` in the body of `owner` was needed before it was
/// finished, with why it wasn't and what to write.
fn unfinished_note(d: Diagnostic, left: &crate::local::MatchesLeft, owner: &str) -> Diagnostic {
    let at = d.labels.first().map(|l| l.span);
    if let Some((_, called)) = left.waiting.iter().find(|(span, _)| Some(*span) == at) {
        let calls = crate::local::calls(called, owner);
        return d.with_note(format!(
            "it {calls} and isn't finished until `{owner}` is: write what needs it as a \
             top-level helper that takes what it uses of `{called}` as a parameter, and call \
             the helper from `{owner}`"
        ));
    }
    if at.is_some_and(|at| left.unfinished.contains(&at)) {
        return d.with_note(
            "its type, or something in it, was still to be worked out: writing its type, as in \
             `let f: Nat → Nat := match …`, may help",
        );
    }
    d.with_note(FINISHED_FIRST)
}

/// Where each scrutinee of the `match` `d`, and its equation, is among its
/// helper's parameters, which are the `captures` in order. `None` if `d`
/// records none ([`Draft::columns`]) or its helper doesn't take one.
fn columns_taken(d: &Draft, captures: &[usize]) -> Option<MatchColumns> {
    let (levels, eqs) = d.columns.as_ref()?;
    let at = |l: usize| captures.iter().position(|&c| c == l);
    let cols = levels
        .iter()
        .map(|&l| at(l))
        .collect::<Option<Vec<usize>>>()?;
    // An equation the alternatives don't use isn't taken.
    let eqs = eqs.iter().map(|e| e.and_then(at)).collect();
    Some(MatchColumns { cols, eqs })
}

/// The draft whose body `span` is in, if any: the smallest whose source (a
/// local definition's whole text, a `match`'s) holds it. Only strictly
/// inside: a comparison spanning the whole `match` may be its call's, in
/// the context around it.
fn innermost_draft(drafts: &[Draft], span: Span) -> Option<usize> {
    drafts
        .iter()
        .enumerate()
        .filter_map(|(i, d)| {
            let outer = d.local.as_ref().map_or(d.span, |l| l.whole);
            let inside = outer.file == span.file
                && outer.start <= span.start
                && span.end <= outer.end
                && outer != span;
            inside.then_some((outer.end - outer.start, i))
        })
        .min()
        .map(|(_, i)| i)
}

impl Elaborator {
    /// Makes again the comparisons [`await_helpers`] kept, now that the
    /// helpers are lifted: one that fails is an error.
    pub(crate) fn compare_awaiting_helpers(&self) -> Result<()> {
        let awaiting = std::mem::take(&mut *self.attempt.awaiting_helpers.borrow_mut());
        for item in awaiting {
            let mut cx = Ctx::from_parts(self, item.env, item.types, item.names, item.span);
            if !crate::undo::unify(&mut cx, &item.found, &item.expected)? {
                return Err(item.failure.error(&cx, &item.found, &item.expected));
            }
        }
        Ok(())
    }

    /// Forgets the comparisons [`await_helpers`] kept that weren't written
    /// inside one of `spans`.
    pub(crate) fn keep_awaiting_within(&self, spans: &[Span]) {
        (self.attempt.awaiting_helpers.borrow_mut())
            .retain(|item| spans.iter().any(|&outer| within(outer, item.span)));
    }

    /// Checks the comparisons [`await_helpers`] kept that are settled: that
    /// mention no unknown left unsolved and no helper not yet defined.
    /// Run before a group of helpers is given to the kernel, so that a
    /// proof among them whose comparison fails is refused here, not by the
    /// kernel (SW-4910). Only a check: one that still has an unknown waits
    /// for [`Elaborator::compare_awaiting_helpers`], since solving it now,
    /// before the rest of the declaration is elaborated, could solve it
    /// wrongly (with a `match` not lifted yet taken as anything, say).
    ///
    /// A comparison written in the bodies of the group itself (`in_group`
    /// of its span) may also mention the group's members, `group`: the
    /// kernel checks those bodies with the members pending, so not
    /// unfolding, as they are here, and a comparison that fails here fails
    /// there too (SW-4913: a `match` that calls the local definition it is
    /// in, and an equation about it later in that definition). One written
    /// elsewhere, in the owner say, is checked once the members are
    /// defined.
    fn check_settled_awaiting(
        &self,
        group: &HashSet<DefId>,
        in_group: &dyn Fn(Span) -> bool,
    ) -> Result<()> {
        let awaiting = std::mem::take(&mut *self.attempt.awaiting_helpers.borrow_mut());
        let mut kept = Vec::new();
        for item in awaiting {
            let cx = Ctx::from_parts(
                self,
                item.env.clone(),
                item.types.clone(),
                item.names.clone(),
                item.span,
            );
            let here = in_group(item.span);
            let mut settled = true;
            for side in [&item.found, &item.expected] {
                let term = cx.quote_folded(side)?;
                let term = self.zonk_keeping(&term, cx.level(), &|_| true)?;
                settled &= !term.subterms().any(|(t, _)| match t {
                    Term::Meta(m) => *m != ELIDED && cx.g().meta_solution(*m).is_none(),
                    Term::Def(d) => {
                        self.kernel.def(*d).state() == State::Pending
                            && !(here && group.contains(d))
                    }
                    _ => false,
                });
            }
            if !settled {
                kept.push(item);
                continue;
            }
            let mut cx = cx;
            if !crate::undo::unify(&mut cx, &item.found, &item.expected)? {
                return Err(item.failure.error(&cx, &item.found, &item.expected));
            }
        }
        self.attempt.awaiting_helpers.borrow_mut().extend(kept);
        Ok(())
    }
}

/// Rebuilds `term` (in a context of `depth` variables) with each free
/// variable, by level, replaced by `f(level)`: a term in the target context.
/// A case split's variable must be replaced by a variable.
pub(crate) fn replace(
    g: &Ev,
    term: &Term,
    depth: usize,
    f: &dyn Fn(usize) -> Result<Term>,
) -> Result<Term> {
    go_replace(g, term, depth, 0, f, &|_, _| None)
}

/// [`replace`], where `hook(t, binders)` may replace a whole sub-term `t` first.
pub(crate) fn replace_with(
    g: &Ev,
    term: &Term,
    depth: usize,
    f: &dyn Fn(usize) -> Result<Term>,
    hook: &dyn Fn(&Term, usize) -> Option<Term>,
) -> Result<Term> {
    go_replace(g, term, depth, 0, f, hook)
}

/// [`replace_with`] on `term` found under `under` binders of its own, for a
/// hook that rebuilds a node and replaces inside its parts.
pub(crate) fn replace_with_under(
    g: &Ev,
    term: &Term,
    depth: usize,
    under: usize,
    f: &dyn Fn(usize) -> Result<Term>,
    hook: &dyn Fn(&Term, usize) -> Option<Term>,
) -> Result<Term> {
    go_replace(g, term, depth, under, f, hook)
}

fn go_replace(
    g: &Ev,
    term: &Term,
    depth: usize,
    under: usize,
    f: &dyn Fn(usize) -> Result<Term>,
    hook: &dyn Fn(&Term, usize) -> Option<Term>,
) -> Result<Term> {
    Replace { g, depth, f, hook }.go(term, under)
}

/// What [`go_replace`] does at each sub-term. It recurses once per level of
/// the term, and a term read back from a normal form can be hundreds of
/// levels deep (a `match` generalised over a goal that mentions a list of
/// 100 numbers computed out), so the frame of [`Replace::go`] is kept small:
/// an application's spine is one frame, and the rarer forms are rebuilt in
/// [`Replace::other`]. In the playground the whole check must fit a stack of
/// 320 KiB (`crates/web/build.rs`).
struct Replace<'a> {
    g: &'a Ev<'a>,
    depth: usize,
    f: &'a dyn Fn(usize) -> Result<Term>,
    hook: &'a dyn Fn(&Term, usize) -> Option<Term>,
}

impl Replace<'_> {
    /// `term`, under `under` binders of its own, with its free variables
    /// replaced.
    fn go(&self, term: &Term, under: usize) -> Result<Term> {
        self.g.machine.budget.nesting(crate::check::PASS)?;
        if let Some(t) = (self.hook)(term, under) {
            return Ok(t);
        }
        let go = |t: &Rc<Term>, under| self.go(t, under).map(Rc::new);
        Ok(match term {
            // Returned as they are, so that the call can take this frame's
            // place.
            Term::App(..) => return self.app(term, under),
            Term::Var(ix) => self.var(*ix, under)?,
            Term::Def(_)
            | Term::Nat(_)
            | Term::Chars(_)
            | Term::Sort(_)
            | Term::Refl
            | Term::Meta(_) => term.clone(),
            Term::Data(..) | Term::Ctor(..) => return self.constructed(term, under),
            Term::Pi(x, i, a, b, _) => Term::Pi(
                x.clone(),
                *i,
                go(a, under)?,
                go(b, under + 1)?,
                ProofMark::Unknown,
            ),
            Term::Lam(x, i, b, _) => {
                Term::Lam(x.clone(), *i, go(b, under + 1)?, ProofMark::Unknown)
            }
            Term::Loc(span, t) => Term::Loc(*span, go(t, under)?),
            _ => return self.other(term, under),
        })
    }

    /// The level of the free variable `ix`, under `under` binders, in a
    /// context of `depth` variables: `ix >= under` must be one of them.
    fn level(&self, ix: usize, under: usize) -> usize {
        let depth = self.depth;
        debug_assert!(
            ix < depth + under,
            "lifting: free de Bruijn index {ix} is out of range for a context of {depth} \
             variables under {under} binders (it must be less than {depth} + {under})"
        );
        depth - 1 - (ix - under)
    }

    fn var(&self, ix: usize, under: usize) -> Result<Term> {
        if ix < under {
            return Ok(Term::Var(ix));
        }
        Ok((self.f)(self.level(ix, under))?.shift(self.g, under, 0)?)
    }

    fn all(&self, args: &[Rc<Term>], under: usize) -> Result<Vec<Rc<Term>>> {
        let mut out = Vec::with_capacity(args.len());
        for a in args {
            out.push(Rc::new(self.go(a, under)?));
        }
        Ok(out)
    }

    /// An application `h a1 … an`, its spine in one frame: each application
    /// along it is visited, and offered to the hook, as [`Replace::go`]
    /// visits a term, outermost first; then the head, then the arguments in
    /// order.
    ///
    /// An application whose last argument is another application, as in a
    /// product with a numeral read back unfolded (`1000 * c` is `c + (c +
    /// …)`, a thousand deep), is visited in a loop rather than by recursing
    /// into that argument: each such application keeps only its rebuilt head
    /// and other arguments on the heap, and they are put together innermost
    /// first once the chain ends (SW-6765). Out of line: inlined, its spine
    /// buffers made [`Replace::go`]'s frame 1,152 bytes, which every other
    /// form's recursion stood on too (SW-6809).
    #[inline(never)]
    fn app(&self, term: &Term, under: usize) -> Result<Term> {
        // Each application of the chain whose last argument continues it:
        // its head and other arguments rebuilt, and the last one's icity.
        let mut outer: Vec<(Term, Icit)> = Vec::new();
        let mut node = term;
        let innermost = loop {
            // The arguments, last first.
            let mut args: smallvec::SmallVec<[(&Rc<Term>, Icit); 8]> = smallvec::SmallVec::new();
            let mut spine = node;
            let head = loop {
                let Term::App(h, a, i) = spine else {
                    unreachable!("an application")
                };
                args.push((a, *i));
                if let Term::App(..) = &**h {
                    self.g.machine.budget.nesting(crate::check::PASS)?;
                    if let Some(t) = (self.hook)(h, under) {
                        break t;
                    }
                    spine = h;
                    continue;
                }
                break self.go(h, under)?;
            };
            let (last, last_icit) = args.remove(0);
            let mut built = head;
            for (a, i) in args.into_iter().rev() {
                built = Term::App(Rc::new(built), Rc::new(self.go(a, under)?), i);
            }
            if !matches!(&**last, Term::App(..)) {
                break Term::App(Rc::new(built), Rc::new(self.go(last, under)?), last_icit);
            }
            // `last` is visited as `go` would visit it, without its frame.
            self.g.machine.budget.nesting(crate::check::PASS)?;
            if let Some(t) = (self.hook)(last, under) {
                break Term::App(Rc::new(built), Rc::new(t), last_icit);
            }
            outer.push((built, last_icit));
            node = last;
        };
        Ok(outer
            .into_iter()
            .rev()
            .fold(innermost, |inner, (built, i)| {
                Term::App(Rc::new(built), Rc::new(inner), i)
            }))
    }

    /// A type or constructor applied to arguments, a chain of them in one
    /// frame: one whose last argument is another (`A ∨ (B ∨ (C ∨ …))`, as a
    /// hypothesis of a `cases` that splits a long disjunction) is visited in
    /// a loop, as [`Replace::app`] visits an application's, instead of
    /// standing 656 bytes of [`Replace::go`] and [`Replace::all`] on the
    /// stack for each (SW-6825). The visits come in the same order: the other
    /// arguments, then the last.
    #[inline(never)]
    fn constructed(&self, term: &Term, under: usize) -> Result<Term> {
        // Each node of the chain whose last argument continues it: its
        // other arguments rebuilt.
        let mut outer: Vec<(&Term, Vec<Rc<Term>>)> = Vec::new();
        let mut node = term;
        let innermost = loop {
            let (Term::Data(_, args) | Term::Ctor(_, _, args)) = node else {
                unreachable!("a type or constructor")
            };
            let mut built = Vec::with_capacity(args.len());
            let Some((last, init)) = args.split_last() else {
                break rebuilt(node, built);
            };
            for a in init {
                built.push(Rc::new(self.go(a, under)?));
            }
            if !matches!(&**last, Term::Data(..) | Term::Ctor(..)) {
                built.push(Rc::new(self.go(last, under)?));
                break rebuilt(node, built);
            }
            // `last` is visited as `go` would visit it, without its frame.
            self.g.machine.budget.nesting(crate::check::PASS)?;
            if let Some(t) = (self.hook)(last, under) {
                built.push(Rc::new(t));
                break rebuilt(node, built);
            }
            outer.push((node, built));
            node = last;
        };
        Ok(outer
            .into_iter()
            .rev()
            .fold(innermost, |inner, (node, mut built)| {
                built.push(Rc::new(inner));
                rebuilt(node, built)
            }))
    }

    /// [`Replace::go`] of the forms it doesn't rebuild itself.
    #[inline(never)]
    fn other(&self, term: &Term, under: usize) -> Result<Term> {
        let go = |t: &Rc<Term>, under| self.go(t, under).map(Rc::new);
        let split = |ix: usize| -> Result<usize> {
            match self.var(ix, under)? {
                Term::Var(new) => Ok(new),
                _ => Err(Diagnostic::error(
                    "E-MALFORMED",
                    "internal error: lifting replaced a case split's variable",
                )),
            }
        };
        Ok(match term {
            Term::Ann(e, t) => Term::Ann(go(e, under)?, go(t, under)?),
            Term::Let(x, a, v, b, e, _) => Term::Let(
                x.clone(),
                go(a, under)?,
                go(v, under)?,
                go(b, under + 1)?,
                *e,
                ProofMark::Unknown,
            ),
            Term::Case(ix, d, branches) => Term::Case(
                split(*ix)?,
                *d,
                branches
                    .iter()
                    .map(|b| {
                        Ok(Branch {
                            names: b.names.clone(),
                            body: b
                                .body
                                .as_ref()
                                .map(|body| go(body, under + b.names.len()))
                                .transpose()?,
                        })
                    })
                    .collect::<Result<_>>()?,
            ),
            Term::NumCase(ix, arms, default) => Term::NumCase(
                split(*ix)?,
                arms.iter()
                    .map(|a| {
                        Ok(NumArm {
                            value: a.value.clone(),
                            body: go(&a.body, under)?,
                        })
                    })
                    .collect::<Result<_>>()?,
                go(default, under)?,
            ),
            Term::Eq(t, a, b) => Term::Eq(
                t.as_ref().map(|t| go(t, under)).transpose()?,
                go(a, under)?,
                go(b, under)?,
            ),
            Term::J(m, b, p, _) => Term::J(
                go(m, under)?,
                go(b, under)?,
                go(p, under)?,
                ProofMark::Unknown,
            ),
            Term::Proj(d, i, t) => Term::Proj(*d, *i, go(t, under)?),
            Term::Quot(form, args, e, _) => {
                Term::Quot(*form, self.all(args, under)?, *e, ProofMark::Unknown)
            }
            Term::Var(_)
            | Term::Def(_)
            | Term::Nat(_)
            | Term::Chars(_)
            | Term::Sort(_)
            | Term::Refl
            | Term::Meta(_)
            | Term::Data(..)
            | Term::Ctor(..)
            | Term::Pi(..)
            | Term::Lam(..)
            | Term::App(..)
            | Term::Loc(..) => unreachable!("rebuilt by `Replace::go`"),
        })
    }
}

/// `node`, a type or constructor application, with `args` for its arguments.
fn rebuilt(node: &Term, args: Vec<Rc<Term>>) -> Term {
    match node {
        Term::Data(d, _) => Term::Data(*d, args),
        Term::Ctor(d, c, _) => Term::Ctor(*d, *c, args),
        _ => unreachable!("a type or constructor"),
    }
}

/// The levels of the free variables of `term`, in a context of `depth`
/// variables (a case split's variable counts), except that a call of a
/// draft (its frozen metavariable applied to the variables in scope, then
/// its own arguments) only uses the variables at the positions `calls`
/// gives for that metavariable: `(s, used)`, where `s` is how many
/// arguments stand for variables in scope and `used` those the draft
/// captures (§2.1 rule 3).
pub(crate) fn uses(
    term: &Term,
    depth: usize,
    calls: &dyn Fn(usize) -> Option<(usize, BTreeSet<usize>)>,
    out: &mut BTreeSet<usize>,
) {
    let mut stack = vec![(term, 0usize)];
    while let Some((t, under)) = stack.pop() {
        if let Term::App(..) = t.strip_loc() {
            let (head, args) = t.spine();
            if let Term::Meta(m) = head
                && let Some((s, used)) = calls(*m)
            {
                for (p, a) in args.into_iter().enumerate() {
                    if p >= s || used.contains(&p) {
                        stack.push((a, under));
                    }
                }
                continue;
            }
        }
        if let Term::Var(ix) | Term::Case(ix, ..) | Term::NumCase(ix, ..) = t
            && *ix >= under
        {
            out.insert(depth - 1 - (ix - under));
        }
        t.for_each_child(|c, u| stack.push((c, under + u)));
    }
}

/// Whether `term`, just elaborated in `cx`, uses the innermost variable, or
/// may yet. A helper not lifted yet uses it if its body does, or the body of
/// one it calls: its call is applied to every variable in scope, which says
/// nothing. A check that waits (`queue.rs`) may turn out to use it, and an
/// open goal is assumed for every variable in scope.
pub(crate) fn uses_innermost(cx: &Ctx, term: &Term) -> Result<bool> {
    let waiting = crate::queue::unfilled(cx);
    let drafts = cx.e.attempt.drafts.borrow();
    let zonked = |term: &Term, level: usize| cx.e.zonk_keeping(term, level, &|_| true);
    // An unknown's arguments are the variables in scope.
    let no_args = |_: usize| Some((usize::MAX, BTreeSet::new()));
    let depth = cx.level();
    let mut seen: HashSet<usize> = HashSet::default();
    // Each term with how many variables it is in, and the levels of those
    // that stand for the innermost of `cx`.
    let mut work = vec![(zonked(term, depth)?, depth, BTreeSet::from([depth - 1]))];
    while let Some((term, depth, asked)) = work.pop() {
        let mut used = BTreeSet::new();
        uses(&term, depth, &no_args, &mut used);
        if !used.is_disjoint(&asked) {
            return Ok(true);
        }
        for (t, _) in term.subterms() {
            let Term::Meta(m) = t else { continue };
            if waiting.contains(m) || cx.e.is_goal(*m) {
                return Ok(true);
            }
            let Some(d) = drafts.iter().find(|d| d.meta == *m) else {
                continue;
            };
            if !seen.insert(*m) {
                continue;
            }
            // A `match` abstracts over what mentions its scrutinee, and is
            // passed it.
            let mut asked = asked.clone();
            for (i, passed) in d.extra.iter().enumerate() {
                let mut used = BTreeSet::new();
                uses(&zonked(passed, d.base)?, d.base, &no_args, &mut used);
                if !used.is_disjoint(&asked) {
                    asked.insert(d.base + i);
                }
            }
            let inside = d.env.len();
            work.push((zonked(&d.body, inside)?, inside, asked));
        }
    }
    Ok(false)
}

/// Whether a value of type `ty` (in `draft`'s context) is erased when
/// running: a type, or a proof. Its shape decides it (under any parameters,
/// an equation, a sort or a data type), or else the kernel's inference of
/// its sort. A variable's type is in the whole context too: a case split
/// may have replaced a variable it uses by a constructor whose fields are
/// bound after it.
fn erased_type(e: &Elaborator, draft: &Draft, ty: &Value) -> Result<bool> {
    let g = &e.ev();
    let (mut at, mut result) = (draft.env.len(), ty.clone());
    loop {
        match force(g, result)? {
            Value::Pi(_, _, _, codomain, binder) => {
                result = codomain.open(g, at, binder)?;
                at += 1;
            }
            Value::Sort(_) | Value::Eq(..) => return Ok(true),
            Value::Data(d, _) => return Ok(g.data(d).sort() == Sort::Prop),
            _ => break,
        }
    }
    let cx = Ctx::from_parts(
        e,
        draft.env.clone(),
        draft.types.clone(),
        draft.names.clone(),
        draft.span,
    );
    crate::cases::is_proposition(&cx, ty)
}

/// The metavariables `term` mentions.
pub(crate) fn metas(term: &Term, out: &mut BTreeSet<usize>) {
    for (t, _) in term.subterms() {
        if let Term::Meta(m) = t {
            out.insert(*m);
        }
    }
}

/// The definitions `term` refers to.
pub(crate) fn defs(term: &Term) -> impl Iterator<Item = DefId> + '_ {
    term.subterms().filter_map(|(t, _)| match t {
        Term::Def(id) => Some(*id),
        _ => None,
    })
}

/// How the helper lifted from `draft` binds its capture of level `l`: a
/// local definition keeps the variable's kind; a `match` can't be named in
/// source, so it binds them all explicitly. A call made later from a
/// [`Resolved`]'s captures (a `match` admitted early, `admitted_match`)
/// applies each with this kind, or the kernel refuses it (SW-6316).
fn capture_kind(draft: &Draft, l: usize) -> Icit {
    match &draft.local {
        Some(_) => draft.kinds[l],
        None => Icit::Explicit,
    }
}

/// Whether `path` is the full name of a `match` lifted out of a definition.
pub(crate) fn is_match(path: &str) -> bool {
    path.rsplit('.')
        .next()
        .is_some_and(|last| last.starts_with("%match"))
}

/// How a draft is named in a message: "this `match`", "this proof", or
/// "`go`".
fn described(draft: &Draft) -> String {
    match &draft.local {
        Some(local) => format!("`{}`", local.name),
        None if draft.proof => "this proof".into(),
        None => "this `match`".into(),
    }
}

/// `E-DECREASING` for the equation `name` of a `match` on a recursive call
/// (`binder`), used in `draft`. An unnamed one (`%found`, which a proof such
/// as `arithmetic` read) isn't named in the message.
fn equation_of_call(draft: &Draft, binder: &Draft, name: &str) -> Diagnostic {
    let (what, label) = match name.starts_with('%') {
        true => (
            String::new(),
            "a proof uses this `match`'s equation".to_string(),
        ),
        false => (
            format!(" `{name}`"),
            format!("`{name}` is this `match`'s equation"),
        ),
    };
    let mut d = Diagnostic::error(
        "E-DECREASING",
        format!(
            "the equation{what} of a `match` on a recursive call can't be used in a \
             definition with `decreasing` yet"
        ),
    )
    .with_label(binder.span, label);
    if binder.span != draft.span {
        d = d.with_label(draft.span, "it is used in here");
    }
    d.with_note(
        "match on the call without using its equation, or move the `match` into a separate \
         function that takes the call's result as a parameter (`finish (f x)`, where `finish` \
         matches on its parameter)",
    )
}

/// `E-MUTUAL-SIGNATURE` for `draft`, whose type mentions a definition that
/// isn't finished; `reason` says which.
fn mutual_signature(draft: &Draft, what: &str, reason: &str) -> Diagnostic {
    Diagnostic::error(
        "E-MUTUAL-SIGNATURE",
        format!("{what}'s type refers to a definition that isn't finished"),
    )
    .with_label(draft.span, "here")
    .with_note(reason.to_string())
    .with_note(if draft.local.is_some() {
        "a local definition is made into a top-level one, whose type can only \
         mention finished definitions: not the definition it's in, nor a local \
         definition that calls that"
    } else if draft.proof {
        "a proof inside a program is made into a theorem, whose statement can \
         only mention finished definitions"
    } else {
        "the `match` is made into a definition whose type must only mention \
         finished definitions; annotate it with a type that doesn't, or use a \
         top-level helper"
    })
}

/// Whether `inner` is inside `outer`.
pub(crate) fn within(outer: Span, inner: Span) -> bool {
    outer.file == inner.file && outer.start <= inner.start && inner.end <= outer.end
}

/// The prefix a draft `match` is numbered under: the key of the innermost
/// local definition in the batch it's in, or else the owner (§2.4). `None`
/// for a local definition.
fn match_prefixes(owner: &str, drafts: &[Draft]) -> Vec<Option<String>> {
    let prefix = |d: &Draft| -> String {
        drafts
            .iter()
            .filter_map(|o| o.local.as_ref())
            .filter(|l| within(l.whole, d.span))
            .min_by_key(|l| l.whole.end - l.whole.start)
            .map_or_else(|| owner.to_string(), |l| l.key.clone())
    };
    drafts
        .iter()
        .map(|d| d.local.is_none().then(|| prefix(d)))
        .collect()
}

/// The keys of a batch of drafts: a local definition's own; a `match`'s
/// numbered in source order within its prefix ([`match_prefixes`]), after
/// the `before[prefix]` numbered under it in an earlier batch: the owner's
/// type's, for its body (§2.4).
///
/// `others` are the `match`es (and, numbered apart, the lifted proofs) of
/// the same body in another batch, by prefix and span: those admitted early, with the number they were given, and
/// those to be lifted later, with none yet. They are ranked with the
/// batch's own, so that the numbers come out as if every `match` of the
/// body had been lifted together. A number already given is never given
/// again, even if a `match` the earlier batch didn't see comes before it,
/// nor is a name in `taken` ([`MarkRetries::taken`]).
fn keys(
    owner: &str,
    drafts: &[Draft],
    before: Option<&HashMap<String, usize>>,
    others: &[Numbered],
    taken: &HashSet<String>,
) -> Vec<String> {
    let mut out = vec![String::new(); drafts.len()];
    let mut matches: HashMap<String, Vec<usize>> = HashMap::default();
    let mut proofs: HashMap<String, Vec<usize>> = HashMap::default();
    for (i, (d, prefix)) in drafts.iter().zip(match_prefixes(owner, drafts)).enumerate() {
        match (&d.local, prefix) {
            (Some(l), _) => out[i] = l.key.clone(),
            (None, prefix) if d.proof => proofs
                .entry(prefix.expect("a proof's prefix"))
                .or_default()
                .push(i),
            (None, prefix) => matches
                .entry(prefix.expect("a `match`'s prefix"))
                .or_default()
                .push(i),
        }
    }
    // Lifted proofs are numbered by where they are written, apart from the
    // `match`es, so adding a proof renumbers no `match`.
    let groups = (matches.into_iter().map(|(p, m)| (p, m, false)))
        .chain(proofs.into_iter().map(|(p, m)| (p, m, true)));
    for (prefix, members, proof) in groups {
        let base = match proof {
            true => 0,
            false => before.and_then(|b| b.get(&prefix)).copied().unwrap_or(0),
        };
        // `Ok(i)` is the batch's draft `i`; `Err(n)` another batch's.
        let mut ranked: Vec<(Span, std::result::Result<usize, Option<usize>>)> = members
            .into_iter()
            .map(|i| (drafts[i].span, Ok(i)))
            .chain(
                (others.iter())
                    .filter(|(p, _, _, kind)| *p == prefix && *kind == proof)
                    .map(|&(_, span, n, _)| (span, Err(n))),
            )
            .collect();
        ranked.sort_by_key(|(span, _)| (span.start, std::cmp::Reverse(span.end)));
        let given: HashSet<usize> = ranked
            .iter()
            .filter_map(|(_, r)| r.err().flatten())
            .collect();
        let mut n = base;
        for (_, r) in ranked {
            n += 1;
            match r {
                Err(Some(m)) => n = n.max(m),
                Err(None) => {}
                Ok(i) => {
                    let what = if proof { "proof" } else { "match" };
                    let key = |n: usize| format!("{prefix}.%{what}{n}");
                    while given.contains(&n)
                        || (!taken.is_empty() && taken.contains(crate::scope::display(&key(n))))
                    {
                        n += 1;
                    }
                    out[i] = key(n);
                }
            }
        }
    }
    out
}

/// Where each of `drafts` is, for [`numbered_as`]: its prefix (`None` for a
/// local definition), its span and whether it is a lifted proof.
fn drafts_places(owner: &str, drafts: &[Draft]) -> Vec<(Option<String>, Span, bool)> {
    (match_prefixes(owner, drafts).into_iter().zip(drafts))
        .map(|(prefix, d)| (prefix, d.span, d.proof))
        .collect()
}

/// The `match`es and lifted proofs of a batch, at `places`
/// ([`drafts_places`]), with the numbers their keys were given, for the next
/// batch's [`keys`].
fn numbered_as(
    places: Vec<(Option<String>, Span, bool)>,
    resolved: &[Option<Resolved>],
) -> Vec<Numbered> {
    (places.into_iter().zip(resolved))
        .filter_map(|((prefix, span, proof), resolved)| {
            let what = if proof { "%proof" } else { "%match" };
            let number = (resolved.as_ref())
                .and_then(|r| r.key.rsplit_once(what))
                .and_then(|(_, n)| n.parse().ok());
            Some((prefix?, span, number, proof))
        })
        .collect()
}

impl Elaborator {
    /// Resolves the drafts made while elaborating `owner` (a declaration
    /// key). Each is declared, and admitted at once unless it refers to
    /// something pending and `join` allows it to join the owner's group:
    /// those are returned, with their bodies, for the caller to admit with
    /// the owner.
    pub(crate) fn lift(&mut self, owner: &str, join: bool) -> Result<Vec<(DefId, Term)>> {
        self.lift_seeing(owner, join, Reach::Named(None))
    }

    /// [`Self::lift`], with the helpers its `match`es may be
    /// ([`Self::reuse_helper`]).
    ///
    /// A check may have waited for what a local definition computes, and hold
    /// a `match` (`match after _ (v (upBy 0)) k with`, whose `_` is read from
    /// the type of `v (upBy 0)`). It goes on once that definition is lifted,
    /// and the `match` is then lifted too, before the end of the body needs
    /// it. Left to the next attempt, the definitions lifted already would be
    /// kept for it, and declared a second time (SW-9279).
    pub(crate) fn lift_seeing(
        &mut self,
        owner: &str,
        join: bool,
        reach: Reach,
    ) -> Result<Vec<(DefId, Term)>> {
        // A queued check may hold a `match`, drafted when it is resumed
        // (`queue.rs`, W2).
        self.resume_before_lifting()?;
        // A proof `auto` finds for an obligation may be a helper's call
        // (`literal_facts.rs`), so a declaration with no `match` of its own
        // to lift has its obligations solved here too, while it still can
        // be lifted.
        if self.attempt.drafts.borrow().is_empty() && !self.attempt.obligations.borrow().is_empty()
        {
            // As `finish` would: an obligation about an open `?` waits for
            // the goal to be assumed.
            self.assume_goals();
            self.solve_obligations_until_stuck()?;
        }
        if self.attempt.drafts.borrow().is_empty() {
            self.assume_goals();
            return Ok(Vec::new());
        }
        self.solve_obligations()?;
        if self.default_local_rests(false)? {
            self.solve_obligations()?;
        }
        // Before the helpers are made: a goal in one is then its call of
        // the assumption, which lifts like any other term.
        self.check_motives_and_assume_goals()?;
        let drafts = std::mem::take(&mut *self.attempt.drafts.borrow_mut());
        let mut others = self.decl.preadmitted.borrow().numbered();
        let mut lifted = drafts_places(owner, &drafts);
        let (mut joined, mut resolved) = self.resolve_batch(owner, drafts, join, &others, reach)?;
        while !self.decl.preadmitted.borrow().lifts_once && self.attempt.queue.any_waiting() {
            // As `finish` begins.
            self.compare_awaiting_helpers()?;
            self.resume_before_lifting()?;
            if self.attempt.drafts.borrow().is_empty() {
                break;
            }
            self.decl.preadmitted.borrow().lifted_again.set(true);
            self.solve_obligations()?;
            if self.default_local_rests(false)? {
                self.solve_obligations()?;
            }
            self.check_motives_and_assume_goals()?;
            let drafts = std::mem::take(&mut *self.attempt.drafts.borrow_mut());
            others.extend(numbered_as(lifted, &resolved));
            lifted = drafts_places(owner, &drafts);
            let batch = self.resolve_batch(owner, drafts, join, &others, reach)?;
            joined.extend(batch.0);
            resolved = batch.1;
        }
        Ok(joined)
    }

    /// The motive checks left for lifting ([`Draft::motive_later`]), now
    /// that what the `match`es' alternatives worked out is known, then the
    /// open goals' assumptions.
    ///
    /// A motive, or an open goal's hypotheses, may mention a lifted proof
    /// not declared yet (a recursive call's in a generalised scrutinee,
    /// `match down k with` in a `decreasing` body, whose equation holds the
    /// call). Meanwhile each such proof (and each proof it mentions) stands
    /// for itself, as written, and only those solutions are taken back
    /// after. Which proof doesn't matter to a motive or a goal (rule I). A
    /// proof holding an open goal stands for itself once the goal is assumed,
    /// so the goals that can be are assumed first, and again after each round
    /// of proofs, whose standing may let a goal that mentions them be stated
    /// (`ys.getLt (xs.getLt a [ok := ?]) [ok := ?]`); one holding a goal that
    /// can't be is left as it is. One holding a `match` not lifted yet stands
    /// with the `match` as its draft's call, and if a motive then can't be
    /// checked, the attempt fails and the next has the `match` admitted
    /// early, with the proofs in it (`Elaborator::preadmit`).
    fn check_motives_and_assume_goals(&mut self) -> Result<()> {
        let mut stood = Vec::new();
        let checked = (|| {
            loop {
                if self.pending_goals() > 0 {
                    self.assume_goals();
                }
                let before = stood.len();
                self.stand_proofs(&mut stood)?;
                if stood.len() == before || self.pending_goals() == 0 {
                    break;
                }
            }
            let drafts = self.attempt.drafts.borrow();
            for d in drafts.iter().filter(|d| d.motive_later) {
                crate::matching::check_motive_when_lifted(self, d)?;
            }
            Ok(())
        })();
        if checked.is_ok() {
            self.assume_goals();
        }
        if !stood.is_empty() {
            self.metas().take_back(&stood);
            // Folds worked out with the stand-ins in place (`around`).
            self.decl.arounds.borrow_mut().clear();
        }
        checked
    }

    /// The drafts whose motive check left for lifting ([`Draft::motive_later`])
    /// passes with the lifted proofs it mentions standing for themselves, as
    /// at the end of the body ([`Self::check_motives_and_assume_goals`]), by
    /// frozen metavariable.
    pub(crate) fn motives_with_proofs(&mut self) -> Result<HashSet<usize>> {
        let mut stood = Vec::new();
        self.decl.arounds.borrow_mut().clear();
        let checked = self.stand_proofs(&mut stood).and_then(|()| {
            let mut hold = HashSet::default();
            let drafts = self.attempt.drafts.borrow();
            for d in drafts.iter().filter(|d| d.motive_later) {
                match crate::matching::check_motive_when_lifted(self, d) {
                    Ok(()) => {
                        hold.insert(d.meta);
                    }
                    Err(e) if crate::undo::fatal(&e) => return Err(e),
                    Err(_) => {}
                }
            }
            Ok(hold)
        });
        self.metas().take_back(&stood);
        // Folds worked out with the stand-ins in place (`around`).
        self.decl.arounds.borrow_mut().clear();
        checked
    }

    /// One round of [`Self::check_motives_and_assume_goals`]: has each
    /// lifted proof mentioned that can, and doesn't yet, stand for itself,
    /// adding its metavariable to `stood`.
    fn stand_proofs(&self, stood: &mut Vec<usize>) -> Result<()> {
        let drafts = self.attempt.drafts.borrow();
        for m in self.mentioned_proofs(&drafts)? {
            let Some(d) = drafts.iter().find(|d| d.meta == m && !stood.contains(&m)) else {
                continue;
            };
            // A `match` in the proof, drafted but not lifted yet, stays
            // as its frozen metavariable's call; an open goal can't.
            let keep = |m: usize| self.attempt.store.meta_frozen(m) && !self.is_goal(m);
            let proof = match self.proof_in_spine(d, &keep) {
                Ok(proof) => proof,
                Err(e) if crate::undo::fatal(&e) => return Err(e),
                Err(_) => continue,
            };
            self.metas()
                .solve_meta(d.meta, self.spine_lambdas(d, proof)?);
            stood.push(d.meta);
        }
        Ok(())
    }

    /// The lifted proofs that the motives checked at lifting mention (in
    /// their scrutinees, goals or the types in scope), or that the open
    /// goals do (in their hypotheses or targets), and the lifted proofs
    /// those mention in turn, by frozen metavariable.
    pub(crate) fn mentioned_proofs(&self, drafts: &[Draft]) -> Result<BTreeSet<usize>> {
        let proofs: HashSet<usize> = drafts.iter().filter(|d| d.proof).map(|d| d.meta).collect();
        let mut found = BTreeSet::new();
        let goals = self.goals.borrow().pending.clone();
        if proofs.is_empty() || (goals.is_empty() && !drafts.iter().any(|d| d.motive_later)) {
            return Ok(found);
        }
        let frozen = |m: usize| self.attempt.store.meta_frozen(m);
        let g = &self.ev();
        let note = |t: &Term, depth: usize, found: &mut BTreeSet<usize>| -> Result<()> {
            match self.zonk_keeping(t, depth, &frozen) {
                Ok(t) => {
                    let mut ms = BTreeSet::new();
                    metas(&t, &mut ms);
                    found.extend(ms.into_iter().filter(|m| proofs.contains(m)));
                    Ok(())
                }
                Err(e) if crate::undo::fatal(&e) => Err(e),
                Err(_) => Ok(()),
            }
        };
        for d in drafts.iter().filter(|d| d.motive_later) {
            let n = d.env.len();
            for t in &d.extra {
                note(t, d.base, &mut found)?;
            }
            note(&d.goal, n, &mut found)?;
            for ty in &d.types {
                note(&quote_folded(g, n, ty)?, n, &mut found)?;
            }
        }
        for p in goals
            .iter()
            .filter(|p| self.attempt.store.meta_solution(p.meta).is_none())
        {
            for v in p.applied.iter().map(|(_, ty, _)| ty).chain([&p.target]) {
                note(&quote_folded(g, p.level, v)?, p.level, &mut found)?;
            }
        }
        // A proof standing for itself needs the proofs in it to as well.
        let mut work: Vec<usize> = found.iter().copied().collect();
        while let Some(m) = work.pop() {
            let Some(d) = drafts.iter().find(|d| d.meta == m) else {
                continue;
            };
            let mut inner = BTreeSet::new();
            note(&d.body, d.env.len(), &mut inner)?;
            for m in inner {
                if found.insert(m) {
                    work.push(m);
                }
            }
        }
        Ok(found)
    }

    /// Resolves the drafts made while elaborating the type of the
    /// declaration `owner`, admitting each at once (it can't refer to the
    /// declaration, which isn't declared yet), and notes how many `match`es
    /// each prefix had, for the body's to be numbered after them (§2.4).
    /// Numbered from 1 each time the type is elaborated, `ty`.
    pub(crate) fn lift_signature(&mut self, owner: &str, ty: &Term) -> Result<()> {
        self.decl.signature_matches.remove(owner);
        self.resume_before_lifting()?;
        if self.attempt.drafts.borrow().is_empty() {
            return Ok(());
        }
        self.solve_obligations()?;
        // A signature has no lifted proofs ([`lift_proof`]) to stand in.
        for d in self
            .attempt
            .drafts
            .borrow()
            .iter()
            .filter(|d| d.motive_later)
        {
            crate::matching::check_motive_when_lifted(self, d)?;
        }
        let drafts = std::mem::take(&mut *self.attempt.drafts.borrow_mut());
        let mut counts: HashMap<String, usize> = HashMap::default();
        for prefix in match_prefixes(owner, &drafts).into_iter().flatten() {
            *counts.entry(prefix).or_default() += 1;
        }
        self.resolve_batch(owner, drafts, false, &[], Reach::Named(Some(ty)))?;
        self.decl
            .signature_matches
            .insert(owner.to_string(), counts);
        Ok(())
    }

    /// Resolves `drafts` together (see the module's documentation): the
    /// helpers to admit with the owner, and what each draft became. The
    /// `match`es are numbered among `others` too ([`keys`]). `reach` says
    /// which helpers a `match` may turn out to be ([`Self::reuse_helper`]).
    pub(crate) fn resolve_batch(
        &mut self,
        owner: &str,
        drafts: Vec<Draft>,
        join: bool,
        others: &[Numbered],
        reach: Reach,
    ) -> Result<Batch> {
        let outer = self.decl.read_backs.replace(Some(ReadBacks::default()));
        let batch = self.resolve_batch_reading_back(owner, drafts, join, others, reach);
        *self.decl.read_backs.borrow_mut() = outer;
        batch
    }

    fn resolve_batch_reading_back(
        &mut self,
        owner: &str,
        mut drafts: Vec<Draft>,
        join: bool,
        others: &[Numbered],
        reach: Reach,
    ) -> Result<Batch> {
        self.decl.arounds.borrow_mut().clear();
        let keys = keys(
            owner,
            &drafts,
            self.decl.signature_matches.get(owner),
            others,
            &self.decl.preadmitted.borrow().marks.taken,
        );
        let index: HashMap<usize, usize> = drafts
            .iter()
            .enumerate()
            .map(|(i, d)| (d.meta, i))
            .collect();
        let in_batch = |m: usize| index.contains_key(&m);
        let (ordered, called) = self.captures(&drafts, &index)?;
        // Which drafts each one calls (in its body, type or captures' types),
        // or its call passes (a lifted proof in a `match`'s scrutinee, which
        // must be declared before the call is made).
        let mut calls: Vec<Vec<usize>> = Vec::new();
        for (mut found, d) in called.into_iter().zip(&drafts) {
            for t in &d.extra {
                metas(t, &mut found);
            }
            calls.push(found.iter().filter_map(|m| index.get(m).copied()).collect());
        }
        let mut joined: Vec<(DefId, Term)> = Vec::new();
        let mut joined_ids = HashSet::default();
        let mut resolved: Vec<Option<Resolved>> = (0..drafts.len()).map(|_| None).collect();
        let mut reusing = Reusing {
            reach,
            found: None,
            made: Vec::new(),
        };
        // Tarjan's components come after the components they call.
        for mut component in crate::module::tarjan(&calls) {
            component.sort_unstable();
            // A helper with facts is made afresh: its call passes them.
            if let [i] = component[..]
                && !self.wants_facts(&drafts[i])
                && let Some((id, args)) =
                    self.reuse_helper(owner, &drafts, i, &ordered[i], &in_batch, &mut reusing)?
            {
                let d = &drafts[i];
                self.solve_with_call(d, id, args)?;
                // One a proof tactic made of the same body doesn't say what
                // it matches: the `match` does.
                if reusing.made.contains(&id)
                    && !self.tables.match_columns.contains_key(&id)
                    && let Some(columns) = columns_taken(d, &ordered[i])
                {
                    (self.tables.match_columns).insert(&self.session.owners, id, Rc::new(columns));
                }
                // Nothing goes to the kernel, so the comparisons waiting for
                // it wait for the end of the body (`check_settled_awaiting`).
                resolved[i] = Some(Resolved {
                    id,
                    key: keys[i].clone(),
                    captures: ordered[i]
                        .iter()
                        .map(|&l| (l, capture_kind(d, l), d.names[l].clone()))
                        .collect(),
                });
                continue;
            }
            if let [i] = component[..]
                && drafts[i].proof
                && self.inline_proof(&drafts[i], &ordered[i], &joined_ids)?
            {
                continue;
            }
            let mut members = Vec::new();
            // The members lifted with facts ([`MarkRetries`]), with their
            // marked captures.
            let mut facts: HashMap<usize, Vec<Marked>> = HashMap::default();
            for &i in &component {
                let d = &drafts[i];
                // A frozen metavariable left in its type is a member of its
                // own component, not declared yet.
                let mut unfinished = BTreeSet::new();
                let kept = self.parts(d, &ordered[i], &in_batch, false)?;
                metas(&kept.0, &mut unfinished);
                if !unfinished.is_empty() {
                    return Err(Diagnostic::error(
                        "E-MUTUAL-SIGNATURE",
                        format!(
                            "{}'s type refers to a local definition defined together with it",
                            described(d)
                        ),
                    )
                    .with_label(d.span, "here")
                    .with_note(
                        "a definition's type can only mention finished definitions, and the \
                         ones it calls and that call it aren't finished until it is",
                    ));
                }
                // With no metavariable left in the type or the call's
                // arguments, keeping the batch's unsolved ones kept none:
                // the parts are what keeping none gives, so they aren't
                // worked out again (the type can be large).
                for (arg, _) in &kept.2 {
                    metas(arg, &mut unfinished);
                }
                let (ty, _, args) = if unfinished.is_empty() {
                    kept
                } else {
                    self.parts(d, &ordered[i], &|_| false, false)?
                };
                let ty = self.literal_projections_computed(ty)?;
                // The kernel would refuse a type that mentions a definition
                // still pending (the owner, or a helper that calls it): say
                // so before declaring this one, so it records no refusal.
                if let Some(pending) =
                    defs(&ty).find(|&p| self.kernel.def(p).state() == State::Pending)
                {
                    let name = crate::scope::display(self.kernel.def(pending).name());
                    return Err(mutual_signature(
                        d,
                        &described(d),
                        &format!(
                            "the kernel's reason: this refers to `{name}`, which isn't finished"
                        ),
                    ));
                }
                let (ty, args) = if self.wants_facts(d) {
                    let marked = self.marked_captures(d, &ordered[i])?;
                    let (ty, args, _) =
                        self.with_facts(d, &keys[i], &ordered[i], (ty, args), &marked)?;
                    if !marked.is_empty() {
                        facts.insert(i, marked);
                    }
                    (ty, args)
                } else {
                    (ty, args)
                };
                let id = match self.declare_helper(d, &keys[i], &ty) {
                    Ok(id) => id,
                    Err(e) => {
                        // A lifted proof's statement may be well-formed
                        // only under the marks (SW-7352).
                        if d.proof {
                            self.note_refused(d, &ordered[i], &e)?;
                        }
                        return Err(e);
                    }
                };
                if d.local.as_ref().is_some_and(|l| l.tailrec) {
                    kernel::mark_tailrec(&mut self.kernel, id);
                }
                // Opaque with its owner's `unfolding` clause, if it has one
                // (`opaque.rs`).
                self.opaque_helper(id);
                if let Some(sealed) = &d.unfolding {
                    let mut list = self.kernel.def(id).unfolding().to_vec();
                    list.extend(
                        sealed
                            .iter()
                            .filter(|s| !list.contains(s))
                            .collect::<Vec<_>>(),
                    );
                    kernel::mark_opaque(&mut self.kernel, id);
                    kernel::set_unfolding(&mut self.kernel, id, &list);
                }
                if let Some(update) = &d.update {
                    let shown = self.update_shown(d, &ordered[i], update);
                    if let Some(shown) = shown {
                        self.tables
                            .update_shown
                            .insert(&self.session.owners, id, Rc::new(shown));
                    }
                }
                self.solve_with_call(d, id, args)?;
                if let Some(item) = self.unit.module.item {
                    self.unit.module.note_def(id, item);
                }
                match &d.local {
                    Some(local) => {
                        // One lifted again, by a later attempt that didn't
                        // find it admitted early (never one with facts, nor
                        // one of a batch that failed), replaces the earlier.
                        (self.decl.local_helpers).retain(|(key, _, _)| *key != local.key);
                        self.decl
                            .local_helpers
                            .push((local.key.clone(), id, local.whole));
                        self.attempt.store.print_labels.borrow_mut().push(
                            stitchwort_core::globals::PrintLabel {
                                head: Term::Def(id),
                                name: local.name.as_str().into(),
                                levels: ordered[i].clone(),
                                defaults: None,
                                method: local.method,
                            },
                        );
                    }
                    None => self.tables.lifted.push((id, d.span)),
                }
                if let Some(columns) = columns_taken(d, &ordered[i]) {
                    (self.tables.match_columns).insert(&self.session.owners, id, Rc::new(columns));
                }
                members.push((i, id));
            }
            let mut bodies = Vec::new();
            for &(i, id) in &members {
                let (_, lam, _) = self.parts(&drafts[i], &ordered[i], &|_| false, true)?;
                // A helper with facts runs its own body: a run body or twin
                // would be checked, or called, where no mark holds.
                if let Some(marked) = facts.get(&i) {
                    bodies.push((id, self.facts_body(lam, &ordered[i], marked)?));
                    continue;
                }
                bodies.push((id, lam));
                if let Some(run) = self.run_body(&drafts[i], &ordered[i])? {
                    self.decl.pending_run_bodies.push((id, run));
                }
            }
            let ids: HashSet<DefId> = members.iter().map(|(_, id)| *id).collect();
            let pending = bodies.iter().find_map(|(_, body)| {
                defs(body).find(|d| {
                    !ids.contains(d)
                        && (joined_ids.contains(d) || self.kernel.def(*d).state() == State::Pending)
                })
            });
            for &(i, id) in &members {
                let d = &drafts[i];
                resolved[i] = Some(Resolved {
                    id,
                    key: keys[i].clone(),
                    captures: ordered[i]
                        .iter()
                        .map(|&l| (l, capture_kind(d, l), d.names[l].clone()))
                        .collect(),
                });
            }
            if join && let Some(called) = pending {
                let called = self.name_waited_for(called, owner);
                let why = waits_for(&called, &self.relative_to_root(owner));
                let locals = (members.iter()).filter_map(|(i, _)| drafts[*i].local.as_ref());
                (self.decl.locals_waiting)
                    .extend(locals.map(|local| (local.name.clone(), called.clone())));
                let matches = (members.iter()).filter(|(i, _)| drafts[*i].local.is_none());
                (self.decl.matches_waiting).extend(matches.map(|(_, id)| (*id, why.clone())));
                joined_ids.extend(ids);
                joined.extend(bodies);
            } else {
                let in_group = |span: Span| {
                    innermost_draft(&drafts, span).is_some_and(|i| component.contains(&i))
                };
                self.check_settled_awaiting(&ids, &in_group)?;
                self.check_kept_motives()?;
                if let Err(e) = kernel::define_group(&mut self.kernel, &self.tables, &bodies) {
                    let mut noted = false;
                    for &(i, _) in &members {
                        noted |= self.note_refused(&drafts[i], &ordered[i], &e)?;
                    }
                    let e = self.explain_lifted(e);
                    // A refused local definition isn't one that the attempt
                    // with the marks kept, if it succeeds, names.
                    if noted {
                        (self.decl.local_helpers).retain(|(_, id, _)| !ids.contains(id));
                    }
                    return Err(e);
                }
                // The drafts' solutions were read while these had no bodies.
                self.attempt.store.metas_taken_back();
                for (_, id) in &members {
                    self.opaque_helper_admitted(*id);
                }
                self.set_run_bodies()?;
                // Mutually recursive helpers each reach every other, so
                // each twin takes the `let`s any of them uses, whichever
                // is made first. Like a twin, what can't be worked out
                // only leaves calls unrouted.
                let mut group = Vec::new();
                if members.len() > 1 {
                    for &(i, _) in &members {
                        match self.lets_used(&drafts[i]) {
                            Ok(lets) => group.extend(lets),
                            Err(e) if crate::undo::fatal(&e) => return Err(e),
                            Err(_) => {}
                        }
                    }
                }
                let ids: Vec<DefId> = members.iter().map(|(_, id)| *id).collect();
                for &(i, id) in &members {
                    if facts.contains_key(&i) {
                        continue;
                    }
                    if let Err(e) = self.capture_seeds(&drafts[i], id, &ordered[i])
                        && crate::undo::fatal(&e)
                    {
                        return Err(e);
                    }
                    self.run_twin(&drafts[i], &keys[i], id, &ordered[i], &group, &ids)?;
                }
                reusing.made.extend(members.iter().map(|(_, id)| *id));
            }
            // The body is the helper's now, and as large. Until the helpers
            // that could be reused are known, they are looked for in every
            // draft's ([`Self::reusable_helpers`]).
            if reusing.found.is_some() || matches!(reach, Reach::Batch) {
                for &i in &component {
                    drafts[i].body = Term::Refl;
                }
            }
        }
        debug_assert!(
            (resolved.iter().zip(&drafts)).all(|(r, d)| r.is_some() || d.proof),
            "every component is resolved"
        );
        self.decl.arounds.borrow_mut().clear();
        Ok((joined, resolved))
    }

    /// A lifted proof ([`Draft::proof`]) whose theorem can't be declared
    /// on its own: its statement, or what it captures, mentions a definition
    /// not finished yet (the owner itself, in `f (Succ k) := less (f k + 1)
    /// (f k) arithmetic`), or its proof does, and a theorem in the owner's
    /// group would put the proof back into the group's hash. Also one that
    /// captures a `decreasing` step's `%rec` (a statement about a recursive
    /// call's result, as in Ackermann's outer call): the generated
    /// `%respects` and `%irrel` pass the step other `%rec`s, under which a
    /// proof as written still checks, its type being inferred afresh, but a
    /// theorem's statement, fixed to one `%rec`, doesn't. And one that `auto`
    /// solved with a variable, which mentions nothing. And one that holds
    /// only through a value's marks ([`crate::literal_facts::uses_marks`]),
    /// which the theorem's plain variable lacks, or whose theorem the kernel
    /// refused on an earlier attempt while such marks were in scope
    /// ([`MarkRetries::proofs_in_place`]). It stays where it was written
    /// instead, the term it was before lifting. Says whether it did.
    fn inline_proof(&self, d: &Draft, ordered: &[usize], joined: &HashSet<DefId>) -> Result<bool> {
        let proof = self.proof_in_spine(d, &|_| false)?;
        let rec = ordered
            .iter()
            .any(|&l| d.names[l].to_string() == crate::decreasing::REC);
        // A proof from a catch-all arm's marks (`literal_facts`) holds only
        // where the marks are, not in a theorem that sees a plain variable.
        let marked = crate::literal_facts::uses_marks(&self.ev(), &proof)
            || (self.decl.preadmitted.borrow().marks)
                .proofs_in_place
                .contains(&d.span);
        if !rec && !marked && !matches!(proof.strip_loc(), Term::Var(_)) {
            let (ty, lam, _) = self.parts(d, ordered, &|_| false, true)?;
            let unfinished = |t: &Term| {
                defs(t).any(|p| joined.contains(&p) || self.kernel.def(p).state() == State::Pending)
            };
            if !unfinished(&ty) && !unfinished(&lam) {
                return Ok(false);
            }
        }
        self.solve_with_head(d, proof, Vec::new())?;
        Ok(true)
    }

    /// A lifted proof's term as written, in its frozen metavariable's
    /// spine, as [`Self::parts`] puts a call's arguments: a proof's draft
    /// adds no variables of its own. The unsolved metavariables `keep`
    /// allows are left in place.
    fn proof_in_spine(&self, d: &Draft, keep: &dyn Fn(usize) -> bool) -> Result<Term> {
        let base = d.base;
        let proof = self.unrefine_call(d, &d.body, base, keep)?;
        let spine = spine(&d.env[..base], &d.lets);
        let s = spine.len();
        replace(
            &self.ev(),
            &proof,
            base,
            &|l| match spine.iter().position(|v| *v == l) {
                Some(p) => Ok(Term::Var(s - 1 - p)),
                None => Err(Diagnostic::error(
                    "E-MALFORMED",
                    "internal error: a proof left in place uses a variable outside its context",
                )),
            },
        )
    }

    /// `term`, in `d`'s frozen metavariable's spine, under a lambda for each
    /// variable of it: the metavariable's solution.
    fn spine_lambdas(&self, d: &Draft, mut term: Term) -> Result<Value> {
        for _ in 0..spine(&d.env[..d.base], &d.lets).len() {
            term = Term::Lam(
                "x".into(),
                Icit::Explicit,
                Rc::new(term),
                ProofMark::Unknown,
            );
        }
        Ok(eval(&self.ev(), &[], &term)?)
    }

    /// Solves `d`'s frozen metavariable with the call of helper `id` with
    /// `args`, under a lambda for each variable of its spine.
    fn solve_with_call(&self, d: &Draft, id: DefId, args: Vec<Arg>) -> Result<()> {
        self.solve_with_head(d, Term::Def(id), args)
    }

    /// [`Self::solve_with_call`], with `head` applied to `args`.
    fn solve_with_head(&self, d: &Draft, head: Term, args: Vec<Arg>) -> Result<()> {
        let mut call = head;
        for (arg, icit) in args {
            call = Term::app_icit(call, arg, icit);
        }
        let s = spine(&d.env[..d.base], &d.lets).len();
        self.metas()
            .lifted_calls
            .borrow_mut()
            .insert(d.meta, (s, Rc::new(call.clone()), false));
        self.metas()
            .solve_meta(d.meta, self.spine_lambdas(d, call)?);
        Ok(())
    }

    /// The helper `drafts[i]`, a `match` with captures `ordered`, already
    /// is, with its call's arguments, if there is one: a final helper with
    /// the same type and body, among those `reusing` reaches ([`Reach`]).
    /// So a `match` written again, in a proof about the definition it is
    /// in, is that definition's own
    /// (docs/proposals/clause-lambdas-in-proofs.md, option A). The
    /// comparison is exact, apart from names and source locations: the
    /// kernel then checks the call like any other. Of several, the one
    /// admitted first, whatever order the source names them in. A draft
    /// not finished but for the batch's other drafts (`in_batch`) is none,
    /// and so is one whose terms can't be worked out: it is made as usual,
    /// which says why.
    fn reuse_helper(
        &self,
        owner: &str,
        drafts: &[Draft],
        i: usize,
        ordered: &[usize],
        in_batch: &dyn Fn(usize) -> bool,
        reusing: &mut Reusing,
    ) -> Result<Option<(DefId, Vec<Arg>)>> {
        let d = &drafts[i];
        // Owned by a declaration with an `unfolding` clause, a helper is
        // opaque with the owner's own list.
        if d.local.is_some()
            || d.update.is_some()
            || d.proof
            || self.decl.owner_unfolding.borrow().is_some()
        {
            return Ok(None);
        }
        let Reusing { reach, found, made } = reusing;
        let reusable = match found {
            Some(found) => found,
            None => found.insert(match *reach {
                Reach::Batch => Vec::new(),
                Reach::Named(seen) => self.reusable_helpers(owner, drafts, seen),
            }),
        };
        if made.is_empty() && reusable.is_empty() {
            return Ok(None);
        }
        let finished = |parts: Result<Parts>| match parts {
            Ok(parts) => {
                let (ty, body, args) = &parts;
                let open = |t: &Term| {
                    t.subterms().any(
                        |(t, _)| matches!(t, Term::Meta(m) if *m != stitchwort_core::value::ELIDED),
                    )
                };
                let open = open(ty) || open(body) || args.iter().any(|(a, _)| open(a));
                Ok((!open).then_some(parts))
            }
            Err(e) if crate::undo::fatal(&e) => Err(e),
            Err(_) => Ok(None),
        };
        let Some((ty, _, args)) = finished(self.parts(d, ordered, in_batch, false))? else {
            return Ok(None);
        };
        let mut same_type: Vec<DefId> = (made.iter().chain(reusable.iter()).copied())
            .filter(|&id| {
                let def = self.kernel.def(id);
                def.state() == State::Final
                    && !def.opaque()
                    && stitchwort_core::value::same_term(def.ty(), &ty)
            })
            .collect();
        if same_type.is_empty() {
            return Ok(None);
        }
        same_type.sort_unstable();
        let Some((_, body, _)) = finished(self.parts(d, ordered, in_batch, true))? else {
            return Ok(None);
        };
        same_type.retain(|&id| {
            (self.kernel.def(id).computing_body())
                .is_some_and(|b| stitchwort_core::value::same_term(b, &body))
        });
        // The equations of the declaration and `walk` read which parameters
        // a `match` is on ([`MatchColumns`]), which a helper that a proof
        // tactic made doesn't say. One of this batch is told it
        // ([`Elaborator::resolve_batch_reading_back`]); another declaration's isn't used for a `match`.
        let found = if columns_taken(d, ordered).is_some() {
            let says = |id: &DefId| self.tables.match_columns.contains_key(id);
            (same_type.iter().find(|id| says(id)))
                .or_else(|| same_type.iter().find(|id| made.contains(id)))
        } else {
            same_type.first()
        };
        Ok(found.map(|&id| (id, args)))
    }

    /// The lifted `match`es of the definitions the declaration `owner`
    /// refers to in its type, in `seen` (its body or type, as elaborated so
    /// far), and those `drafts` refer to (and their contexts' `let`s), with
    /// the lifted `match`es those call in turn. A helper of a theorem other
    /// than `owner` is left out: it is part of a proof, private to it
    /// (D3736), and a cached namespace's interface leaves it out.
    fn reusable_helpers(&self, owner: &str, drafts: &[Draft], seen: Option<&Term>) -> Vec<DefId> {
        let mut roots: Vec<DefId> = seen.into_iter().flat_map(defs).collect();
        if let Some((crate::Global::Def(id), _)) = self.scope.get(owner) {
            roots.extend(defs(self.kernel.def(id).ty()));
        }
        for d in drafts {
            roots.extend(defs(&d.body).chain(defs(&d.goal)));
            for l in d.lets.iter().flatten() {
                roots.extend(defs(&l.value));
            }
        }
        let mut visited: HashSet<DefId> = HashSet::default();
        let mut out = Vec::new();
        let mut walk: Vec<DefId> = Vec::new();
        for root in roots {
            if !visited.insert(root) {
                continue;
            }
            if self.is_reusable_match(root, owner) {
                out.push(root);
            } else if self.kernel.def(root).theorem() {
                continue;
            }
            walk.push(root);
        }
        // Only lifted `match`es are walked into beyond the roots.
        while let Some(id) = walk.pop() {
            let Some(body) = self.kernel.def(id).computing_body().cloned() else {
                continue;
            };
            for d in defs(&body) {
                if visited.insert(d) && self.is_reusable_match(d, owner) {
                    out.push(d);
                    walk.push(d);
                }
            }
        }
        out
    }

    /// Whether `id` is a final lifted `match` that isn't part of the proof
    /// of a theorem other than `owner`.
    fn is_reusable_match(&self, id: DefId, owner: &str) -> bool {
        let def = self.kernel.def(id);
        if def.state() != State::Final || !is_match(def.path()) {
            return false;
        }
        let key = self.def_key(id);
        // The definitions it is inside, innermost first: lifted `match`es
        // and local definitions, then the declaration.
        let mut end = key.len();
        while let Some(dot) = key[..end].rfind('.') {
            let prefix = &key[..dot];
            end = dot;
            let Some((crate::Global::Def(outer), _)) = self.scope.get(prefix) else {
                // A lifted `match` isn't in scope.
                if is_match(prefix) {
                    continue;
                }
                return false;
            };
            if self.kernel.def(outer).theorem() {
                return prefix == owner;
            }
            if !self.tables.helper_keys.contains_key(prefix) {
                return true;
            }
        }
        false
    }

    /// How a call of an update's helper, which takes `captures`, is shown
    /// (`Def::update_shown`); `None` if the update's variables can't all be
    /// written in the helper's parameters.
    fn update_shown(
        &self,
        draft: &Draft,
        captures: &[usize],
        update: &UpdateDraft,
    ) -> Option<UpdateShown> {
        let in_helper = |level: usize| self.in_helper(draft, captures, level).ok();
        let fields = update
            .fields
            .iter()
            .map(|(field, level)| Some((field.clone(), in_helper(*level)?)))
            .collect::<Option<Vec<_>>>()?;
        Some(UpdateShown {
            params: captures.len(),
            base: in_helper(update.base)?,
            fields,
        })
    }

    /// The variable at `level` of `draft`'s context as a term in the
    /// parameters of its helper, which takes `captures`: a captured variable
    /// is its parameter, and a `let` the helper re-creates is its value.
    fn in_helper(&self, draft: &Draft, captures: &[usize], level: usize) -> Result<Term> {
        let params = captures.len();
        // The variable itself, or one the `match` added that the call
        // passes it for (a scrutinee bound by a `let`).
        let passes_it = |c: usize| {
            c == level
                || (c >= draft.base
                    && level < draft.base
                    && matches!(draft.extra[c - draft.base].strip_loc(),
                        Term::Var(ix) if draft.base - 1 - ix == level))
        };
        if let Some(position) = captures.iter().position(|&c| passes_it(c)) {
            return Ok(Term::Var(params - 1 - position));
        }
        let Some(def) = draft.lets.get(level).and_then(Option::as_ref) else {
            return Err(Diagnostic::error(
                "E-MALFORMED",
                "internal error: an update's variable is neither captured nor a `let`",
            ));
        };
        let value = self.unrefine_let(draft, level, &def.value, &|_| false)?;
        replace(&self.ev(), &value, draft.env.len(), &|l| {
            self.in_helper(draft, captures, l)
        })
    }

    /// A helper's type `ty`, computed again if it reads a field of a record
    /// written out (`(.id).get r`, whose `.id` is the record `FieldOf`
    /// makes). The kernel refuses such a type, since it can't infer the
    /// type of a constructor with parameters. The type is one when a queued
    /// check's term (`queue.rs`) went into the goal in place of its
    /// placeholder: the goal was read back with the placeholder's arguments
    /// unread, and `parts` puts the term around them without computing.
    /// Any other type is returned as it is.
    fn literal_projections_computed(&self, ty: Term) -> Result<Term> {
        let g = &self.ev();
        let refused = ty.subterms().any(|(t, _)| {
            matches!(t, Term::Proj(_, _, record)
                if matches!(record.strip_loc(), Term::Ctor(d, _, _) if !g.data(*d).params().is_empty()))
        });
        if !refused {
            return Ok(ty);
        }
        Ok(quote_folded(g, 0, &eval(g, &[], &ty)?)?)
    }

    /// Declares the helper for `draft`, of type `ty`, as `key`.
    fn declare_helper(&mut self, draft: &Draft, key: &str, ty: &Term) -> Result<DefId> {
        let name = crate::scope::display(key).to_string();
        let theorem = draft.proof || draft.local.as_ref().is_some_and(|l| l.theorem);
        let what = described(draft);
        // Everything in the type was elaborated and checked where it was
        // written, except what generalising a scrutinee changed: if the
        // kernel refuses it, that's why (§4.4).
        kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &name.into(),
            ty,
            theorem,
            false,
            draft.span,
        )
        .map_err(|d| {
            if crate::undo::fatal(&d) {
                return d;
            }
            if let Some(reason) = std::iter::once(&d.message)
                .chain(d.labels.iter().map(|l| &l.message))
                .find(|m| m.contains("which isn't finished"))
            {
                return mutual_signature(draft, &what, &format!("the kernel's reason: {reason}"));
            }
            if draft.local.is_some() {
                return d;
            }
            self.decl.last_check.note_refused(draft.span);
            if let Some(split) = crate::cases::refused_split(self, draft, &d) {
                return split;
            }
            if draft.proof {
                return Diagnostic::match_motive(
                    "this proof can't be made a theorem of its own: the statement it would \
                     have there is ill-formed",
                )
                .with_label(draft.span, "this proof")
                .with_note(format!("the kernel's reason: {}", d.message))
                .with_note(
                    "a proof inside a program is checked as a theorem that takes the \
                     variables in scope as parameters",
                );
            }
            Diagnostic::match_motive(
                "this `match` can't be given a type: generalising its scrutinee makes the types \
                 it depends on ill-formed",
            )
            .with_label(draft.span, "this `match`")
            .with_note(format!("the kernel's reason: {}", d.message))
            .with_note(
                "a top-level helper with a written signature can always do what this \
                     `match` would: define one and call it",
            )
        })
    }

    /// `term` (in `draft`'s context, of `depth` variables) with solved
    /// metavariables substituted in, and the variables a case split replaced
    /// by a constructor replaced by it: the helper takes the constructor's
    /// fields instead. Unsolved metavariables are an error, except those
    /// `keep` allows.
    ///
    /// For a type: a `let`'s variable, whose slot holds its value, is
    /// replaced by that value too (types are erased, so this costs nothing
    /// when running; a type quoted from a value never mentions one anyway).
    fn unrefine(
        &self,
        draft: &Draft,
        term: &Term,
        depth: usize,
        keep: &dyn Fn(usize) -> bool,
    ) -> Result<Term> {
        self.unrefine_as(draft, term, depth, keep, false)
    }

    /// [`Elaborator::unrefine`] for what the call passes: a `let`'s variable
    /// stays a variable, since the frozen metavariable's spine includes the
    /// `let`s in scope ([`spine`]), so the call shares the value the owner
    /// computed instead of computing it again.
    fn unrefine_call(
        &self,
        draft: &Draft,
        term: &Term,
        depth: usize,
        keep: &dyn Fn(usize) -> bool,
    ) -> Result<Term> {
        self.unrefine_as(draft, term, depth, keep, true)
    }

    fn unrefine_as(
        &self,
        draft: &Draft,
        term: &Term,
        depth: usize,
        keep: &dyn Fn(usize) -> bool,
        lets: bool,
    ) -> Result<Term> {
        self.unrefine_before(draft, term, depth, keep, lets, depth)
    }

    /// `term`, a part of the `let` at `level` of `draft`'s context (its
    /// type or value, in the first `level` variables), unrefined as
    /// [`Elaborator::unrefine_call`] does, as a term in the whole context: a
    /// case split after the `let` may have replaced a variable it uses by a
    /// constructor whose fields are bound after the `let`. Solutions are
    /// folded back only to the `let`s before it.
    fn unrefine_let(
        &self,
        draft: &Draft,
        level: usize,
        term: &Term,
        keep: &dyn Fn(usize) -> bool,
    ) -> Result<Term> {
        let n = draft.env.len();
        let term = term.shift(&self.ev(), n - level, 0)?;
        self.unrefine_before(draft, &term, n, keep, true, level)
    }

    /// [`Elaborator::unrefine_as`], folding solutions back only to the
    /// `let`s at levels before `before`.
    fn unrefine_before(
        &self,
        draft: &Draft,
        term: &Term,
        depth: usize,
        keep: &dyn Fn(usize) -> bool,
        lets: bool,
        before: usize,
    ) -> Result<Term> {
        let _scope = stitchwort_core::open_counts::scope("lift unrefine");
        // Which of the draft's own terms this is, if it is one.
        let which = if std::ptr::eq(term, &draft.body) {
            Some(false)
        } else if std::ptr::eq(term, &draft.goal) {
            Some(true)
        } else {
            None
        };
        let trail = (
            self.metas().meta_epoch.get(),
            self.metas().meta_trail.borrow().len(),
        );
        let key = which.map(|goal| (draft.meta, goal, depth, lets, before));
        if let Some(key) = &key
            && let Some(Some(t)) = (self.decl.read_backs.borrow().as_ref())
                .map(|read_backs| read_backs.get(key, trail).cloned())
        {
            return Ok(t);
        }
        let asked = std::cell::Cell::new(false);
        let keep = |m: usize| {
            asked.set(true);
            keep(m)
        };
        let t = self.unrefine_before_uncached(draft, term, depth, &keep, lets, before)?;
        if let Some(key) = key
            && !asked.get()
            && let Some(memo) = self.decl.read_backs.borrow_mut().as_mut()
        {
            memo.insert(key, trail, t.clone());
        }
        Ok(t)
    }

    fn unrefine_before_uncached(
        &self,
        draft: &Draft,
        term: &Term,
        depth: usize,
        keep: &dyn Fn(usize) -> bool,
        lets: bool,
        before: usize,
    ) -> Result<Term> {
        let g = &self.ev();
        // The obligations are solved by now (`lift`): an operator's
        // dictionary found since is projected, as `finish` does.
        self.specialise_fills()?;
        let specialised = self.specialise_operators(term, depth)?;
        let term = specialised.as_ref().unwrap_or(term);
        let t = if lets {
            let mut around = self.around(draft, depth);
            around.retain(|(slot, _, _)| *slot < before);
            self.zonk_around(term, depth, keep, &around)?
        } else {
            self.zonk_keeping(term, depth, keep)?
        };
        replace(g, &t, depth, &|l| {
            if is_var(&draft.env[l], l) || (lets && draft.lets[l].is_some()) {
                Ok(Term::Var(depth - 1 - l))
            } else {
                Ok(quote_folded(g, depth, &draft.env[l])?)
            }
        })
    }

    /// The `let`s of `draft`'s context, in its first `depth` variables, that
    /// solutions are folded back to ([`crate::unify::refold`]): each with
    /// its value's normal form, itself folded back to the ones before it.
    /// They're the same for every term of the draft until a metavariable is
    /// solved, so they're computed once ([`Arounds`]).
    fn around(&self, draft: &Draft, depth: usize) -> Vec<crate::unify::Around> {
        let _scope = stitchwort_core::open_counts::scope("lift around");
        let g = &self.ev();
        let trail = self.metas().meta_trail.borrow().len();
        let upto = depth.min(draft.lets.len());
        let mut cache = self.decl.arounds.borrow_mut();
        let (made, done, around) = cache.entry(draft.meta).or_default();
        if *made != trail {
            (*made, *done) = (trail, 0);
            around.clear();
        }
        let n = draft.env.len();
        for l in *done..upto {
            if draft.lets[l].is_some()
                && let Some((scope, normals)) = crate::unify::cheaply(g, || {
                    // A case split may have replaced a variable the value
                    // uses by a constructor whose fields are bound after the
                    // `let`: then the normal form is in a context that has
                    // them.
                    let types = |v: usize| draft.types.get(v).cloned();
                    let proof = stitchwort_core::value::mark_of_type(
                        g,
                        &draft.types[l],
                        &types,
                        n + 1_000_000,
                    )?
                    .is_proof();
                    let forms = crate::unify::value_forms(g, n, &draft.env[l], proof)?;
                    let mut free = BTreeSet::new();
                    for form in &forms {
                        uses(form, n, &|_| None, &mut free);
                    }
                    let scope = free.last().map_or(l, |&last| l.max(last + 1));
                    let mut out = Vec::new();
                    for form in forms {
                        let normal = replace(g, &form, n, &|v| Ok(Term::Var(scope - 1 - v)))
                            .map_err(|_| {
                                stitchwort_core::budget::ResourceError::Nesting(crate::check::PASS)
                            })?;
                        out.push(crate::unify::refold(g, normal, scope, around).map_err(
                            |e| match e {
                                crate::unify::ZonkError::Resource(e) => e,
                                crate::unify::ZonkError::Unsolved(_) => {
                                    unreachable!("refolding solves nothing")
                                }
                            },
                        )?);
                    }
                    Ok((scope, out))
                })
            {
                for normal in normals {
                    if crate::unify::worth_folding(g, &normal) {
                        around.push((l, scope, Rc::new(normal)));
                    }
                }
            }
            // A solution can hold the value as elaborated: an annotated
            // lambda, whose read-backs `worth_folding` doesn't fold
            // (`zonk_let` does the same). The annotation fixes its type as
            // the `let`'s.
            if let Some(def) = &draft.lets[l]
                && matches!(def.value.strip_loc(), Term::Ann(..))
                && let Ok(value) = self.zonk_keeping(&def.value, l, &|_| false)
                && let value @ Term::Ann(..) = value.strip_loc().clone()
                && !(around.iter()).any(|(slot, scope, n)| {
                    *slot == l && *scope == l && stitchwort_core::value::same_term(n, &value)
                })
            {
                around.push((l, l, Rc::new(value)));
            }
        }
        *done = (*done).max(upto);
        around
            .iter()
            .filter(|(_, scope, _)| *scope <= depth)
            .cloned()
            .collect()
    }

    /// The helper's body, unrefined, with the `let`s of the owner's context
    /// it uses re-created inside it (docs/proposals/let.md §6.1 rule 4,
    /// §A.4): the helper takes the variables their values use, and knows
    /// `x := v` as the owner did, instead of taking `x` as an opaque
    /// argument or having `v`'s normal form pasted in. A `let` is never a
    /// case-tree node, so each is re-created at the top of each leaf of the
    /// case tree that uses it (with the `let`s its type and value use, in
    /// order); only one leaf runs, so a value is computed at most once per
    /// call.
    fn unrefine_body(
        &self,
        draft: &Draft,
        term: &Term,
        keep: &dyn Fn(usize) -> bool,
    ) -> Result<Term> {
        let n = draft.env.len();
        let t = self.unrefine_as(draft, term, n, keep, true)?;
        if draft.lets.iter().all(Option::is_none) {
            return Ok(t);
        }
        // A local definition's parameters are its leading lambdas; a
        // `match`'s helper takes none of its own.
        self.recreate(draft, &t, 0, draft.local.is_some(), &BTreeSet::new(), keep)
    }

    /// [`Elaborator::unrefine_body`]'s walk down the case tree of `term`
    /// (under `under` binders of its own), through leading lambdas if
    /// `params`. The `let`s in `passed` aren't re-created: they stay
    /// variables of the draft's context.
    fn recreate(
        &self,
        draft: &Draft,
        term: &Term,
        under: usize,
        params: bool,
        passed: &BTreeSet<usize>,
        keep: &dyn Fn(usize) -> bool,
    ) -> Result<Term> {
        self.kernel.machine.budget.nesting(crate::check::PASS)?;
        let go = |t: &Term, under, params| {
            self.recreate(draft, t, under, params, passed, keep)
                .map(Rc::new)
        };
        Ok(match term {
            Term::Loc(span, t) => Term::Loc(*span, go(t, under, params)?),
            Term::Lam(x, i, b, _) if params => {
                Term::Lam(x.clone(), *i, go(b, under + 1, true)?, ProofMark::Unknown)
            }
            Term::Case(ix, d, branches) => Term::Case(
                *ix,
                *d,
                branches
                    .iter()
                    .map(|b| {
                        Ok(Branch {
                            names: b.names.clone(),
                            body: b
                                .body
                                .as_ref()
                                .map(|body| go(body, under + b.names.len(), false))
                                .transpose()?,
                        })
                    })
                    .collect::<Result<_>>()?,
            ),
            Term::NumCase(ix, arms, default) => Term::NumCase(
                *ix,
                arms.iter()
                    .map(|a| {
                        Ok(NumArm {
                            value: a.value.clone(),
                            body: go(&a.body, under, false)?,
                        })
                    })
                    .collect::<Result<_>>()?,
                go(default, under, false)?,
            ),
            leaf => self.with_lets(draft, leaf, under, passed, keep)?,
        })
    }

    /// `leaf` (in the draft's context and `under` binders of the helper's
    /// own) inside the `let`s of the draft's context it uses, except those
    /// in `passed`.
    fn with_lets(
        &self,
        draft: &Draft,
        leaf: &Term,
        under: usize,
        passed: &BTreeSet<usize>,
        keep: &dyn Fn(usize) -> bool,
    ) -> Result<Term> {
        let g = &self.ev();
        let n = draft.env.len();
        let c = n + under;
        let lets_in = |t: &Term, depth: usize, out: &mut Vec<usize>| {
            for (t, binders) in t.subterms() {
                if let Term::Var(ix) = t
                    && let Some(ix) = ix.checked_sub(binders)
                    && let Some(level) = depth.checked_sub(ix + 1)
                    && draft.lets.get(level).is_some_and(Option::is_some)
                    && !passed.contains(&level)
                {
                    out.push(level);
                }
            }
        };
        // The `let`s it uses, and those their types and values use.
        let mut defs: std::collections::BTreeMap<usize, (Term, Term)> = Default::default();
        let mut work = Vec::new();
        lets_in(leaf, c, &mut work);
        while let Some(l) = work.pop() {
            if defs.contains_key(&l) {
                continue;
            }
            let def = draft.lets[l].as_ref().expect("a `let`'s slot");
            let ty = self.unrefine_let(draft, l, &def.ty, keep)?;
            let value = self.unrefine_let(draft, l, &def.value, keep)?;
            lets_in(&ty, n, &mut work);
            lets_in(&value, n, &mut work);
            defs.insert(l, (ty, value));
        }
        if defs.is_empty() {
            return Ok(leaf.clone());
        }
        let levels: Vec<usize> = defs.keys().copied().collect();
        // A term in the first `from` variables of the context, moved under
        // the first `i` re-created `let`s, which stand for their slots.
        let moved = |t: &Term, from: usize, i: usize| {
            replace(g, t, from, &|l| {
                Ok(match levels[..i].iter().position(|m| *m == l) {
                    Some(j) => Term::Var(i - 1 - j),
                    None => Term::Var(c + i - 1 - l),
                })
            })
        };
        let k = levels.len();
        let mut body = moved(leaf, c, k)?;
        for (i, l) in levels.iter().enumerate().rev() {
            let (ty, value) = &defs[l];
            body = Term::let_(
                draft.names[*l].clone(),
                moved(ty, n, i)?,
                moved(value, n, i)?,
                body,
            );
        }
        Ok(body)
    }

    /// `draft`'s body and type as its helper has them, with the unsolved
    /// metavariables `keep` allows left in place: with the `let`s of its
    /// context that it uses re-created ([`Elaborator::unrefine_body`]), so
    /// what their values mention is in them, as `draft.body` doesn't show.
    pub(crate) fn as_lifted(
        &self,
        draft: &Draft,
        keep: &dyn Fn(usize) -> bool,
    ) -> Result<[Term; 2]> {
        Ok([
            self.unrefine_body(draft, &draft.body, keep)?,
            self.unrefine(draft, &draft.goal, draft.env.len(), keep)?,
        ])
    }

    /// The captures of each draft, ordered (§2.1): the least sets closed
    /// under the variables each uses, their types' variables, and the
    /// captures of the drafts each calls. `index` gives each draft's
    /// frozen metavariable's draft. Also the frozen metavariables of the
    /// batch each mentions: in its body, its type and its captures' types.
    fn captures(&self, drafts: &[Draft], index: &HashMap<usize, usize>) -> Result<Captures> {
        let _scope = stitchwort_core::open_counts::scope("lift captures");
        let g = &self.ev();
        let in_batch = |m: usize| index.contains_key(&m);
        // Bodies and types, and the types of the variables, as the fixed
        // point reads them (each variable's computed once, when needed).
        let mut parts: Vec<[Mentions; 2]> = Vec::new();
        let mut types: Vec<Vec<Option<Mentions>>> = Vec::new();
        // The `let`s each helper may take as parameters, and its body with
        // none re-created, where they're found.
        let mut passable: Vec<(BTreeSet<usize>, Option<Mentions>)> = Vec::new();
        for d in drafts {
            let n = d.env.len();
            let mentions = |t: &Term| Mentions::of(t, n, &in_batch);
            parts.push([
                mentions(&self.unrefine_body(d, &d.body, &in_batch)?),
                mentions(&self.unrefine(d, &d.goal, n, &in_batch)?),
            ]);
            types.push((0..n).map(|_| None).collect());
            let lets = self.passable_lets(d)?;
            let plain = match lets.is_empty() {
                true => None,
                false => Some(mentions(&self.unrefine_as(d, &d.body, n, &in_batch, true)?)),
            };
            passable.push((lets, plain));
        }
        let spines: Vec<Vec<usize>> = drafts
            .iter()
            .map(|d| spine(&d.env[..d.base], &d.lets))
            .collect();
        let mut caps: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); drafts.len()];
        let mut used: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); drafts.len()];
        loop {
            let mut changed = false;
            for (i, d) in drafts.iter().enumerate() {
                let n = d.env.len();
                let calls = |m: usize| index.get(&m).map(|&j| (spines[j].len(), used[j].clone()));
                let mut found: BTreeSet<usize> = d.in_scope.iter().copied().collect();
                for part in &parts[i] {
                    part.uses(&calls, &mut found);
                }
                if let (lets, Some(plain)) = &passable[i] {
                    let mut used_lets = BTreeSet::new();
                    plain.uses(&calls, &mut used_lets);
                    found.extend(used_lets.intersection(lets));
                }
                let mut work: Vec<usize> = found.iter().copied().collect();
                let mut done = BTreeSet::new();
                while let Some(l) = work.pop() {
                    if !done.insert(l) {
                        continue;
                    }
                    if types[i][l].is_none() {
                        let ty = quote_folded(g, n, &d.types[l])?;
                        let ty = self.unrefine(d, &ty, n, &in_batch)?;
                        types[i][l] = Some(Mentions::of(&ty, n, &in_batch));
                    }
                    let mut deps = BTreeSet::new();
                    let ty = types[i][l].as_ref().expect("just computed");
                    ty.uses(&calls, &mut deps);
                    for dep in deps {
                        if found.insert(dep) {
                            work.push(dep);
                        }
                    }
                }
                if found != caps[i] {
                    caps[i] = found;
                    changed = true;
                }
            }
            let before = used.clone();
            let calls = |m: usize| index.get(&m).map(|&j| (spines[j].len(), before[j].clone()));
            for (i, d) in drafts.iter().enumerate() {
                let now = self.positions(d, &spines[i], &caps[i], &calls)?;
                if now != used[i] {
                    used[i] = now;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        // A `match`'s equation whose type mentions `%rec` (the `match` is on
        // a recursive call) can't be a helper's parameter: `decreasing`'s
        // `%respects` lemma compares the helper at two values of `%rec`, and
        // the equation's type differs between them (SW-6206).
        for (i, d) in drafts.iter().enumerate() {
            let calls = |m: usize| index.get(&m).map(|&j| (spines[j].len(), used[j].clone()));
            for &l in &caps[i] {
                let Some(ty) = types[i][l].as_ref() else {
                    continue;
                };
                let mut deps = BTreeSet::new();
                ty.uses(&calls, &mut deps);
                if !deps
                    .iter()
                    .any(|&v| d.names[v].to_string() == crate::decreasing::REC)
                {
                    continue;
                }
                // Only one a `match` records as its equation (`columns`): an
                // unused `%found` may be captured too, and passes.
                let binder = drafts.iter().find(|o| {
                    o.columns
                        .as_ref()
                        .is_some_and(|(_, eqs)| eqs.contains(&Some(l)))
                        && o.names.get(l) == Some(&d.names[l])
                });
                if let Some(binder) = binder {
                    return Err(equation_of_call(d, binder, d.names[l].as_ref()));
                }
            }
        }
        // Each one's captures, ordered by their types' dependencies, keeping
        // context order where the dependencies allow (§4.4).
        let mut out = Vec::new();
        let mut called = Vec::new();
        for (i, d) in drafts.iter().enumerate() {
            let calls = |m: usize| index.get(&m).map(|&j| (spines[j].len(), used[j].clone()));
            let mut deps: HashMap<usize, BTreeSet<usize>> = HashMap::default();
            let mut mentioned: BTreeSet<usize> = BTreeSet::new();
            for part in &parts[i] {
                mentioned.extend(&part.drafts);
            }
            for &l in &caps[i] {
                let mut found = BTreeSet::new();
                let ty = types[i][l].as_ref().expect("computed above");
                ty.uses(&calls, &mut found);
                mentioned.extend(&ty.drafts);
                deps.insert(l, found);
            }
            called.push(mentioned);
            let mut ordered: Vec<usize> = Vec::new();
            let mut left: Vec<usize> = caps[i].iter().copied().collect();
            left.sort_by_key(|&l| rank(&d.order, l));
            while !left.is_empty() {
                let Some(p) = left
                    .iter()
                    .position(|l| deps[l].iter().all(|d| ordered.contains(d)))
                else {
                    return Err(Diagnostic::match_motive(format!(
                        "{}'s type can't be built: the types of the variables it uses \
                         depend on each other in a cycle",
                        described(d)
                    ))
                    .with_label(d.span, "here")
                    .with_note(
                        "write the helper as a top-level definition with its own signature \
                         instead",
                    ));
                };
                ordered.push(left.remove(p));
            }
            out.push(ordered);
        }
        Ok((out, called))
    }

    /// The `let`s of the context a `match` is in that its helper takes as
    /// parameters when it uses them, so that the runtimes use the value
    /// the owner computed, as a closure would, rather than computing it on
    /// every call ([`Elaborator::run_body`]). Only a helper whose result is
    /// kept when running needs them, and only `let`s whose values are; a
    /// local definition's parameters are as written, so it takes none.
    fn passable_lets(&self, draft: &Draft) -> Result<BTreeSet<usize>> {
        let g = &self.ev();
        let mut out = BTreeSet::new();
        if draft.local.is_some() || draft.lets.iter().all(Option::is_none) {
            return Ok(out);
        }
        let goal = eval(g, &draft.env, &draft.goal)?;
        if erased_type(self, draft, &goal)? {
            return Ok(out);
        }
        for level in 0..draft.base.min(draft.lets.len()) {
            if draft.lets[level].is_some() && !erased_type(self, draft, &draft.types[level])? {
                out.insert(level);
            }
        }
        Ok(out)
    }

    /// What the runtimes run for `draft`'s helper, which takes `captures`,
    /// if it takes any `let`s as parameters: its body with those `let`s
    /// read from the parameters instead of re-created. The kernel checks it
    /// against the helper's type ([`Elaborator::set_run_bodies`]).
    fn run_body(&self, draft: &Draft, captures: &[usize]) -> Result<Option<Term>> {
        let passed: BTreeSet<usize> = captures
            .iter()
            .copied()
            .filter(|&l| draft.lets.get(l).is_some_and(Option::is_some))
            .collect();
        if passed.is_empty() {
            return Ok(None);
        }
        let g = &self.ev();
        let n = draft.env.len();
        let keep = |_| false;
        let body = self.unrefine_as(draft, &draft.body, n, &keep, true)?;
        let body = self.recreate(draft, &body, 0, false, &passed, &keep)?;
        let k = captures.len();
        let mut lam = replace(
            g,
            &body,
            n,
            &|l| match captures.iter().position(|c| *c == l) {
                Some(p) => Ok(Term::Var(k - 1 - p)),
                None => Err(Diagnostic::error(
                    "E-MALFORMED",
                    "internal error: a lifted term uses a variable it doesn't capture",
                )),
            },
        )?;
        for &l in captures.iter().rev() {
            lam = Term::Lam(
                draft.names[l].clone(),
                Icit::Explicit,
                Rc::new(lam),
                ProofMark::Unknown,
            );
        }
        Ok(Some(lam))
    }

    /// Gives each final helper waiting for one its run body
    /// ([`Elaborator::run_body`]). One the kernel refuses, because checking
    /// it needs a `let`'s value and not just its type, keeps running its own
    /// body, which computes the `let` again.
    pub(crate) fn set_run_bodies(&mut self) -> Result<()> {
        for (id, body) in std::mem::take(&mut self.decl.pending_run_bodies) {
            match self.kernel.def(id).state() {
                State::Final => {
                    if let Err(e) = kernel::set_run_body(&mut self.kernel, id, &body)
                        && crate::undo::fatal(&e)
                    {
                        return Err(e);
                    }
                }
                State::Pending => self.decl.pending_run_bodies.push((id, body)),
                _ => {}
            }
        }
        Ok(())
    }

    /// Makes `d`'s run twin ([`crate::run_lets`]): for a local definition
    /// whose body uses `let`s of its owner's context, or a `match` that
    /// calls a twin and so must pass them on. `d` is admitted as `id` under
    /// `key`, taking `caps`. A twin that can't be made is no error: the
    /// calls stay calls of `id`, which computes those `let`s itself.
    /// `group` is the `let`s that the helpers in `id`'s mutually recursive
    /// group (`members`) use, for each to pass on to the others.
    fn run_twin(
        &mut self,
        d: &Draft,
        key: &str,
        id: DefId,
        caps: &[usize],
        group: &[Rc<LetDef>],
        members: &[DefId],
    ) -> Result<()> {
        // Once the twin is declared, it must be defined: an error then is
        // the declaration's.
        let mut declared = false;
        match self.try_run_twin(d, key, id, caps, group, members, &mut declared) {
            Err(e) if !declared && !crate::undo::fatal(&e) => Ok(()),
            other => other,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn try_run_twin(
        &mut self,
        d: &Draft,
        key: &str,
        id: DefId,
        caps: &[usize],
        group: &[Rc<LetDef>],
        members: &[DefId],
        declared: &mut bool,
    ) -> Result<()> {
        if d.proof
            || d.local.as_ref().is_some_and(|l| l.theorem)
            || d.lets.iter().all(Option::is_none)
            || self.kernel.def(id).state() != State::Final
        {
            return Ok(());
        }
        let tailrec = d.local.as_ref().is_some_and(|l| l.tailrec);
        let g = &self.ev();
        let goal = eval(g, &d.env, &d.goal)?;
        if erased_type(self, d, &goal)? {
            return Ok(());
        }
        let n = d.env.len();
        let keep = |_| false;
        let plain = self.unrefine_as(d, &d.body, n, &keep, true)?;
        let is_let = |l: usize| d.lets.get(l).is_some_and(Option::is_some);
        // The `let`s the twins it calls take, so it can pass them on: the
        // same `let`s of the same context.
        let mut passed_on = Vec::new();
        for (t, _) in plain.subterms() {
            let Term::Def(h) = t else { continue };
            for twin in self.decl.run_twins.iter().filter(|w| w.helper == *h) {
                for (l, def) in twin.levels.iter().zip(&twin.lets) {
                    if d.lets
                        .get(*l)
                        .and_then(Option::as_ref)
                        .is_some_and(|m| Rc::ptr_eq(m, def))
                    {
                        passed_on.push(*l);
                    }
                }
            }
        }
        let lets_in = |t: &Term, out: &mut Vec<usize>| {
            for (t, binders) in t.subterms() {
                if let Term::Var(ix) = t
                    && let Some(ix) = ix.checked_sub(binders)
                    && let Some(level) = n.checked_sub(ix + 1)
                    && is_let(level)
                {
                    out.push(level);
                }
            }
        };
        // The `let`s it uses, and those their types and values use.
        let mut defs: std::collections::BTreeMap<usize, (Term, Term)> = Default::default();
        // A `match`'s helper takes those it uses already, where it can.
        let mut work = passed_on;
        if d.local.is_some() {
            lets_in(&plain, &mut work);
        }
        for (l, slot) in d.lets.iter().enumerate() {
            if slot
                .as_ref()
                .is_some_and(|m| group.iter().any(|def| Rc::ptr_eq(m, def)))
            {
                work.push(l);
            }
        }
        while let Some(l) = work.pop() {
            if defs.contains_key(&l) || caps.contains(&l) {
                continue;
            }
            let def = d.lets[l].as_ref().expect("a `let`'s slot");
            let ty = self.unrefine_let(d, l, &def.ty, &keep)?;
            let value = self.unrefine_let(d, l, &def.value, &keep)?;
            lets_in(&ty, &mut work);
            lets_in(&value, &mut work);
            defs.insert(l, (ty, value));
        }
        if defs.is_empty() {
            return Ok(());
        }
        let levels: Vec<usize> = defs.keys().copied().collect();
        let (k, t) = (caps.len(), levels.len());
        // Each `let`'s type and value over the captures and the `let`s
        // before it, as the twin's parameters see them.
        let missing = std::cell::Cell::new(false);
        let moved = |term: &Term, j: usize| {
            replace(g, term, n, &|l| {
                let at = (caps.iter().position(|c| *c == l))
                    .or_else(|| levels[..j].iter().position(|m| *m == l).map(|p| k + p));
                Ok(match at {
                    Some(p) => Term::Var(k + j - 1 - p),
                    None => {
                        missing.set(true);
                        Term::Var(0)
                    }
                })
            })
        };
        let mut tys = Vec::new();
        let mut values = Vec::new();
        for (j, l) in levels.iter().enumerate() {
            let (ty, value) = &defs[l];
            tys.push(moved(ty, j)?);
            values.push(moved(value, j)?);
        }
        if missing.get() {
            return Ok(());
        }
        // Its type: the captures, the `let`s, then the rest of `id`'s.
        let def = self.kernel.def(id);
        let arity = def.arity();
        let mut rest = def.ty().clone();
        let mut front = Vec::new();
        for _ in 0..k {
            let Term::Pi(x, i, a, b, m) = rest.strip_loc() else {
                return Ok(());
            };
            front.push((x.clone(), *i, a.clone(), *m));
            rest = (**b).clone();
        }
        let mut ty = rest.shift(g, t, 0)?;
        for (j, l) in levels.iter().enumerate().rev() {
            ty = Term::Pi(
                d.names[*l].clone(),
                Icit::Explicit,
                Rc::new(tys[j].clone()),
                Rc::new(ty),
                ProofMark::Unknown,
            );
        }
        for (x, i, a, m) in front.into_iter().rev() {
            ty = Term::Pi(x, i, a, Rc::new(ty), m);
        }
        // Its body for the kernel: `id` applied to the captures and the
        // parameters, the `let`s unused.
        let Some(body) = def.computing_body() else {
            return Ok(());
        };
        let mut binders = Vec::new();
        let mut b = body.strip_loc();
        for _ in 0..arity {
            let Term::Lam(x, i, inner, _) = b else {
                return Ok(());
            };
            binders.push((x.clone(), *i));
            b = inner.strip_loc();
        }
        if arity < k {
            return Ok(());
        }
        let own = arity - k;
        let mut call = Term::Def(id);
        for (p, (_, i)) in binders.iter().enumerate() {
            let ix = if p < k {
                t + own + k - 1 - p
            } else {
                arity - 1 - p
            };
            call = Term::app_icit(call, Term::Var(ix), *i);
        }
        let mut kernel_body = call;
        for (x, i) in binders[k..].iter().rev() {
            kernel_body = Term::Lam(x.clone(), *i, Rc::new(kernel_body), ProofMark::Unknown);
        }
        let wrap = |mut body: Term| {
            for l in levels.iter().rev() {
                body = Term::Lam(
                    d.names[*l].clone(),
                    Icit::Explicit,
                    Rc::new(body),
                    ProofMark::Unknown,
                );
            }
            for (x, i) in binders[..k].iter().rev() {
                body = Term::Lam(x.clone(), *i, Rc::new(body), ProofMark::Unknown);
            }
            body
        };
        let kernel_body = wrap(kernel_body);
        // Its body for the runtimes: `d`'s, reading those `let`s from its
        // parameters rather than computing them.
        let passed: BTreeSet<usize> = levels.iter().copied().collect();
        let run = self.recreate(d, &plain, 0, true, &passed, &keep)?;
        let order: Vec<usize> = caps.iter().chain(&levels).copied().collect();
        let m = order.len();
        let run = replace(g, &run, n, &|l| match order.iter().position(|c| *c == l) {
            Some(p) => Ok(Term::Var(m - 1 - p)),
            None => Err(Diagnostic::error(
                "E-MALFORMED",
                "internal error: a run twin uses a variable it doesn't take",
            )),
        })?;
        let run = wrap(run);
        if run.count_lams() != arity + t {
            return Ok(());
        }
        let twin = self.declare_helper(d, &format!("{key}%run"), &ty)?;
        *declared = true;
        // Its recursive calls are tail calls where `d`'s are, if they are
        // its own: one that recurses through a `match` lifted out of it
        // calls that helper, which calls `d`, where the loop is.
        let alone =
            (self.kernel.def(id).group().as_deref()).is_none_or(|g| g.iter().all(|m| *m == id));
        if tailrec && alone {
            kernel::mark_tailrec(&mut self.kernel, twin);
        }
        kernel::define_group(&mut self.kernel, &self.tables, &[(twin, kernel_body)])?;
        if let Some(item) = self.unit.module.item {
            self.unit.module.note_def(twin, item);
        }
        // Without its run body, it is only `d` again: no call is routed to it.
        if let Err(e) = kernel::set_run_body(&mut self.kernel, twin, &run) {
            return if crate::undo::fatal(&e) {
                Err(e)
            } else {
                Ok(())
            };
        }
        self.decl.run_twins.push(crate::run_lets::RunTwin {
            helper: id,
            twin,
            caps: k,
            lets: levels
                .iter()
                .map(|l| d.lets[*l].clone().expect("a `let`'s slot"))
                .collect(),
            levels,
            values,
            members: members.to_vec(),
        });
        Ok(())
    }

    /// The `let`s of its context that local definition `d`'s body uses
    /// itself.
    fn lets_used(&self, d: &Draft) -> Result<Vec<Rc<LetDef>>> {
        let _scope = stitchwort_core::open_counts::scope("lift lets_used");
        if d.proof || d.local.is_none() || d.lets.iter().all(Option::is_none) {
            return Ok(Vec::new());
        }
        let n = d.env.len();
        let plain = self.unrefine_as(d, &d.body, n, &|_| false, true)?;
        let mut out: Vec<Rc<LetDef>> = Vec::new();
        for (t, binders) in plain.subterms() {
            if let Term::Var(ix) = t
                && let Some(ix) = ix.checked_sub(binders)
                && let Some(level) = n.checked_sub(ix + 1)
                && let Some(Some(def)) = d.lets.get(level)
                && !out.iter().any(|m| Rc::ptr_eq(m, def))
            {
                out.push(def.clone());
            }
        }
        Ok(out)
    }

    /// Records which of the helper `id`'s parameters, the captures `caps`
    /// of `d`, are `let`s of `d`'s context, with their values over the
    /// parameters before them. Every call passes those `let`s themselves
    /// (as [`Elaborator::run_body`] relies on), so the routing of its run
    /// body ([`crate::run_lets`]) knows they hold those values: a local
    /// definition in a `match`'s alternative that uses a `let` from before
    /// the `match` is then called through its twin there.
    fn capture_seeds(&mut self, d: &Draft, id: DefId, caps: &[usize]) -> Result<()> {
        // Only the `let`s below `d.base` are ones every call passes itself;
        // one the `match` added above that (a bound scrutinee) is passed as
        // what it stands for, which `run_body` doesn't rely on.
        let is_let = |l: usize| l < d.base && d.lets.get(l).is_some_and(Option::is_some);
        if d.proof || !caps.iter().any(|l| is_let(*l)) {
            return Ok(());
        }
        let g = &self.ev();
        let n = d.env.len();
        let keep = |_| false;
        let mut seeds = Vec::with_capacity(caps.len());
        for (j, l) in caps.iter().enumerate() {
            let Some(def) = d
                .lets
                .get(*l)
                .and_then(Option::as_ref)
                .filter(|_| is_let(*l))
            else {
                seeds.push(None);
                continue;
            };
            let value = match self.unrefine_let(d, *l, &def.value, &keep) {
                Ok(value) => value,
                Err(e) if crate::undo::fatal(&e) => return Err(e),
                Err(_) => {
                    seeds.push(None);
                    continue;
                }
            };
            let missing = std::cell::Cell::new(false);
            let moved = replace(g, &value, n, &|m| {
                Ok(match caps[..j].iter().position(|c| *c == m) {
                    Some(p) => Term::Var(j - 1 - p),
                    None => {
                        missing.set(true);
                        Term::Var(0)
                    }
                })
            })?;
            seeds.push((!missing.get()).then_some(moved));
        }
        if seeds.iter().any(Option::is_some) {
            self.decl.run_seeds.push((id, seeds));
        }
        Ok(())
    }

    /// The positions in `spine` (the frozen metavariable's arguments) of
    /// the variables a draft with captures `caps` needs passed. A captured
    /// variable the `match` added stands for what its call passes (`extra`),
    /// whose calls of drafts use only what `calls` says they capture (as in
    /// [`uses`]): a scrutinee that is a recursive call with a lifted
    /// decrease proof would otherwise pass the helper every variable in
    /// scope, `%found` and its type's `%rec` among them (SW-6203).
    fn positions(
        &self,
        d: &Draft,
        spine: &[usize],
        caps: &BTreeSet<usize>,
        calls: &dyn Fn(usize) -> Option<(usize, BTreeSet<usize>)>,
    ) -> Result<BTreeSet<usize>> {
        let mut levels = BTreeSet::new();
        for &c in caps {
            if c < d.base {
                levels.insert(c);
            } else {
                let Some(call) = d.extra.get(c - d.base) else {
                    debug_assert!(
                        false,
                        "lift: capture {c} is past the draft's {} extra variables (base {}): \
                         bindings were likely left in the context by an earlier attempt that \
                         wasn't restored from its snapshot",
                        d.extra.len(),
                        d.base,
                    );
                    return Err(Diagnostic::error(
                        "E-INTERNAL",
                        "internal error: a lifted call captures a variable the match did not \
                         record (bindings left in the context by an earlier attempt that \
                         wasn't restored from its snapshot)",
                    )
                    .with_label(d.span, "here")
                    .with_note("this is a bug in the compiler, not in your program"));
                };
                let extra = self.unrefine_call(d, call, d.base, &|_| true)?;
                uses(&extra, d.base, calls, &mut levels);
            }
        }
        levels
            .into_iter()
            .map(|l| {
                spine.iter().position(|v| *v == l).ok_or_else(|| {
                    Diagnostic::error(
                        "E-MALFORMED",
                        "internal error: a lifted call uses a variable outside its context",
                    )
                })
            })
            .collect()
    }

    /// The goal `goal` of `draft`, or `P` where it is `CompIn Empty P` with `P`
    /// a proposition. A lambda with no type written is first taken to perform
    /// what isn't known yet, so its result is a computation; once that is
    /// nothing, the two are equal, but `CompIn` takes a `Type`, so as written
    /// it has no type (SW-9388).
    fn proved_at_empty_row(&self, draft: &Draft, goal: Term) -> Result<Term> {
        let g = &self.ev();
        let Some(comp_in) = g.env.registry().def(Builtin::CompIn) else {
            return Ok(goal);
        };
        let (head, args) = goal.spine();
        let (Term::Def(id), [row, result]) = (head, &args[..]) else {
            return Ok(goal);
        };
        if *id != comp_in {
            return Ok(goal);
        }
        let empty = g.env.registry().ctor(Builtin::RowEmpty);
        let row = force(g, eval(g, &draft.env, row)?)?;
        if !matches!(&row, Value::Ctor(d, c, _) if Some((*d, *c)) == empty) {
            return Ok(goal);
        }
        let cx = Ctx::from_parts(
            self,
            draft.env.clone(),
            draft.types.clone(),
            draft.names.clone(),
            draft.span,
        );
        let proves = crate::rewrite::is_proof_type(&cx, &cx.eval(result)?)?;
        Ok(if proves { (*result).clone() } else { goal })
    }

    /// The helper's type and body (with `body`; otherwise `Refl` stands for
    /// it), and the arguments of its call (as terms in the frozen
    /// metavariable's spine, with their kinds), given its captures in
    /// order. Unsolved metavariables are an error unless `keep` allows them.
    fn parts(
        &self,
        draft: &Draft,
        ordered: &[usize],
        keep: &dyn Fn(usize) -> bool,
        body: bool,
    ) -> Result<Parts> {
        let g = &self.ev();
        let n = draft.env.len();
        let body = if body {
            self.unrefine_body(draft, &draft.body, keep)?
        } else {
            Term::Refl
        };
        let goal = self.unrefine(draft, &draft.goal, n, keep)?;
        let goal = self.proved_at_empty_row(draft, goal)?;
        let position = |l: usize| ordered.iter().position(|c| *c == l);
        let into = |t: &Term, depth: usize, scope: usize| {
            replace(g, t, depth, &|l| match position(l) {
                Some(p) if p < scope => Ok(Term::Var(scope - 1 - p)),
                _ => Err(Diagnostic::error(
                    "E-MALFORMED",
                    "internal error: a lifted term uses a variable it doesn't capture",
                )),
            })
        };
        let kind = |l: usize| capture_kind(draft, l);
        let k = ordered.len();
        let mut ty = into(&goal, n, k)?;
        let mut lam = into(&body, n, k)?;
        for (p, &l) in ordered.iter().enumerate().rev() {
            let dom = quote_folded(g, n, &draft.types[l])?;
            let dom = into(&self.unrefine(draft, &dom, n, keep)?, n, p)?;
            let x = draft.names[l].clone();
            ty = Term::Pi(
                x.clone(),
                kind(l),
                Rc::new(dom),
                Rc::new(ty),
                ProofMark::Unknown,
            );
            lam = Term::Lam(x, kind(l), Rc::new(lam), ProofMark::Unknown);
        }
        // The call's arguments, as functions of the metavariable's spine.
        let base = draft.base;
        let spine = spine(&draft.env[..base], &draft.lets);
        let s = spine.len();
        let in_spine = |t: &Term| {
            let t = self.unrefine_call(draft, t, base, keep)?;
            replace(g, &t, base, &|l| match spine.iter().position(|v| *v == l) {
                Some(p) => Ok(Term::Var(s - 1 - p)),
                None => Err(Diagnostic::error(
                    "E-MALFORMED",
                    "internal error: a lifted call uses a variable outside its context",
                )),
            })
        };
        let args = ordered
            .iter()
            .map(|&l| {
                let arg = if l < base {
                    in_spine(&Term::Var(base - 1 - l))?
                } else {
                    in_spine(&draft.extra[l - base])?
                };
                Ok((arg, kind(l)))
            })
            .collect::<Result<_>>()?;
        Ok((ty, lam, args))
    }

    /// The captures of `draft` (by position in `ordered`) whose variable a
    /// catch-all arm has marked apart from some numbers, with those numbers
    /// ([`MarkRetries`]). Only variables of the context the draft is
    /// called in: what the call passes for one the `match` added is a term.
    fn marked_captures(&self, draft: &Draft, ordered: &[usize]) -> Result<Vec<Marked>> {
        let g = &self.ev();
        let mut out = Vec::new();
        for (position, &l) in ordered.iter().enumerate() {
            if l >= draft.base {
                continue;
            }
            let numbers =
                stitchwort_core::value::apart_of(&force(g, draft.env[l].clone())?).numbers(g);
            if !numbers.is_empty() {
                out.push(Marked { position, numbers });
            }
        }
        Ok(out)
    }

    /// Whether `draft`, a `match` or local definition, is lifted with facts
    /// ([`MarkRetries::facts_wanted`]).
    pub(crate) fn wants_facts(&self, draft: &Draft) -> bool {
        !draft.proof
            && (self.decl.preadmitted.borrow().marks)
                .facts_wanted
                .contains(&draft.span)
    }

    /// Records that the kernel refused `draft`'s helper (its type or its
    /// group), if one of its captures is marked: the next attempt lifts it
    /// with the marks kept ([`MarkRetries`]). Says whether it did.
    fn note_refused(&self, draft: &Draft, ordered: &[usize], refusal: &Diagnostic) -> Result<bool> {
        if crate::undo::fatal(refusal) || self.marked_captures(draft, ordered)?.is_empty() {
            return Ok(false);
        }
        (self.decl.preadmitted.borrow_mut().marks)
            .refused
            .push((draft.span, draft.proof));
        Ok(true)
    }

    /// A helper's type and call's arguments ([`Self::parts`]) with a
    /// parameter for each marked capture after the captures: a proof of
    /// `%apart x`, where `%apart` is a definition, made here, that is
    /// `Void` at the numbers `x` is known not to be and `Unit` elsewhere.
    /// The call, where `x` is marked, passes `Trivial`, which the kernel
    /// accepts only there. With the motives made, for [`Self::facts_body`]
    /// (docs/proposals/catch-all-facts-in-helpers.md).
    fn with_facts(
        &mut self,
        draft: &Draft,
        key: &str,
        ordered: &[usize],
        (ty, args): (Term, Vec<Arg>),
        marked: &[Marked],
    ) -> Result<(Term, Vec<Arg>, Vec<DefId>)> {
        use stitchwort_core::registry::Builtin;
        let registry = self.kernel.env.registry();
        let (Some(nat), Some(void), Some((unit, trivial))) = (
            registry.data(Builtin::Nat),
            registry.data(Builtin::Void),
            registry.ctor(Builtin::Trivial),
        ) else {
            return Err(Diagnostic::error(
                "E-INTERNAL",
                "internal error: the prelude's `Nat`, `Void` or `Unit` is missing",
            ));
        };
        let mut motives = Vec::new();
        // A local definition's key is the same on every attempt, so its
        // motives are numbered past those an attempt given up declared.
        let mut number = 0;
        for m in marked {
            let name = loop {
                number += 1;
                let name = format!("{}.%apart{number}", crate::scope::display(key));
                if !(self.decl.preadmitted.borrow().marks.taken).contains(&name) {
                    break name;
                }
            };
            let motive_ty = Term::Pi(
                "y".into(),
                Icit::Explicit,
                Rc::new(Term::data(nat, Vec::new())),
                Rc::new(Term::Sort(Sort::Prop)),
                ProofMark::Unknown,
            );
            let arms: Vec<NumArm> = (m.numbers.iter())
                .map(|k| NumArm {
                    value: Rc::new(k.clone()),
                    body: Rc::new(Term::data(void, Vec::new())),
                })
                .collect();
            let motive = Term::Lam(
                "y".into(),
                Icit::Explicit,
                Rc::new(Term::NumCase(
                    0,
                    arms.into(),
                    Rc::new(Term::data(unit, Vec::new())),
                )),
                ProofMark::Unknown,
            );
            let id = kernel::declare_def(
                &mut self.kernel,
                &self.tables,
                &self.unit,
                &name.into(),
                &motive_ty,
                false,
                false,
                draft.span,
            )?;
            kernel::define_group(&mut self.kernel, &self.tables, &[(id, motive)])?;
            if let Some(item) = self.unit.module.item {
                self.unit.module.note_def(id, item);
            }
            motives.push(id);
        }
        let k = ordered.len();
        let f = marked.len();
        let g = &self.ev();
        let (binders, goal) = peel_pis(&ty, k);
        let mut inner = goal.shift(g, f, 0)?;
        for (j, m) in marked.iter().enumerate().rev() {
            let x = Term::Var(k + j - 1 - m.position);
            inner = Term::Pi(
                "%apart".into(),
                Icit::Explicit,
                Rc::new(Term::app(Term::Def(motives[j]), x)),
                Rc::new(inner),
                ProofMark::Unknown,
            );
        }
        for (x, icit, dom) in binders.into_iter().rev() {
            inner = Term::Pi(x, icit, dom, Rc::new(inner), ProofMark::Unknown);
        }
        let mut args = args;
        args.extend((0..f).map(|_| (Term::ctor(unit, trivial, Vec::new()), Icit::Explicit)));
        Ok((inner, args, motives))
    }

    /// A helper's body ([`Self::parts`]) under the parameters
    /// [`Self::with_facts`] adds, with a number case on each marked capture
    /// at the root of its case tree (under all its leading lambdas, a local
    /// definition's own parameters among them). At a number the capture is
    /// known not to be, the parameter's type computes to `Void`, and an
    /// empty case on it closes the arm; in the default, the kernel marks
    /// the capture apart from those numbers again, as it was where the body
    /// was elaborated.
    fn facts_body(&self, lam: Term, ordered: &[usize], marked: &[Marked]) -> Result<Term> {
        let g = &self.ev();
        let k = ordered.len();
        let f = marked.len();
        let void = (self.kernel.env.registry())
            .data(stitchwort_core::registry::Builtin::Void)
            .ok_or_else(|| {
                Diagnostic::error(
                    "E-INTERNAL",
                    "internal error: the prelude's `Void` is missing",
                )
            })?;
        let (binders, body) = peel_lams(&lam, k);
        let body = body.shift(g, f, 0)?;
        let wrap = |tree: Term, depth: usize| {
            let mut tree = tree;
            for (j, m) in marked.iter().enumerate().rev() {
                let fact = depth - 1 - (k + j);
                let arms: Vec<NumArm> = (m.numbers.iter())
                    .map(|n| NumArm {
                        value: Rc::new(n.clone()),
                        body: Rc::new(Term::Case(fact, void, Rc::from(Vec::<Branch>::new()))),
                    })
                    .collect();
                tree = Term::NumCase(depth - 1 - m.position, arms.into(), Rc::new(tree));
            }
            tree
        };
        let mut body = under_lams(body, k + f, &wrap);
        for _ in 0..f {
            body = Term::Lam(
                "%apart".into(),
                Icit::Explicit,
                Rc::new(body),
                ProofMark::Unknown,
            );
        }
        for (x, icit) in binders.into_iter().rev() {
            body = Term::Lam(x, icit, Rc::new(body), ProofMark::Unknown);
        }
        Ok(body)
    }

    /// The type a `match`'s helper would have (for the motive check before
    /// its alternatives are elaborated).
    pub(crate) fn lifted_type(&self, draft: &Draft) -> Result<Term> {
        self.decl.arounds.borrow_mut().clear();
        let (ordered, _) = self.captures(std::slice::from_ref(draft), &HashMap::default())?;
        let ty = self.parts(draft, &ordered[0], &|_| false, false);
        self.decl.arounds.borrow_mut().clear();
        Ok(ty?.0)
    }

    /// Mentions of lifted helpers in a diagnostic name the `match` instead
    /// (§2.5): `f.%match1` is never shown.
    /// In a termination message, a local definition of the declaration
    /// being checked is named as written: `go`, not `sumTo.go`.
    pub(crate) fn explain_lifted(&self, mut d: Diagnostic) -> Diagnostic {
        // Only the kernel's termination messages name one by its key; the
        // elaborator's own say what they mean.
        let helpers = match d.code {
            "E-TERMINATION" => &self.decl.local_helpers[..],
            _ => &[],
        };
        for (_, id, _) in helpers {
            let def = self.kernel.def(*id);
            let full = format!("`{}`", def.name());
            let Some((_, short)) = def.name().rsplit_once('.') else {
                continue;
            };
            let short = format!("`{short}`");
            d.message = d.message.replace(&full, &short);
            for l in &mut d.labels {
                l.message = l.message.replace(&full, &short);
            }
            for note in &mut d.notes {
                *note = note.replace(&full, &short);
            }
        }
        let printed = self.printed_matches(&d);
        // A helper is reworded only if its name is in the text (every
        // lifted name contains `%`: `f.%match1`, `f.%plain`) or the printer showed its call:
        // most diagnostics have neither, so skip walking every helper
        // lifted so far in the run.
        let names_one = d.message.contains("%")
            || d.labels.iter().any(|l| l.message.contains("%"))
            || d.notes.iter().any(|n| n.contains("%"));
        let waits_at = match &d.detail {
            Some(detail) => detail.waits_at.clone(),
            None => Vec::new(),
        };
        if !names_one && printed.is_empty() && waits_at.is_empty() {
            return self.explain_computed_match(d);
        }
        // A `cases` with a part open that nothing can prove (`rule m`, for a
        // variable `rule`): no `match` is in the way, so a split on what a call
        // did doesn't help, and no two of them are compared.
        let unprovable = d.cases_failure() == Some(CasesFailure::Unprovable);
        // Longest first, so `f.%match1` isn't found inside `f.%match10`.
        let mut lifted: Vec<(String, Span, DefId)> = self
            .tables
            .lifted
            .iter()
            .map(|&(id, span)| (self.kernel.def(id).name().to_string(), span, id))
            .collect();
        lifted.sort_by_key(|(name, _, _)| std::cmp::Reverse(name.len()));
        let mut owners: Vec<String> = Vec::new();
        // Those of them that the library defines.
        let mut library: Vec<String> = Vec::new();
        let in_library = |id: DefId| {
            !self.unit.loading_prelude && self.kernel.def(id).path().starts_with("Std.")
        };
        let mut marked: Vec<Span> = match d.kind {
            Kind::MatchUnfinished => d.labels.first().map(|l| l.span).into_iter().collect(),
            _ => Vec::new(),
        };
        // Where the error's note says that the statement, a `match`, was
        // read as a `Bool`, that is what to act on: naming the statement's
        // own `match` for a lemma doesn't help.
        let statement = d.bool_statement();
        let in_statement = |at: Span| {
            statement.is_some_and(|whole| {
                at.file == whole.file && whole.start <= at.start && at.end <= whole.end
            })
        };
        // Those of them whose `match` calls the definition it is in, with
        // why it doesn't compute there: a local `def` wouldn't either.
        let mut waiting: Vec<(String, &str)> = Vec::new();
        let waits = |id: DefId| {
            let found = self.decl.matches_waiting.iter().find(|(w, _)| *w == id);
            found.map(|(_, why)| why.as_str())
        };
        // How many different generated helpers the message mentions inline:
        // each prints as `(match …)`, so two of them look like one.
        let mut inline_helpers = 0;
        // Whether one of them isn't the library's.
        let mut own_helper = false;
        // The offers to split on what a call did (`reify_offer`), by the
        // definition the call is of.
        let mut offers: Vec<(String, String)> = Vec::new();
        for (bare, span, id) in lifted {
            let mentioned = d.message.contains(&bare)
                || d.labels.iter().any(|l| l.message.contains(&bare))
                || d.notes.iter().any(|n| n.contains(&bare));
            if !mentioned && printed.contains(&id) {
                // Shown by the printer as `(match s with …)`: nothing to
                // reword.
                inline_helpers += 1;
                own_helper |= !in_library(id);
                if let Some(owner) = crate::equations::written_owner(&self.ev(), &bare)
                    && !in_statement(span)
                    && !owners.iter().any(|o| o == owner)
                {
                    owners.push(owner.to_string());
                    if in_library(id) {
                        library.push(owner.to_string());
                    }
                    waiting.extend(waits(id).map(|why| (owner.to_string(), why)));
                }
                d = mark_match(d, span, &mut marked);
                continue;
            }
            if !mentioned {
                // Not in the text, so there is no `(match …)` to explain;
                // but the case waits there whatever the text says.
                if waits_at.contains(&span)
                    && !unprovable
                    && !in_statement(span)
                    && let Some(owner) = crate::equations::written_owner(&self.ev(), &bare)
                    && let Some(offer) = self.reify_offer(&d, owner)
                {
                    if !offers.iter().any(|(o, _)| o == owner) {
                        offers.push((owner.to_string(), offer));
                    }
                    d = mark_match(d, span, &mut marked);
                }
                continue;
            }
            // Named on its own (`f.%match1` in "can't show that … terminate"),
            // it's "this `match`"; inside a printed term, `(match …)`.
            let quoted = format!("`{bare}`");
            let inline = std::iter::once(&d.message)
                .chain(d.labels.iter().map(|l| &l.message))
                .chain(d.notes.iter())
                .any(|s| s.replace(&quoted, "").contains(&bare));
            if inline {
                inline_helpers += 1;
                own_helper |= !in_library(id);
            }
            if inline
                && !in_statement(span)
                && let Some(owner) = crate::equations::written_owner(&self.ev(), &bare)
                && !owners.iter().any(|o| o == owner)
            {
                owners.push(owner.to_string());
                if in_library(id) {
                    library.push(owner.to_string());
                }
                waiting.extend(waits(id).map(|why| (owner.to_string(), why)));
            }
            let reword = |s: &str| {
                s.replace(&quoted, "this `match`")
                    .replace(&bare, "(match …)")
            };
            d.message = reword(&d.message);
            for l in &mut d.labels {
                l.message = reword(&l.message);
            }
            for note in &mut d.notes {
                *note = reword(note);
            }
            d = mark_match(d, span, &mut marked);
        }
        // A `cases` that stopped inside a helper with abilities is offered a
        // split on what the call did, which needs no lemma about the
        // `match` inside the helper and no change to it (SW-7728).
        if matches!(d.code, "E-CASES" | "E-CASES-BUDGET") {
            let mut kept = Vec::new();
            for owner in owners.drain(..) {
                match self.reify_offer(&d, &owner) {
                    Some(_) if unprovable => {}
                    Some(offer) => {
                        offers.retain(|(o, _)| *o != owner);
                        d = d.with_note(offer);
                    }
                    None => kept.push(owner),
                }
            }
            owners = kept;
        }
        for (_, offer) in offers {
            d = d.with_note(offer);
        }
        // D229: say where the `match` is and how to name it. The source
        // position is the label, which the renderer shows with its file and
        // line. A library definition's `match` can't be given a name by who
        // reads this, unless it is the library that is being checked.
        library.retain(|owner| owners.contains(owner));
        owners.retain(|owner| !library.contains(owner));
        if !library.is_empty() {
            let inside = library
                .iter()
                .map(|o| format!("`{o}`"))
                .collect::<Vec<_>>()
                .join(" and ");
            let (what, them) = match &library[..] {
                [_] => ("a library definition", "it"),
                _ => ("library definitions", "them"),
            };
            let is = format!(
                "`(match …)` is the `match` marked \"this `match`\" above, inside {inside}, {what}"
            );
            d = d.with_note(if unprovable {
                is
            } else {
                format!(
                    "{is}: source has no name for it. Prove this from the library's theorems about \
                     {them} (`stitchwort search {}` finds some), rather than by computing into the \
                     definition",
                    library[0]
                )
            });
        }
        waiting.retain(|(owner, _)| owners.contains(owner));
        owners.retain(|owner| waiting.iter().all(|(w, _)| w != owner));
        for (owner, why) in waiting {
            d = d.with_note(format!(
                "`(match …)` is the `match` marked \"this `match`\" above, inside `{owner}`: \
                 {why} (about `{owner}.name`, once the `match` is a local `def` there)"
            ));
        }
        if !owners.is_empty() {
            let inside = owners
                .iter()
                .map(|o| format!("`{o}`"))
                .collect::<Vec<_>>()
                .join(" and ");
            let owner = match &owners[..] {
                [owner] => owner.as_str(),
                _ => "owner",
            };
            d = d.with_note(format!(
                "`(match …)` is the `match` marked \"this `match`\" above, inside {inside}: \
                 source has no name for it. To state a lemma about it, make it a local `def` \
                 there and write `{owner}.name` (docs/syntax.md, \"Proving things about a \
                 definition with an inner `match`\", which also says when the same `match` \
                 written again is equal to it)"
            ));
        }
        if inline_helpers >= 2 && !unprovable {
            // The library's own can't be given a name by who reads this.
            let advice = match own_helper {
                true => {
                    "; to prove something about both, name the step as a `def` and use it in both \
                     places"
                }
                false => "",
            };
            d = d.with_note(format!(
                "two different `(match …)` appear here, which print alike but are different \
                 hidden functions; two such functions are equal only when they split the same \
                 value and every branch gives the same result, and neither calls the \
                 definition it's written in{advice}"
            ));
        }
        self.explain_computed_match(d)
    }

    /// The note for `d`, a proof stuck inside the definition `owner`, if `owner`
    /// performs abilities in a closed row: `match reify` on a call of it
    /// splits on what the call did. `None` for a pure definition, an open or
    /// bare row, and `Partial`, which `reify` refuses (`E-REIFY`).
    fn reify_offer(&self, d: &Diagnostic, owner: &str) -> Option<String> {
        let def = self.kernel.def(self.lookup_def(owner)?);
        let cx = Ctx::new(self, d.primary_span()?);
        let ty = self.eval(def.ty()).ok()?;
        let (parameters, row) = crate::effects::stage_performed(&cx, &ty)?;
        let closed = row.tail.is_none() && row.div.is_none() && !row.partial;
        if !closed || row.labels.is_empty() {
            return None;
        }
        let arguments: String = parameters.iter().map(|x| format!(" {x}")).collect();
        let row = crate::effects::show_row(&cx, &row);
        Some(format!(
            "the goal is stuck inside `{owner}`, which performs `{row}`: to split on what a \
             call of it did, without going into it, write `match reify (() => {owner}{arguments}) \
             with` (with the call's own arguments), then `| return result => …` and a clause \
             for each operation of `{row}`, written as a handler's; in each clause every \
             such call in the goal is what it did, under whatever handlers. It splits on the \
             first thing the call does (docs/syntax.md, \"Proofs about effectful code\")"
        ))
    }

    /// The lifted `match` helpers whose calls the printer showed as
    /// `(match s with …)` ([`Shown::note_match_shown`]) in `d`'s text: a
    /// text it made names its helper. Where one text stands for several
    /// helpers, the latest ones, as many as the text occurs.
    ///
    /// That is looked for in the finished text on purpose. What the printer
    /// was asked for isn't what a message says: hundreds of places print a
    /// side to compare it, to cut it short, or to leave it out for a better
    /// way to say it, and notes are added long after the error is made. A
    /// `match` that was printed and isn't in the text must not get a note
    /// (SW-9017).
    fn printed_matches(&self, d: &Diagnostic) -> Vec<DefId> {
        let texts: Vec<&str> = std::iter::once(d.message.as_str())
            .chain(d.labels.iter().map(|l| l.message.as_str()))
            .chain(d.notes.iter().map(String::as_str))
            .collect();
        let shown = self.decl.matches_shown.borrow();
        let mut found = Vec::new();
        let mut done: Vec<&str> = Vec::new();
        for (text, _) in shown.iter() {
            if done.contains(&text.as_str()) {
                continue;
            }
            done.push(text);
            let occurrences: usize = texts.iter().map(|t| t.matches(text.as_str()).count()).sum();
            found.extend(
                shown
                    .iter()
                    .rev()
                    .filter(|(t, _)| t == text)
                    .take(occurrences)
                    .map(|(_, id)| *id),
            );
        }
        found
    }

    /// A termination error at a call in an arm that writes a name twice
    /// (`| [a, a, ..rest] => f [a, ..rest]`) whose argument mentions that
    /// name: the body's `a` is the first occurrence, which the arm's
    /// comparison with the second doesn't make a part of the matched value
    /// for the recursion. Recursing on the later one, named and compared in
    /// a guard, does.
    fn explain_repeat_arm(&self, mut d: Diagnostic) -> Diagnostic {
        let arms = self.decl.repeat_arms.borrow();
        let mentions = |text: &str, name: &str| {
            let word = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
            text.match_indices(name).any(|(i, _)| {
                !text[..i].chars().next_back().is_some_and(word)
                    && !text[i + name.len()..].chars().next().is_some_and(word)
            })
        };
        let mut notes = Vec::new();
        for arm in arms.iter() {
            for name in &arm.names {
                let at_call = d.labels.iter().any(|l| {
                    l.span.file == arm.span.file
                        && arm.span.start <= l.span.start
                        && l.span.end <= arm.span.end
                        && mentions(&l.message, name)
                });
                if !at_call {
                    continue;
                }
                let note = format!(
                    "`{name}` in the body is the first `{name}`, which isn't part of the matched \
                     value; the second one is. Name the second one (`{name}2`) and recurse on \
                     it: add `if {name} = {name}2` after the pattern, then call with `{name}2`"
                );
                if !notes.contains(&note) {
                    notes.push(note);
                }
            }
        }
        for note in notes.into_iter().rev() {
            if !d.notes.contains(&note) {
                d.add_note_at(0, note);
            }
        }
        d
    }

    /// A termination error at a call inside a lifted `match` whose scrutinee
    /// is computed, `match (xs, n) with` (SW-941) or `match k + 0 with`
    /// (SW-4803): what its patterns bind isn't seen as a part of the
    /// variables it was built from (`xs` and `n`, or `k`), because the
    /// `match` took apart the computed value. Matching the variables
    /// themselves keeps that.
    fn explain_computed_match(&self, mut d: Diagnostic) -> Diagnostic {
        if d.code != "E-TERMINATION" {
            return d;
        }
        d = self.explain_repeat_arm(d);
        let inside = |outer: Span, inner: Span| {
            outer.file == inner.file && outer.start <= inner.start && inner.end <= outer.end
        };
        let matches = self.decl.computed_matches.borrow();
        let Some(m) = matches
            .iter()
            .filter(|m| d.labels.iter().any(|l| inside(m.span, l.span)))
            // The innermost, if they nest.
            .min_by_key(|m| m.span.end - m.span.start)
        else {
            return d;
        };
        let quoted: Vec<String> = m.names.iter().map(|x| format!("`{x}`")).collect();
        let (last, rest) = quoted
            .split_last()
            .expect("a computed match names a variable");
        let and = if rest.is_empty() {
            last.clone()
        } else {
            format!("{} and {last}", rest.join(", "))
        };
        let or = if rest.is_empty() {
            last.clone()
        } else {
            format!("{} or {last}", rest.join(", "))
        };
        let note = if m.tuple {
            format!(
                "`match {shown} with` takes apart a tuple built from {and}, and what its \
                 patterns bind isn't seen as a part of {or}, so it isn't seen as smaller: match \
                 them directly, `match {names} with` (without the brackets), or give a measure \
                 with `decreasing`",
                shown = m.shown,
                names = m.names.join(", "),
            )
        } else {
            let them = match &quoted[..] {
                [one] => format!("{one} itself"),
                _ => "them directly".to_string(),
            };
            format!(
                "`match {shown} with` matches a computed value, so what its patterns bind isn't \
                 seen as a part of {or}: if the recursion is on a part of {or}, match {them} \
                 (`match {names} with`), or give a measure with `decreasing`",
                shown = m.shown,
                names = m.names.join(", "),
            )
        };
        if !d.notes.contains(&note) {
            d.add_note_at(0, note);
        }
        d
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry() -> PreadmittedMatch {
        PreadmittedMatch {
            owner: "f".into(),
            span: Span::NOWHERE,
            number: 1,
            resolved: Resolved {
                id: DefId(0),
                captures: Vec::new(),
                key: "f.%match1".into(),
            },
        }
    }

    /// The reset check sees every field, including those `len` leaves out
    /// because they aren't progress (SW-7370).
    #[test]
    fn preadmitted_is_clear_sees_every_field() {
        assert!(Preadmitted::default().is_clear());
        let mut p = Preadmitted::default();
        p.sealed.push(entry());
        assert!(!p.is_clear() && p.len() == 0);
        p.clear();
        assert!(p.is_clear());
        p.proofs.push(entry());
        assert!(!p.is_clear() && p.len() == 0);
        p.clear();
        p.local_spans.push(Span::NOWHERE);
        assert!(!p.is_clear());
        p.clear();
        p.declining = true;
        assert!(!p.is_clear());
        p.clear();
        p.sealed_left = Some(Span::NOWHERE);
        assert!(!p.is_clear());
        p.clear();
        p.sealed_alone = true;
        assert!(!p.is_clear());
        p.clear();
        p.lifted_again.set(true);
        assert!(!p.is_clear());
        p.clear();
        p.lifts_once = true;
        assert!(!p.is_clear());
        p.clear();
        p.marks.taken.insert("f.go".into());
        assert!(!p.is_clear());
        p.clear();
        p.kept = Some(stitchwort_core::Kernel::default().mark());
        assert!(!p.is_clear());
        p.clear();
        assert!(p.is_clear());
    }

    /// `x a1 … an` for the variable `x` at index `x`, each argument `Var(0)`
    /// under one binder (`a => …`) of its own.
    fn spine(x: usize, n: usize) -> Term {
        (0..n).fold(Term::Var(x), |t, _| {
            Term::app(
                t,
                Term::Lam(
                    "a".into(),
                    Icit::Explicit,
                    Rc::new(Term::Var(0)),
                    ProofMark::Unknown,
                ),
            )
        })
    }

    /// An application's spine is rebuilt in one loop, not a level of the
    /// Rust stack per argument: 100,000 arguments (SW-3133).
    #[test]
    fn replace_rebuilds_a_long_spine_in_a_loop() {
        let kernel = stitchwort_core::Kernel::default();
        let _operation = kernel
            .machine
            .budget
            .start(stitchwort_core::budget::Limits::default());
        let g = &kernel.ev();
        let n = 100_000;
        let replaced = replace(g, &spine(0, n), 1, &|_| Ok(Term::Sort(Sort::Prop))).unwrap();
        let (head, args) = replaced.spine();
        assert!(matches!(head, Term::Sort(Sort::Prop)), "{head:?}");
        assert_eq!(args.len(), n);
        assert!(
            args.iter()
                .all(|a| matches!(a, Term::Lam(_, _, b, _) if matches!(**b, Term::Var(0))))
        );
    }

    /// `f x (f x (… (f x x)))`, `n` applications deep through their last
    /// argument, for the variables `f` and `x`: the shape of `1000 * c` read
    /// back unfolded, `c + (c + …)`.
    fn right_chain(f: usize, x: usize, n: usize) -> Term {
        (0..n).fold(Term::Var(x), |t, _| {
            Term::app(Term::app(Term::Var(f), Term::Var(x)), t)
        })
    }

    /// Applications nested through their last argument are rebuilt in a
    /// loop too: 100,000 deep, where a level of the Rust stack each ran out
    /// of the guard (SW-6765: AoC 2026 day 9's goal had a sum 1,000 deep).
    #[test]
    fn replace_rebuilds_a_chain_through_last_arguments_in_a_loop() {
        let kernel = stitchwort_core::Kernel::default();
        let _operation = kernel
            .machine
            .budget
            .start(stitchwort_core::budget::Limits::default());
        let g = &kernel.ev();
        let n = 100_000;
        // `f` is level 0 and `x` level 1; they swap.
        let swapped = |level: usize| Ok(Term::Var(level));
        let replaced = replace(g, &right_chain(1, 0, n), 2, &swapped).unwrap();
        let mut t = &replaced;
        for _ in 0..n {
            let Term::App(fx, rest, _) = t else {
                panic!("an application")
            };
            let Term::App(f, x, _) = &**fx else {
                panic!("an application")
            };
            assert!(matches!((&**f, &**x), (Term::Var(0), Term::Var(1))));
            t = rest;
        }
        assert!(matches!(t, Term::Var(1)));
    }

    /// Along a chain through last arguments, the hook is offered each
    /// application in the order a recursive walk would offer them, and what
    /// it gives replaces that part whole.
    #[test]
    fn replace_offers_a_chain_through_last_arguments_to_the_hook_in_order() {
        let kernel = stitchwort_core::Kernel::default();
        let _operation = kernel
            .machine
            .budget
            .start(stitchwort_core::budget::Limits::default());
        let g = &kernel.ev();
        let offered = std::cell::RefCell::new(Vec::new());
        let depth = |mut t: &Term| {
            let mut d = 0;
            while let Term::App(_, a, _) = t {
                d += 1;
                t = a;
            }
            d
        };
        // Each application `f x r` is offered, then `f x`, `f` and `x`
        // (depth 0), then `r`.
        let hook = |t: &Term, _: usize| {
            offered.borrow_mut().push(depth(t));
            (depth(t) == 2).then_some(Term::Nat(Rc::new(7u32.into())))
        };
        let to_prop = |_| Ok(Term::Sort(Sort::Prop));
        let replaced = replace_with(g, &right_chain(1, 0, 4), 2, &to_prop, &hook).unwrap();
        assert_eq!(*offered.borrow(), [4, 1, 0, 0, 3, 1, 0, 0, 2]);
        let mut inner = &replaced;
        for _ in 0..2 {
            let Term::App(_, a, _) = inner else {
                panic!("{replaced:?}")
            };
            inner = a;
        }
        assert!(matches!(inner, Term::Nat(_)), "{replaced:?}");
    }

    /// Along a spine, the hook is offered each application, outermost
    /// first, and what it gives replaces that part whole.
    #[test]
    fn replace_offers_each_application_of_a_spine_to_the_hook() {
        let kernel = stitchwort_core::Kernel::default();
        let _operation = kernel
            .machine
            .budget
            .start(stitchwort_core::budget::Limits::default());
        let g = &kernel.ev();
        let offered = std::cell::RefCell::new(Vec::new());
        let hook = |t: &Term, _: usize| {
            let (_, args) = t.spine();
            offered.borrow_mut().push(args.len());
            (args.len() == 2).then_some(Term::Nat(Rc::new(7u32.into())))
        };
        let to_prop = |_| Ok(Term::Sort(Sort::Prop));
        let replaced = replace_with(g, &spine(0, 4), 1, &to_prop, &hook).unwrap();
        let (head, args) = replaced.spine();
        assert!(matches!(head, Term::Nat(_)), "{head:?}");
        assert_eq!(args.len(), 2);
        // The applications, outermost first, down to the one the hook
        // replaces.
        assert_eq!(offered.borrow()[..3], [4, 3, 2]);
    }

    /// A draft's [`Mentions`] say of its term what [`uses`] does, whatever
    /// the drafts it calls turn out to capture.
    #[test]
    fn mentions_say_what_the_term_uses() {
        let var = Term::Var;
        let call = |m: usize, args: &[Term]| args.iter().cloned().fold(Term::Meta(m), Term::app);
        // Draft 7 takes two variables in scope, then an argument of its own,
        // which calls it again; 8 is no draft of the batch.
        let inner = call(7, &[var(2), var(1), call(8, &[var(3)])]);
        let outer = call(7, &[var(0), var(4), Term::app(var(5), inner)]);
        let term = Term::let_("x".into(), outer, Term::Meta(9), Term::app(var(0), var(7)));
        let in_batch = |m: usize| m == 7 || m == 9;
        let mentions = Mentions::of(&term, 8, &in_batch);
        assert_eq!(mentions.drafts, BTreeSet::from([7, 9]));
        for used in [vec![], vec![0], vec![1], vec![0, 1]] {
            let used: BTreeSet<usize> = used.into_iter().collect();
            let calls = |m: usize| (m == 7).then(|| (2, used.clone()));
            let (mut expected, mut found) = (BTreeSet::new(), BTreeSet::new());
            uses(&term, 8, &calls, &mut expected);
            mentions.uses(&calls, &mut found);
            assert_eq!(found, expected, "capturing {used:?}");
        }
    }

    /// Of a batch's drafts read back, only some 10 MB are kept, beside all
    /// there is of the last one's (SW-9274).
    #[test]
    fn read_backs_of_large_drafts_are_not_all_kept() {
        let large = || spine(0, ReadBacks::NODES / 4);
        let key = |draft, lets| (draft, false, 3, lets, 3);
        let now = (0, 5);
        let mut kept = ReadBacks::default();
        for draft in 0..10 {
            kept.insert(key(draft, false), now, large());
            kept.insert(key(draft, true), now, large());
        }
        assert!(kept.get(&key(9, false), now).is_some());
        assert!(kept.get(&key(9, true), now).is_some());
        assert_eq!(kept.0.len(), 2);
        // Small ones are, until a solution makes them of no use.
        let mut kept = ReadBacks::default();
        for draft in 0..10 {
            kept.insert(key(draft, false), now, spine(0, 3));
        }
        assert_eq!(kept.0.len(), 10);
        kept.insert(key(0, false), (0, 6), spine(0, 3));
        assert_eq!(kept.0.len(), 1);
    }
}

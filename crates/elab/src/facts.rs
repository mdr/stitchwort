//! `byFacts` and `byFacts [t1, t2] then t` (docs/syntax.md, "byFacts";
//! docs/proposals/closer.md, stage 1, as amended by
//! docs/reviews/SW-4483-byfacts-in-context.md §4): a proof of a proposition
//! from the facts in scope and the terms listed, or an error. Never a
//! partial result: the goal is closed, or `E-FACTS` shows what is left.
//!
//! **Phase 1, never undone.** The goal's explicit `∀` and `→` are
//! introduced. Every fact is taken apart: an `∧` into its sides, a test
//! fact into what it reads as (`(a && b) = True` as `a = True ∧ b = True`),
//! a record of proofs into its fields, an `∃` into a witness and its fact
//! (`Exists.elim`), and an equation between the same constructor into its
//! fields' equations. The goal is split into its parts: `∧`, `(a && b) = True`
//! and records of proofs. A part that computes, that a fact is (an
//! equation either way round), or that two facts refute, is closed.
//!
//! **Phase 2, a bounded search, on each part left.** A fact or a listed
//! term whose conclusion has the part's head is applied: its unknowns are
//! fixed by unifying its conclusion with the part, then by matching a
//! premise that still has one against a fact in scope (each that fits in
//! turn, nearest first; never a guess), and its other premises are proved
//! the same way, to depth [`MAX_DEPTH`]. Then `arithmetic`. Then, if an
//! equation has a variable side, the part is substituted and tried again.
//! Every application, contradiction check and `arithmetic` call counts
//! towards [`ATTEMPTS`]; past it the search stops. A part that failed isn't
//! tried again under the same facts, and a premise that is a part being
//! proved further out is cut.
//!
//! **A further search** ([`further_search`]), only where that failed, with
//! seven things more:
//!
//! - the facts of the case it stands in, `p n = False` in a case of `cases b`
//!   for `b := p n`, which have no name a person can write (SW-8265);
//! - a premise that no fact fits while it holds an unknown waits for the
//!   others, one of which may fix it (SW-8265);
//! - `¬(e = True)`, as the `else` of `if h: e` has it, is read as `e = False`,
//!   and `¬(e = False)` as `e = True` (SW-8291);
//! - a rule whose conclusion says too little of its unknown to be compared
//!   with the part (`fine new.book`, against `fine b`) has its premises fix
//!   the unknown first (SW-8292);
//! - an unknown that a premise's shape fixes has that value: `Some k = Some
//!   ?x` holds for `k` alone. Only where no fact gives the premise, and never
//!   for one inside a call, `f k = f ?x`, which may hold for others too
//!   ([`shape_fixes`], SW-8513);
//! - what the unnamed `match`es around it learned, `(n < 5) = True` below
//!   `let True := n < 5 else …`. A search with their equations only asks
//!   them to check their arms again with those in scope ([`wants_equations`],
//!   SW-8499);
//! - `arithmetic` reads a part `x ∈ a ..< b`, and a fact `x ∉ a ..< b`, as
//!   the bounds (SW-8752).
//!
//! It is made only in the second check of a definition that fails without
//! ([`crate::further`], SW-8340).
//!
//! **After that**, where nothing else is left for the second check, a
//! search that has three things more: the witness of an `∃` part is what the
//! shape of its fact allows alone, as an unknown of a premise is (SW-8548);
//! a listed term whose `_` nothing would settle is passed over
//! ([`settling_items`], SW-8302); and a fact or listed term that concludes an
//! `∧` or a record of proofs is applied for a part of it, `(mk c).left`, or
//! for the whole ([`Search::apply_for_a_part`], SW-4524).
//!
//! It never splits data or an `∨`, rewrites with a lemma, unfolds to
//! search, or uses a lemma that isn't in scope or listed. The facts are
//! computed once, when they are taken apart; candidates are matched to a
//! part by the head of their conclusion before anything is unified.
//!
//! The term is the facts' parts as `let`s, `Exists.elim`, `J` for each
//! substitution, and applications of the facts and listed terms; the kernel
//! checks it. What it would be written as, for `check --expand-facts`, is
//! recorded beside it ([`Txt`]), in the form a person writes: `imp h.left`.

use std::rc::Rc;
use stitchwort_core::ProofMark;

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, conv, eval, force};
use stitchwort_core::{DataId, DefId, Icit, Name, Sort, Term, Value};
use stitchwort_syntax::ast::{self, Expr};
use stitchwort_syntax::{Diagnostic, Span};

use crate::Global;
use crate::check::{Ctx, Result, builtin_ctor, builtin_def, check};
use crate::undo::Snapshot;
use crate::unread::{Against, Named, read_fact, says};
use crate::walk::{Piece, WalkExpansion};

/// How deep a premise's proof may apply facts in turn: three chained
/// implications need three (SW-4483 §4.2).
const MAX_DEPTH: usize = 3;

/// The most applications one `byFacts` tries, over all its parts. A
/// passing proof should be far from it (SW-4483 §4.7).
pub(crate) const ATTEMPTS: usize = 200;

/// The most parts one `byFacts` takes its facts apart into. Taking a fact
/// apart always ends (each part is a strict part of it); this bounds the
/// cost of a large context, not its depth: a `&&` chain of any length is
/// read to its end.
const MAX_PARTS: usize = 1000;

/// The most variables one branch of the search substitutes: a budget given
/// back when the branch fails.
const MAX_SUBSTITUTIONS: usize = 16;

/// The most steps one further search takes ([`further_search`]). In the
/// lending library's proofs, over goals of 60,000 nodes, a search takes
/// up to 0.6 million.
const FURTHER_STEPS: u64 = 4_000_000;

/// The most steps one look at whether a further search has more to go on takes
/// ([`worth_it`]).
const LOOK_STEPS: u64 = 20_000;

/// The prefix of the names of the parts `byFacts` binds: not one a program
/// can write.
const PART: &str = "%part";

/// Stands in the text for a part no term a person writes gives (a field's
/// equation): a proof that uses one isn't expanded.
const UNWRITTEN: &str = "\u{0}";

/// A listed term no part used.
pub(crate) const UNUSED_ITEM: &str = "L-FACTS-UNUSED";

/// `byFacts` where nothing says what it proves.
pub(crate) fn no_goal(_cx: &Ctx, expr: &Expr) -> Diagnostic {
    Diagnostic::error("E-FACTS", "`byFacts` needs to know what it proves")
        .with_label(expr.span(), "the expected type isn't known here")
        .with_note("give it a type: `(byFacts: P)`")
}

/// `byFacts` against the goal `expected`; one that fails while the goal
/// holds an unknown the declaration will still settle waits for it.
pub(crate) fn check_facts(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    crate::queue::tactic_or_wait(cx, expr, expected, facts_goal)
}

/// What a proof found is written as: pieces of text and of the source.
#[derive(Clone, Debug, Default)]
struct Txt(Vec<Piece>);

impl Txt {
    fn s(text: impl Into<String>) -> Txt {
        Txt(vec![Piece::Text(text.into())])
    }

    fn then(mut self, other: Txt) -> Txt {
        self.0.extend(other.0);
        self
    }

    fn word(self, text: &str) -> Txt {
        self.then(Txt::s(text))
    }

    /// Whether the text is one word or a chain of fields, of a word or of
    /// something in brackets (`(law n).backward`), so needs no brackets as an
    /// argument. A quoted item was bracketed when listed.
    fn atomic(&self) -> bool {
        let texts = || {
            self.0.iter().filter_map(|p| match p {
                Piece::Text(t) => Some(t.as_str()),
                _ => None,
            })
        };
        // A bracket in a text or a character is none.
        if texts().any(|t| t.contains(['"', '\''])) {
            return !texts().any(|t| t.contains([' ', '\n']));
        }
        let mut open = 0usize;
        texts().flat_map(str::chars).all(|c| {
            match c {
                '(' => open += 1,
                ')' => open = open.saturating_sub(1),
                _ => {}
            }
            open > 0 || !matches!(c, ' ' | '\n')
        })
    }

    /// As an argument or before a `.`: bracketed unless atomic.
    fn arg(self) -> Txt {
        if self.atomic() {
            self
        } else {
            Txt::s("(").then(self).word(")")
        }
    }

    fn field(self, name: &str) -> Txt {
        self.arg().word(&format!(".{name}"))
    }

    /// As the rule or the target of a `rewrite`: bracketed if it is a
    /// `rewrite` itself, `rewrite (rewrite h at k) at l`.
    fn in_rewrite(self) -> Txt {
        match self.0.first() {
            Some(Piece::Text(t)) if t.starts_with("rewrite ") => self.arg(),
            _ => self,
        }
    }

    /// `f a b`, the arguments bracketed as needed.
    fn applied(self, args: Vec<Txt>) -> Txt {
        let mut out = if args.is_empty() { self } else { self.arg() };
        for a in args {
            out = out.word(" ").then(a.arg());
        }
        out
    }
}

/// A fact in scope: a hypothesis or a part of one, by level.
#[derive(Clone)]
struct Fact {
    level: usize,
    text: Txt,
    /// The head of its conclusion, past its `∀`s and `→`s.
    key: Option<Key>,
    /// Whether it takes arguments: something phase 2 applies.
    function: bool,
}

/// A term the brackets list.
struct Item {
    term: Term,
    /// The level it was elaborated at: its term is shifted to where it is
    /// used.
    at: usize,
    ty: Value,
    text: Txt,
    key: Option<Key>,
    span: Span,
    /// How an error names it: as written where that is short, else by position.
    written: String,
    used: bool,
}

/// The head of a proposition, for matching a conclusion to a goal before
/// unifying them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Key {
    Eq,
    Data(DataId),
    Def(DefId),
    Var(usize),
    /// A variable the conclusion binds itself, or an unknown: fits any
    /// goal.
    Any,
}

/// Something phase 1 put around the rest of the proof.
enum Wrap {
    /// A part of a fact, `let %partN: ty := value`.
    Let(Name, Term, Term),
    /// An introduced `∀` or `→`.
    Lam(Name, Icit, String),
    /// An `∃` fact opened: `Exists.elim h (x hx => rest)`, `head` being
    /// `Exists.elim` applied to its implicit arguments and `h`.
    Exists {
        head: Term,
        witness: String,
        fact: String,
        text: Txt,
    },
    /// A variable replaced: `J motive rest equation`.
    Subst {
        motive: Term,
        equation: Term,
        text: Txt,
    },
}

/// A part of the goal phase 2 didn't close.
struct Open {
    goal: String,
    near: Vec<String>,
}

/// One `byFacts`, while it runs.
struct Search<'a> {
    facts: Vec<Fact>,
    /// Names the list `facts` is now: a list is never changed in place, so
    /// two moments with the same version have the same facts at the same
    /// levels. Keys the caches below.
    version: u64,
    versions: u64,
    items: Vec<Item>,
    attempts: usize,
    over: bool,
    substitutions: usize,
    /// Whether the substitution budget, or the part limit, stopped
    /// something: said in `E-FACTS`.
    substitutions_over: bool,
    parts_over: bool,
    body: Option<&'a Expr>,
    open: Vec<Open>,
    parts: usize,
    span: Span,
    /// Fact lists in which no two facts refute each other.
    consistent: stitchwort_core::collections::HashSet<u64>,
    /// The fact lists and heads of a part for which it was asked whether a
    /// rule concludes in parts ([`Search::concludes_in_a_part`]).
    looked: stitchwort_core::collections::HashSet<(u64, Option<Key>)>,
    /// Parts that failed, by the facts and the goal as shown, with the
    /// least depth they failed at: they fail again at that depth or deeper.
    failed: stitchwort_core::collections::HashMap<(u64, usize, String), usize>,
    /// The parts being proved, outermost first: a premise that is one of
    /// them would need itself.
    ancestors: Vec<Value>,
    /// How many premises were cut as an ancestor: a failure that cut one
    /// depends on where it was tried, so isn't remembered.
    pruned: usize,
    /// For the part being tried at the top: each candidate applied whose
    /// premise nothing closed, and that premise.
    premise_failed: Vec<(String, String)>,
    /// The part [`Search::define`] just bound and its type as given, calls
    /// kept folded where the reading that gave it kept them: the type it
    /// is bound with is evaluated again, which unfolds them, and the
    /// reader picks a test's reading by its function as written (`c == d`
    /// on `Char` unfolded is `c.code.equal d.code`, which reads as the
    /// codes' equation, not `c = d`). Taken by the [`Search::add`] that
    /// follows.
    written: Option<(usize, Value)>,
    /// Whether this is a further search ([`further_search`]).
    further: bool,
    /// Whether the search met something only a further one uses.
    has_more: bool,
    /// Whether this is a further search with the ways added later
    /// ([`crate::further::Checks::allowed_alone`]).
    later: bool,
    /// Whether the search met something only such a one uses.
    has_later: bool,
}

/// What a rule being applied is called in `E-FACTS`, and its conclusion with
/// the part it has to be, where that waits for its premises to fix what it
/// says too little of ([`conclusion_waits`]).
struct Rule<'r> {
    name: &'r str,
    waiting: Option<(Value, &'r Value)>,
}

/// The facts as they were, to put back after a branch.
struct Saved {
    facts: Vec<Fact>,
    version: u64,
    substitutions: usize,
}

fn facts_goal(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let Expr::Facts(call) = expr else {
        unreachable!("only called on `byFacts`")
    };
    // A search for data would return whichever value fits first.
    if !crate::cases::is_proposition(cx, expected)? {
        return Err(Diagnostic::error(
            "E-FACTS",
            format!(
                "`byFacts` proves propositions, and `{}` isn't one",
                cx.show(expected)
            ),
        )
        .with_label(call.keyword, "this needs a value, not a proof")
        .with_note("write the value; `byFacts` is for a proposition, such as `a ∧ b` or `x < y`"));
    }
    let before_items = Snapshot::take(cx);
    let mut items = Vec::new();
    for item in &call.items {
        let (term, ty) = crate::check::infer(cx, item)?;
        let text = match item {
            Expr::Var(_) | Expr::Field(..) => Txt(vec![Piece::Source(item.span())]),
            _ => Txt(vec![
                Piece::Text("(".into()),
                Piece::Source(item.span()),
                Piece::Text(")".into()),
            ]),
        };
        let key = conclusion_key(cx, &ty)?;
        items.push(Item {
            term,
            at: cx.level(),
            ty,
            text,
            key,
            span: item.span(),
            written: crate::omega::written(item)
                .unwrap_or_else(|| format!("item {}", items.len() + 1)),
            used: false,
        });
    }
    let before_run = Snapshot::take(cx);
    let mut search = Search::new(call, items);
    let first = search.run(cx, expected);
    let (found, search) = match first {
        Ok(Some(found)) => settling_items(
            cx,
            call,
            expected,
            (found, search),
            &before_items,
            before_run,
        )?,
        // Not a search that found nothing: its code may tell the caller
        // something `E-FACTS` doesn't.
        Err(e) => return Err(e),
        Ok(None) => {
            let error = crate::silent::noted(cx, "byFacts", expected, search.error(cx, call));
            match further_search(cx, call, expected, search, &before_items)? {
                Some(found) => found,
                None => return Err(error),
            }
        }
    };
    let (term, text) = found;
    search.warn_unused(cx);
    // Every check is recorded, one with no written form too: a call
    // checked once per case must have found the same term in each.
    cx.e.session.facts.borrow_mut().push(WalkExpansion {
        span: call.span,
        pieces: text.0,
        trace: Vec::new(),
    });
    Ok(term)
}

/// The search made again where the first, `failed`, found nothing, with what
/// [the module](self) lists; `None` if there is nothing that it adds, if it
/// is left to the second check, or if it finds nothing either. `before_items`
/// is from before the listed terms were elaborated.
///
/// - Not with `then t`, or a chain of `byFacts then (byFacts then …)` would
///   try each `t` twice.
/// - Where the goal holds an unknown, the caller waits for it, or tries
///   another way that settles it. Nor may the search fix an unknown that
///   isn't its own.
/// - Its steps have a limit, which it is a failure to run out of, not an
///   error: a case's fact can be as costly to compute as it likes.
fn further_search<'a>(
    cx: &mut Ctx,
    call: &'a ast::Facts,
    expected: &Value,
    failed: Search<'a>,
    before_items: &Snapshot,
) -> Result<Option<((Term, Txt), Search<'a>)>> {
    let has_more = failed.has_more || !unwritten_facts(cx).is_empty();
    if call.body.is_some() {
        return Ok(None);
    }
    let mut failed = failed;
    if failed.has_later {
        let total = crate::known_arms::steps(cx.e);
        let further = &cx.e.decl.further;
        if let Some(allowed) = further.allowed_alone(call.span, total, FURTHER_STEPS) {
            let items = std::mem::take(&mut failed.items);
            let (found, search) = searched(cx, call, expected, items, before_items, allowed, true)?;
            if let Some(found) = found {
                return Ok(Some((found, search)));
            }
            failed.items = search.items;
        }
    }
    if !has_more && cx.unnamed_scrutinees().is_empty() {
        return Ok(None);
    }
    let total = crate::known_arms::steps(cx.e);
    let Some(allowed) = cx.e.decl.further.allowed(call.span, total, FURTHER_STEPS) else {
        return Ok(None);
    };
    if !has_more {
        wants_equations(cx, call, expected, failed.items, allowed)?;
        return Ok(None);
    }
    let (found, search) = searched(
        cx,
        call,
        expected,
        failed.items,
        before_items,
        allowed,
        false,
    )?;
    if let Some(found) = found {
        return Ok(Some((found, search)));
    }
    let total = crate::known_arms::steps(cx.e);
    if let Some(allowed) = (cx.e.decl.further).allowed(call.span, total, FURTHER_STEPS) {
        wants_equations(cx, call, expected, search.items, allowed)?;
    }
    Ok(None)
}

/// One further search with the listed terms `items`, within `allowed` steps,
/// with the ways added later if `later`. What it did is undone if it finds
/// nothing.
fn searched<'a>(
    cx: &mut Ctx,
    call: &'a ast::Facts,
    expected: &Value,
    items: Vec<Item>,
    before_items: &Snapshot,
    allowed: u64,
    later: bool,
) -> Result<(Option<(Term, Txt)>, Search<'a>)> {
    let snapshot = Snapshot::take(cx);
    let mut search = Search::new(call, items);
    search.further = true;
    search.later = later;
    let limits = stitchwort_core::Limits {
        work: allowed,
        stack: 128 * 1024,
        size: 100_000,
        frames: 10_000,
        native_frames: 10_000,
    };
    let before = cx.g().machine.budget.total_work();
    let found = crate::omega::within_try(cx, limits, |cx| {
        if crate::cases::holds_unknown(cx, expected)? {
            return Ok(None);
        }
        search.run(cx, expected)
    });
    let took = cx.g().machine.budget.total_work() - before;
    let found = match found {
        Some(Err(e)) if crate::undo::fatal(&e) => return Err(e),
        Some(Ok(found)) => found.filter(|_| {
            let own = before_items.metas();
            snapshot.solved_since(cx).iter().all(|&m| m >= own)
        }),
        None => {
            cx.e.decl.further.ran_out();
            None
        }
        _ => None,
    };
    (cx.e.decl.further).tried(call.span, found.is_some(), took);
    if found.is_none() {
        snapshot.restore(cx);
    }
    Ok((found, search))
}

/// `first`, what the search found, or where a listed term that it used is left
/// with a `_` of its own that nothing settled (`byFacts [rule _]`), what a
/// search that doesn't take such a use finds, if anything: the `_` would be
/// refused once the definition is done (SW-8302). `before` is from before the
/// first search.
fn settling_items<'a>(
    cx: &mut Ctx,
    call: &'a ast::Facts,
    expected: &Value,
    first: ((Term, Txt), Search<'a>),
    before_items: &Snapshot,
    before: Snapshot,
) -> Result<((Term, Txt), Search<'a>)> {
    let (found, mut search) = first;
    let mut unsettled = false;
    for item in search.items.iter().filter(|item| item.used) {
        unsettled = unsettled || item_waits(cx, item)?;
    }
    if !unsettled || call.body.is_some() {
        return Ok((found, search));
    }
    let total = crate::known_arms::steps(cx.e);
    let Some(allowed) = (cx.e.decl.further).allowed_alone(call.span, total, FURTHER_STEPS) else {
        return Ok((found, search));
    };
    before.restore(cx);
    let mut items = std::mem::take(&mut search.items);
    items.iter_mut().for_each(|item| item.used = false);
    let (settled, mut search) = searched(cx, call, expected, items, before_items, allowed, true)?;
    if let Some(settled) = settled {
        return Ok((settled, search));
    }
    let mut items = std::mem::take(&mut search.items);
    items.iter_mut().for_each(|item| item.used = false);
    let mut search = Search::new(call, items);
    let again = search.run(cx, expected)?;
    Ok((again.unwrap_or(found), search))
}

/// Whether the listed term `item` has an unknown of its own not yet solved. It
/// is read in its own context, a part of `cx`'s.
fn item_waits(cx: &Ctx, item: &Item) -> Result<bool> {
    let term = item.term.shift(&cx.g(), cx.level() - item.at, 0)?;
    has_unknown(cx, &cx.eval(&term)?)
}

/// Asks the unnamed `match`es around `cx` for their equations if a further
/// search with them, within `allowed` steps, proves `expected`. Nothing it
/// finds is kept: the arm is checked again with the equations in scope
/// (`matching::with_hidden_equation`), and the search made there.
fn wants_equations(
    cx: &mut Ctx,
    call: &ast::Facts,
    expected: &Value,
    items: Vec<Item>,
    allowed: u64,
) -> Result<()> {
    if cx.unnamed_scrutinees().is_empty() {
        return Ok(());
    }
    let mut search = Search::new(call, items);
    search.further = true;
    let before = cx.g().machine.budget.total_work();
    let limits = crate::omega::try_limits(allowed);
    let wants = crate::omega::wants_equations(cx, limits, |cx| {
        Ok(!crate::cases::holds_unknown(cx, expected)? && search.run(cx, expected)?.is_some())
    })?;
    let took = cx.g().machine.budget.total_work() - before;
    (cx.e.decl.further).tried(call.span, wants, took);
    Ok(())
}

/// The facts in scope that no one can write, by level, which only a further
/// search uses: those of the case of a `cases` this stands in (what its
/// splits say, and the sides and parts it took from facts), and the hidden
/// equations of the unnamed `match`es around it.
fn unwritten_facts(cx: &Ctx) -> Vec<usize> {
    (0..cx.level())
        .filter(|&l| {
            cx.name_of_level(l).is_some_and(|n| {
                n == crate::matching::TESTED
                    || crate::cases::is_case_fact(n) && cx.lookup(n) == Some(l)
            })
        })
        .collect()
}

impl<'a> Search<'a> {
    fn new(call: &'a ast::Facts, items: Vec<Item>) -> Search<'a> {
        Search {
            facts: Vec::new(),
            version: 0,
            versions: 0,
            items,
            attempts: 0,
            over: false,
            substitutions: 0,
            substitutions_over: false,
            parts_over: false,
            body: call.body.as_ref(),
            open: Vec::new(),
            parts: 0,
            span: call.span,
            consistent: Default::default(),
            looked: Default::default(),
            failed: Default::default(),
            ancestors: Vec::new(),
            pruned: 0,
            premise_failed: Vec::new(),
            written: None,
            further: false,
            has_more: false,
            later: false,
            has_later: false,
        }
    }

    /// Both phases on `expected`: its proof, or `None` with what is left
    /// open recorded.
    fn run(&mut self, cx: &mut Ctx, expected: &Value) -> Result<Option<(Term, Txt)>> {
        let mark = cx.mark();
        let found = (|| -> Result<Option<(Term, Txt)>> {
            let mut wraps = Vec::new();
            let hypotheses: Vec<usize> = (0..cx.level())
                .filter(|&l| {
                    cx.name_of_level(l)
                        .is_some_and(|n| !n.starts_with('%') && cx.lookup(n) == Some(l))
                })
                .filter(|&l| !crate::spared_facts::left_out(cx, l))
                .collect();
            let cases = if self.further {
                unwritten_facts(cx)
            } else {
                Vec::new()
            };
            for level in hypotheses {
                let name = cx.name_of_level(level).unwrap_or_default().to_string();
                self.add(cx, level, Txt::s(name), expected, &mut wraps, 0)?;
            }
            for level in cases {
                let text = Txt::s(format!("{UNWRITTEN}(what the case says)"));
                self.add(cx, level, text, expected, &mut wraps, 0)?;
            }
            self.node(cx, expected.clone(), wraps, 0, true, false)
        })();
        cx.reset(mark);
        crate::timings::facts_attempts(self.attempts);
        Ok(found?.filter(|_| self.open.is_empty()))
    }

    fn save(&self) -> Saved {
        Saved {
            facts: self.facts.clone(),
            version: self.version,
            substitutions: self.substitutions,
        }
    }

    fn restore(&mut self, saved: Saved) {
        self.facts = saved.facts;
        self.version = saved.version;
        self.substitutions = saved.substitutions;
    }

    /// Gives the fact list just changed a version of its own.
    fn changed(&mut self) {
        self.versions += 1;
        self.version = self.versions;
    }

    /// Counts one attempt; false once past the limit.
    fn count(&mut self) -> bool {
        self.attempts += 1;
        if self.attempts > ATTEMPTS {
            self.over = true;
        }
        !self.over
    }

    /// Adds the variable at `level`, of a type that may be a fact, and its
    /// parts, opening an `∃` around the rest of the proof of `goal`.
    fn add(
        &mut self,
        cx: &mut Ctx,
        level: usize,
        text: Txt,
        goal: &Value,
        wraps: &mut Vec<Wrap>,
        depth: usize,
    ) -> Result<()> {
        cx.g().machine.budget.nesting(crate::check::PASS)?;
        let g = cx.g();
        let ty = cx.types[level].clone();
        // Its type as given, for taking a conjunction apart and reading a
        // test: the sides and the test as the reading wrote them.
        let written = match self.written.take() {
            Some((l, written)) if l == level => written,
            _ => ty.clone(),
        };
        if !is_fact(cx, &ty)? {
            return Ok(());
        }
        // A part that is a fact already (a reading of `n < 9` is `n ≤ 8`,
        // which reads as itself) adds nothing.
        if depth > 0 {
            for f in &self.facts {
                if says(cx, f.level, &ty)? {
                    return Ok(());
                }
            }
        }
        let key = conclusion_key(cx, &ty)?;
        let function = matches!(force(&g, ty.clone())?, Value::Pi(..));
        self.facts.push(Fact {
            level,
            text: text.clone(),
            key,
            function,
        });
        self.changed();
        if self.parts >= MAX_PARTS {
            self.parts_over = true;
            return Ok(());
        }
        let reg = g.env.registry();
        let at = |cx: &Ctx| Term::Var(cx.level() - 1 - level);
        match force(&g, ty.clone())? {
            Value::Data(d, args) if reg.is_data(Builtin::And, d) && args.len() == 2 => {
                let sides = match force(&g, written)? {
                    Value::Data(w, sides) if w == d && sides.len() == 2 => sides,
                    _ => args.clone(),
                };
                for (side, field, part_ty) in [
                    (Builtin::AndLeft, "left", &sides[0]),
                    (Builtin::AndRight, "right", &sides[1]),
                ] {
                    // Read back here: the left side's parts are bound by now.
                    let (p, q) = (
                        cx.quote_or_written(&args[0])?,
                        cx.quote_or_written(&args[1])?,
                    );
                    let head = Term::Def(builtin_def(cx, side)?);
                    let head = Term::app_icit(
                        Term::app_icit(head, p.clone(), Icit::Implicit),
                        q.clone(),
                        Icit::Implicit,
                    );
                    let proof = Term::app(head, at(cx));
                    let part = self.define(cx, part_ty.clone(), proof, wraps)?;
                    self.add(cx, part, text.clone().field(field), goal, wraps, depth + 1)?;
                }
            }
            Value::Data(d, args) if reg.is_data(Builtin::Exists, d) && args.len() == 2 => {
                self.open_exists(cx, level, &args[0], &args[1], text, goal, wraps, depth)?;
            }
            Value::Data(d, args) if is_record_of_proofs(cx, d) => {
                let data = g.data(d);
                let ctor = &data.ctors()[0];
                let np = data.params().len();
                let key = cx.e.data_key(d);
                for (i, (name, field_ty)) in ctor.fields.iter().enumerate() {
                    // A field's type is under the earlier fields, which it
                    // doesn't mention (`is_record_of_proofs`).
                    let env: Vec<Value> = args[..np]
                        .iter()
                        .cloned()
                        .chain(std::iter::repeat_n(Value::Refl, i))
                        .collect();
                    let mut part_ty = eval(&g, &env, field_ty)?;
                    let proof = if data.eta() {
                        Term::Proj(d, i, Rc::new(at(cx)))
                    } else {
                        let key = crate::Elaborator::member_key(&key, name.as_ref());
                        let Some((Global::Def(accessor), _)) = cx.e.scope.get(&key) else {
                            continue;
                        };
                        match apply_global(cx, accessor, vec![(at(cx), ty.clone())], None)? {
                            Some((term, result)) => {
                                part_ty = result;
                                term
                            }
                            None => continue,
                        }
                    };
                    let part = self.define(cx, part_ty, proof, wraps)?;
                    self.add(cx, part, text.clone().field(name), goal, wraps, depth + 1)?;
                }
            }
            Value::Eq(..) => {
                let fact = (&ty, Named::Level(level));
                let reading = read_fact(&*cx, fact, Against::Nothing, |cx| {
                    self.read(cx, level, &written, depth)
                })?;
                if let Some(reading) = reading.flatten() {
                    let (proof, part_ty) = reading;
                    let part = self.define(cx, part_ty, proof, wraps)?;
                    self.add(cx, part, text.clone().field("read"), goal, wraps, depth + 1)?;
                }
                self.take_equation_apart(cx, level, text, goal, wraps, depth)?;
            }
            // `p n = False` reads as `¬(p n = True)`, which says no more.
            Value::Pi(..) if self.further => {
                if let Some((proof, says, lemma)) = other_value(cx, at(cx), &ty)?
                    && !self.has_fact(cx, &says)?
                {
                    let part = self.define(cx, says, proof, wraps)?;
                    let text = Txt::s(lemma).applied(vec![Txt::s("_"), text]);
                    self.add(cx, part, text, goal, wraps, depth + 1)?;
                }
            }
            Value::Pi(..) if !self.has_more => {
                self.has_more = worth_it(cx, |cx| match other_value(cx, at(cx), &ty)? {
                    Some((_, says, _)) => Ok(!self.has_fact(cx, &says)?),
                    None => Ok(false),
                });
            }
            _ => {}
        }
        Ok(())
    }

    /// Whether a fact in the list says `ty`.
    fn has_fact(&self, cx: &Ctx, ty: &Value) -> Result<bool> {
        for f in &self.facts {
            if says(cx, f.level, ty)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// What a test fact at `level` reads as, if anything
    /// (docs/proposals/bool-as-proposition.md §9).
    fn read(
        &self,
        cx: &Ctx,
        level: usize,
        ty: &Value,
        depth: usize,
    ) -> Result<Option<(Term, Value)>> {
        if crate::reading::test_fact(cx, ty)?.is_none() {
            return Ok(None);
        }
        let proof = Term::Var(cx.level() - 1 - level);
        let ty = if depth == 0 {
            crate::reading::term_as_written(cx, &proof, ty)?
        } else {
            ty.clone()
        };
        crate::reading::hypothesis_reads(cx, &proof, &ty)
    }

    /// Binds a part, `let %partN: ty := proof`, and gives its level.
    fn define(
        &mut self,
        cx: &mut Ctx,
        ty: Value,
        proof: Term,
        wraps: &mut Vec<Wrap>,
    ) -> Result<usize> {
        self.parts += 1;
        let name = format!("{PART}{}", self.parts);
        let ty_term = cx.quote_or_written(&ty)?;
        let written = ty;
        // Evaluated again from its reading back, so that unknowns solved
        // on the way (an accessor's implicit arguments) are gone from it.
        let ty = cx.eval(&ty_term)?;
        wraps.push(Wrap::Let(
            name.as_str().into(),
            ty_term.clone(),
            proof.clone(),
        ));
        cx.define(Some(&name), name.as_str().into(), ty, ty_term, proof)?;
        self.written = Some((cx.level() - 1, written));
        Ok(cx.level() - 1)
    }

    /// Opens the `∃` fact at `level`, `Exists a p`: a witness and its fact
    /// are bound, and the rest of the proof of `goal` is under them.
    #[allow(clippy::too_many_arguments)]
    fn open_exists(
        &mut self,
        cx: &mut Ctx,
        level: usize,
        a: &Value,
        p: &Value,
        text: Txt,
        goal: &Value,
        wraps: &mut Vec<Wrap>,
        depth: usize,
    ) -> Result<()> {
        let g = cx.g();
        let Some(elim) = lookup_def(cx, "Exists.elim") else {
            return Ok(());
        };
        let h = Term::Var(cx.level() - 1 - level);
        // `Exists.elim h : (∀ x => p x → goal) → goal`, its implicit
        // arguments fixed by `h` and the goal.
        let Some((head, rest)) = apply_global(cx, elim, vec![(h, cx.types[level].clone())], None)?
        else {
            return Ok(());
        };
        let Value::Pi(_, Icit::Explicit, dom, cod, _) = force(&g, rest)? else {
            return Ok(());
        };
        let result = cod.apply(&g, cx.fresh_var(&dom))?;
        if !crate::undo::unify(cx, &result, goal)? {
            return Ok(());
        }
        let shown = match force(&g, p.clone())? {
            Value::Lam(name, ..) => name.to_string(),
            _ => "x".to_string(),
        };
        let witness = fresh(cx, if shown == "_" { "x" } else { &shown });
        let x = cx.level();
        cx.bind(&witness, a.clone());
        let fact_ty = stitchwort_core::value::apply(&g, p.clone(), cx.env[x].clone())?;
        let fact = fresh(cx, &format!("{witness}Fact"));
        cx.bind(&fact, fact_ty);
        wraps.push(Wrap::Exists {
            head,
            witness: witness.clone(),
            fact: fact.clone(),
            text,
        });
        self.add(cx, cx.level() - 1, Txt::s(fact), goal, wraps, depth + 1)
    }

    /// A fact `C a… = C b…` at `level` adds `aᵢ = bᵢ` for each field whose
    /// sides differ, as `cases` takes one apart.
    fn take_equation_apart(
        &mut self,
        cx: &mut Ctx,
        level: usize,
        text: Txt,
        goal: &Value,
        wraps: &mut Vec<Wrap>,
        depth: usize,
    ) -> Result<()> {
        let g = cx.g();
        let ty = cx.types[level].clone();
        let fact = (&ty, Named::Level(level));
        let parts = read_fact(&mut *cx, fact, Against::Nothing, |cx| {
            crate::cases::field_equations(cx, level)
        })?;
        let Some(parts) = parts.flatten() else {
            return Ok(());
        };
        // Built where they were found; each earlier part, taken apart in
        // turn, may have bound any number of parts since.
        let found_at = cx.level();
        let shown = Txt::s(format!("{UNWRITTEN}(a field of {})", plain(&text)));
        for (_, fact, proof) in parts {
            let proof = proof.shift(&g, cx.level() - found_at, 0)?;
            let part = self.define(cx, fact, proof, wraps)?;
            self.add(cx, part, shown.clone(), goal, wraps, depth + 1)?;
        }
        Ok(())
    }

    /// The proof of `goal` under `wraps`, phase 1 then phase 2 on each part.
    /// `top` for the goal `byFacts` was given, whose parts left open are
    /// recorded (or given to `then t`); a premise's proof just fails.
    fn node(
        &mut self,
        cx: &mut Ctx,
        goal: Value,
        mut wraps: Vec<Wrap>,
        depth: usize,
        top: bool,
        substitute: bool,
    ) -> Result<Option<(Term, Txt)>> {
        cx.g().machine.budget.nesting(crate::check::PASS)?;
        let goal = if substitute {
            self.substitute(cx, goal, &mut wraps)?
        } else {
            goal
        };
        let Some((mut term, mut text)) = self.split(cx, &goal, depth, top)? else {
            return Ok(None);
        };
        let mut params: Vec<String> = Vec::new();
        for wrap in wraps.into_iter().rev() {
            if matches!(wrap, Wrap::Exists { .. } | Wrap::Subst { .. }) && !params.is_empty() {
                text = lambda(&params, text);
                params.clear();
            }
            match wrap {
                Wrap::Let(name, ty, value) => term = Term::let_(name, ty, value, term),
                Wrap::Lam(name, icit, shown) => {
                    term = Term::Lam(name, icit, Rc::new(term), ProofMark::Unknown);
                    params.insert(0, shown);
                }
                Wrap::Exists {
                    head,
                    witness,
                    fact,
                    text: h,
                } => {
                    let body = Term::Lam(
                        witness.as_str().into(),
                        Icit::Explicit,
                        Rc::new(Term::Lam(
                            fact.as_str().into(),
                            Icit::Explicit,
                            Rc::new(term),
                            ProofMark::Unknown,
                        )),
                        ProofMark::Unknown,
                    );
                    term = Term::app(head, body);
                    text = Txt::s("match ")
                        .then(h)
                        .word(&format!(" with | Witness {witness} {fact} => "))
                        .then(text);
                }
                Wrap::Subst {
                    motive,
                    equation,
                    text: e,
                } => {
                    term = Term::transport(
                        Rc::new(motive),
                        Rc::new(term),
                        Rc::new(equation),
                        ProofMark::Unknown,
                    );
                    text = Txt::s("rewrite ").then(e).word(" then ").then(text);
                }
            }
        }
        if !params.is_empty() {
            text = lambda(&params, text);
        }
        Ok(Some((term, text)))
    }

    /// Phase 1 on the goal: introduced, or split into parts, each proved.
    fn split(
        &mut self,
        cx: &mut Ctx,
        goal: &Value,
        depth: usize,
        top: bool,
    ) -> Result<Option<(Term, Txt)>> {
        let g = cx.g();
        let reg = g.env.registry();
        let goal_now = force(&g, goal.clone())?;
        match &goal_now {
            Value::Pi(_, Icit::Explicit, ..) => {
                let saved = self.save();
                let mark = cx.mark();
                let found = (|| {
                    let mut wraps = Vec::new();
                    let mut bound = Vec::new();
                    let mut body_goal = goal_now.clone();
                    while let Value::Pi(name, Icit::Explicit, dom, cod, _) = body_goal {
                        let base = match name.as_ref() {
                            "" | "_" => "h",
                            n if n.starts_with('%') => "h",
                            n => n,
                        };
                        let shown = fresh(cx, base);
                        cx.bind(&shown, (*dom).clone());
                        let var = cx.last_var();
                        bound.push((cx.level() - 1, shown.clone()));
                        wraps.push(Wrap::Lam(shown.as_str().into(), Icit::Explicit, shown));
                        body_goal = force(&g, cod.apply(&g, var)?)?;
                    }
                    for (level, shown) in bound {
                        self.add(cx, level, Txt::s(shown), &body_goal, &mut wraps, 0)?;
                    }
                    self.node(cx, body_goal, wraps, depth, top, false)
                })();
                cx.reset(mark);
                self.restore(saved);
                found
            }
            Value::Data(d, args) if reg.is_data(Builtin::And, *d) && args.len() == 2 => {
                if let Some(found) = self.whole(cx, goal, depth)? {
                    return Ok(Some(found));
                }
                let mut proofs = Vec::new();
                let mut texts = Vec::new();
                let mut whole = true;
                for part in [&args[0], &args[1]] {
                    match self.split(cx, part, depth, top)? {
                        Some((t, s)) => {
                            proofs.push(t);
                            texts.push(s);
                        }
                        None => whole = false,
                    }
                }
                if !whole {
                    return Ok(None);
                }
                let text = Txt::s("Both").applied(texts);
                Ok(Some((Term::ctor(*d, 0, proofs), text)))
            }
            Value::Data(d, args) if is_record_of_proofs(cx, *d) => {
                if let Some(found) = self.whole(cx, goal, depth)? {
                    return Ok(Some(found));
                }
                let data = g.data(*d);
                let ctor = &data.ctors()[0];
                let np = data.params().len();
                let mut proofs = Vec::new();
                let mut texts = Vec::new();
                let mut whole = true;
                for (i, (name, field_ty)) in ctor.fields.iter().enumerate() {
                    let env: Vec<Value> = args[..np]
                        .iter()
                        .cloned()
                        .chain(std::iter::repeat_n(Value::Refl, i))
                        .collect();
                    let part = eval(&g, &env, field_ty)?;
                    match self.split(cx, &part, depth, top)? {
                        Some((t, s)) => {
                            proofs.push(t);
                            texts.push(Txt::s(format!("{name} = ")).then(s));
                        }
                        None => whole = false,
                    }
                }
                if !whole {
                    return Ok(None);
                }
                let mut text = Txt::s("{ ");
                for (i, t) in texts.into_iter().enumerate() {
                    if i > 0 {
                        text = text.word(", ");
                    }
                    text = text.then(t);
                }
                Ok(Some((Term::ctor(*d, 0, proofs), text.word(" }"))))
            }
            _ => {
                if let Some(found) = self.split_test(cx, &goal_now, depth, top)? {
                    return Ok(found);
                }
                self.part(cx, goal, depth, top)
            }
        }
    }

    /// A goal `(a && b) = True`: `Bool.andIntro` of its sides' proofs.
    /// `None` if the goal isn't one; `Some(None)` if a side wasn't proved.
    fn split_test(
        &mut self,
        cx: &mut Ctx,
        goal: &Value,
        depth: usize,
        top: bool,
    ) -> Result<Option<Option<(Term, Txt)>>> {
        let Some((test, true)) = crate::reading::test_fact(cx, goal)? else {
            return Ok(None);
        };
        let Some((a, b)) = and_sides(cx, &test)? else {
            return Ok(None);
        };
        let Some(intro) = lookup_def(cx, "Bool.andIntro") else {
            return Ok(None);
        };
        let tru = {
            let (d, c) = builtin_ctor(cx, Builtin::True)?;
            Value::Ctor(d, c, Vec::new().into())
        };
        let bool_ty = match force(&cx.g(), goal.clone())? {
            Value::Eq(a, ..) => (**a.rc()).clone(),
            _ => return Ok(None),
        };
        let side = |v: &Value| {
            Value::Eq(
                Rc::new(bool_ty.clone()).into(),
                Rc::new(v.clone()).into(),
                Rc::new(tru.clone()).into(),
            )
        };
        let mut proofs = Vec::new();
        let mut texts = Vec::new();
        for s in [side(&a), side(&b)] {
            match self.split(cx, &s, depth, top)? {
                Some((t, x)) => {
                    proofs.push((t, s));
                    texts.push(x);
                }
                None => return Ok(Some(None)),
            }
        }
        let Some((term, _)) = apply_global(cx, intro, proofs, Some(goal))? else {
            return Ok(None);
        };
        Ok(Some(Some((
            term,
            Txt::s("Std.Bool.andIntro").applied(texts),
        ))))
    }

    /// A part of the goal: closed directly, or by phase 2; at the top, left
    /// to `then t` or recorded as open.
    fn part(
        &mut self,
        cx: &mut Ctx,
        goal: &Value,
        depth: usize,
        top: bool,
    ) -> Result<Option<(Term, Txt)>> {
        if top {
            self.premise_failed.clear();
            self.ancestors.push(goal.clone());
            let found = self.try_part(cx, goal, depth);
            self.ancestors.pop();
            if let Some(found) = found? {
                return Ok(Some(found));
            }
        } else {
            let memo = (self.version, cx.level(), cx.show(goal));
            if self.failed.get(&memo).is_some_and(|&at| at <= depth) {
                return Ok(None);
            }
            for a in &self.ancestors {
                if conv(&cx.g(), cx.level(), a, goal)? {
                    self.pruned += 1;
                    return Ok(None);
                }
            }
            let pruned = self.pruned;
            self.ancestors.push(goal.clone());
            let found = self.try_part(cx, goal, depth);
            self.ancestors.pop();
            let found = found?;
            if found.is_none() && self.pruned == pruned && !self.over {
                let at = self.failed.entry(memo).or_insert(depth);
                *at = (*at).min(depth);
            }
            return Ok(found);
        }
        if let Some(body) = self.body {
            let term = check(cx, body, goal)?;
            return Ok(Some((term, Txt(vec![Piece::Source(body.span())]).arg())));
        }
        let near = self.near(cx, goal)?;
        self.open.push(Open {
            goal: cx.show(goal),
            near,
        });
        Ok(None)
    }

    /// A part closed directly, by an `∃`'s witness, by phase 2, or, with an
    /// equation in scope, substituted and tried again: kept only if that
    /// closes it, so `then t` and `E-FACTS` see the part as written.
    fn try_part(
        &mut self,
        cx: &mut Ctx,
        goal: &Value,
        depth: usize,
    ) -> Result<Option<(Term, Txt)>> {
        if let Some(found) = self.direct(cx, goal)? {
            return Ok(Some(found));
        }
        if let Some(found) = self.witness(cx, goal, depth)? {
            return Ok(Some(found));
        }
        if let Some(found) = self.search(cx, goal, depth)? {
            return Ok(Some(found));
        }
        if self.substitution(cx, goal)?.is_some() {
            if self.substitutions >= MAX_SUBSTITUTIONS {
                self.substitutions_over = true;
                return Ok(None);
            }
            let mark = cx.mark();
            let saved = self.save();
            // The same part again, under other facts: not a premise that
            // needs itself.
            let this = self.ancestors.pop();
            let found = self.node(cx, goal.clone(), Vec::new(), depth, false, true);
            self.ancestors.extend(this);
            cx.reset(mark);
            self.restore(saved);
            return found;
        }
        Ok(None)
    }

    /// Phase 1's closers: computing, a fact (an equation either way round),
    /// two facts that refute each other.
    fn direct(&mut self, cx: &mut Ctx, goal: &Value) -> Result<Option<(Term, Txt)>> {
        let g = cx.g();
        let reg = g.env.registry();
        let goal_now = force(&g, goal.clone())?;
        if let Value::Eq(_, l, r) = &goal_now
            && cx.conv_now(l, r)?
        {
            return Ok(Some((Term::Refl, Txt::s("byComputing"))));
        }
        if let Value::Data(d, _) = &goal_now
            && reg.data(Builtin::Unit) == Some(*d)
        {
            let (d, c) = builtin_ctor(cx, Builtin::Trivial)?;
            return Ok(Some((Term::Ctor(d, c, Vec::new()), Txt::s("()"))));
        }
        let goal_key = key(cx, &goal_now, cx.level())?;
        for fact in self.facts.iter().rev() {
            if !fits(fact.key, goal_key) {
                continue;
            }
            if says(cx, fact.level, goal)? {
                return Ok(Some((
                    Term::Var(cx.level() - 1 - fact.level),
                    fact.text.clone(),
                )));
            }
        }
        if let Value::Eq(a, l, r) = &goal_now {
            for fact in self.facts.iter().rev() {
                let Value::Eq(_, fl, fr) = force(&g, cx.types[fact.level].clone())? else {
                    continue;
                };
                let named = (&cx.types[fact.level], Named::Level(fact.level));
                let turned = read_fact(&*cx, named, Against::Goal, |cx| {
                    Ok(conv(&g, cx.level(), &fl, r)? && conv(&g, cx.level(), &fr, l)?)
                })?;
                if turned == Some(true) {
                    let fact_term = Term::Var(cx.level() - 1 - fact.level);
                    let term = flipped_equation(cx, a.rc(), &fl, &fr, fact_term)?;
                    let text = Txt::s("Eq.flipped").applied(vec![fact.text.clone()]);
                    return Ok(Some((term, text)));
                }
            }
        }
        // Whether the facts refute each other doesn't depend on the part:
        // looked for once per list of facts.
        if self.consistent.contains(&self.version) {
            return Ok(None);
        }
        if let Some((void, text)) = self.refuted(cx)? {
            let term = crate::cases::absurd(cx, void, goal)?;
            return Ok(Some((term, text.field("impossible"))));
        }
        let levels: Vec<usize> = self.facts.iter().rev().map(|f| f.level).collect();
        self.count();
        if let Some(term) = crate::cases::by_contradiction(cx, goal, &levels)? {
            return Ok(Some((term, Txt::s("cases"))));
        }
        if let Some(void) = crate::denied::void(cx, levels.iter().copied())? {
            let term = crate::cases::absurd(cx, void, goal)?;
            return Ok(Some((term, Txt::s("cases"))));
        }
        self.consistent.insert(self.version);
        Ok(None)
    }

    /// A proof of `Void` from the facts without a search: a fact of type
    /// `Void`, or `k: ¬a` beside a fact that is `a`.
    fn refuted(&self, cx: &Ctx) -> Result<Option<(Term, Txt)>> {
        let g = cx.g();
        let void = crate::check::builtin_data(cx, Builtin::Void)?;
        let at = |l: usize| Term::Var(cx.level() - 1 - l);
        for fact in self.facts.iter().rev() {
            match force(&g, cx.types[fact.level].clone())? {
                Value::Data(d, _) if d == void => {
                    return Ok(Some((at(fact.level), fact.text.clone())));
                }
                Value::Pi(_, Icit::Explicit, dom, cod, _) => {
                    let result = force(&g, cod.apply(&g, cx.fresh_var(&dom))?)?;
                    if !matches!(result, Value::Data(d, _) if d == void) {
                        continue;
                    }
                    for other in self.facts.iter().rev() {
                        if says(cx, other.level, &dom)? {
                            return Ok(Some((
                                Term::app(at(fact.level), at(other.level)),
                                fact.text.clone().applied(vec![other.text.clone()]),
                            )));
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(None)
    }

    /// Phase 2: a fact or listed term applied, its premises proved in turn;
    /// then `arithmetic`.
    fn search(&mut self, cx: &mut Ctx, goal: &Value, depth: usize) -> Result<Option<(Term, Txt)>> {
        if depth < MAX_DEPTH && !self.over {
            let goal_key = key(cx, &force(&cx.g(), goal.clone())?, cx.level())?;
            // A premise's proof puts back the facts it adds, so the list is
            // the same at each turn.
            for k in (0..self.facts.len()).rev() {
                let fact = &self.facts[k];
                if !fact.function || !fits(fact.key, goal_key) {
                    continue;
                }
                if let Some(found) = self.apply_fact(cx, k, &[], goal, depth)? {
                    return Ok(Some(found));
                }
                if self.over {
                    break;
                }
            }
            for i in 0..self.items.len() {
                if self.over || !fits(self.items[i].key, goal_key) {
                    continue;
                }
                if let Some(found) = self.apply_item(cx, i, &[], goal, depth)? {
                    return Ok(Some(found));
                }
            }
            if self.later {
                if let Some(found) = self.apply_for_a_part(cx, goal, goal_key, depth)? {
                    return Ok(Some(found));
                }
            } else if !self.has_later && self.looked.insert((self.version, goal_key)) {
                self.has_later = worth_it(cx, |cx| self.concludes_in_a_part(cx, goal_key));
            }
        }
        let now = force(&cx.g(), goal.clone())?;
        if (is_arithmetic(&now)
            || crate::omega::is_range_member(cx, goal)?
            || self.refutes_range(cx, &now)?)
            && self.count()
            && let Some(term) = self.arithmetic(cx, goal)?
        {
            return Ok(Some((term, self.arithmetic_text(cx))));
        }
        Ok(None)
    }

    /// [`Search::apply`] for the `k`-th fact, or the part of it at `path`.
    fn apply_fact(
        &mut self,
        cx: &mut Ctx,
        k: usize,
        path: &[usize],
        goal: &Value,
        depth: usize,
    ) -> Result<Option<(Term, Txt)>> {
        let fact = &self.facts[k];
        let term = Term::Var(cx.level() - 1 - fact.level);
        let ty = cx.types[fact.level].clone();
        let text = fact.text.clone();
        let name = plain(&text);
        self.apply(cx, term, ty, text, &name, path, goal, depth)
    }

    /// [`Search::apply`] for the `i`-th listed term, or the part of it at
    /// `path`: noted as used if it is.
    fn apply_item(
        &mut self,
        cx: &mut Ctx,
        i: usize,
        path: &[usize],
        goal: &Value,
        depth: usize,
    ) -> Result<Option<(Term, Txt)>> {
        let item = &self.items[i];
        let term = item.term.shift(&cx.g(), cx.level() - item.at, 0)?;
        let (ty, text) = (item.ty.clone(), item.text.clone());
        let name = item.written.clone();
        let used = self.items.iter().map(|i| i.used).collect::<Vec<_>>();
        let before = self.later.then(|| Snapshot::take(cx));
        if let Some(found) = self.apply(cx, term, ty, text, &name, path, goal, depth)? {
            match before {
                // Its `_` would be refused ([`settling_items`]).
                Some(before) if item_waits(cx, &self.items[i])? => before.restore(cx),
                _ => {
                    self.items[i].used = true;
                    return Ok(Some(found));
                }
            }
        }
        for (item, was) in self.items.iter_mut().zip(used) {
            item.used = was;
        }
        Ok(None)
    }

    /// A fact or listed term applied whose conclusion is an `∧` or a record of
    /// proofs with a part that `goal`, of head `goal_key`, may be: `(mk c).left`
    /// for `mk: r → p ∧ q` (SW-4524).
    fn apply_for_a_part(
        &mut self,
        cx: &mut Ctx,
        goal: &Value,
        goal_key: Option<Key>,
        depth: usize,
    ) -> Result<Option<(Term, Txt)>> {
        for k in (0..self.facts.len()).rev() {
            let fact = &self.facts[k];
            // One that isn't a function was taken apart.
            if !fact.function || !has_parts(cx, fact.key) {
                continue;
            }
            let ty = cx.types[fact.level].clone();
            for (path, key) in conclusion_parts(cx, &ty)? {
                if self.over {
                    return Ok(None);
                }
                if fits(key, goal_key)
                    && let Some(found) = self.apply_fact(cx, k, &path, goal, depth)?
                {
                    return Ok(Some(found));
                }
            }
        }
        for i in 0..self.items.len() {
            if !has_parts(cx, self.items[i].key) {
                continue;
            }
            let ty = self.items[i].ty.clone();
            for (path, key) in conclusion_parts(cx, &ty)? {
                if self.over {
                    return Ok(None);
                }
                if fits(key, goal_key)
                    && let Some(found) = self.apply_item(cx, i, &path, goal, depth)?
                {
                    return Ok(Some(found));
                }
            }
        }
        Ok(None)
    }

    /// Whether [`Search::apply_for_a_part`] has something to apply.
    fn concludes_in_a_part(&self, cx: &Ctx, goal_key: Option<Key>) -> Result<bool> {
        let facts = (self.facts.iter())
            .filter(|f| f.function)
            .map(|f| (f.key, &cx.types[f.level]));
        for (key, ty) in facts.chain(self.items.iter().map(|i| (i.key, &i.ty))) {
            if has_part_of(cx, key, ty, goal_key)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// A goal that is an `∧` or a record of proofs, by a fact or listed term
    /// that concludes the whole of it. Only in the last further search: its
    /// parts are looked for one at a time else, which can't always tell the
    /// unknowns of a rule that the whole does.
    fn whole(&mut self, cx: &mut Ctx, goal: &Value, depth: usize) -> Result<Option<(Term, Txt)>> {
        if !self.later {
            return Ok(None);
        }
        for a in &self.ancestors {
            if conv(&cx.g(), cx.level(), a, goal)? {
                self.pruned += 1;
                return Ok(None);
            }
        }
        self.ancestors.push(goal.clone());
        let found = self.search(cx, goal, depth);
        self.ancestors.pop();
        found
    }

    /// Whether `goal`, computed, is `Void` with a membership in a range among
    /// the facts, as `x ∉ a ..< b` is once it is introduced: `arithmetic`
    /// may refute it from the bounds.
    fn refutes_range(&self, cx: &Ctx, goal: &Value) -> Result<bool> {
        let Value::Data(d, _) = goal else {
            return Ok(false);
        };
        if *d != crate::check::builtin_data(cx, Builtin::Void)? {
            return Ok(false);
        }
        for fact in &self.facts {
            if crate::omega::is_range_member(cx, &cx.types[fact.level])? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `goal` by `arithmetic`; in a further search, and only where that
    /// fails, reading ranges as their bounds.
    fn arithmetic(&mut self, cx: &mut Ctx, goal: &Value) -> Result<Option<Term>> {
        let mut left = crate::omega::Left::default();
        for ranges in [false, true] {
            let found = crate::undo::attempt(cx, |cx| {
                crate::omega::prove_premise(cx, goal, self.span, ranges, &mut left)
            })?;
            if let Some(proof) = found.flatten() {
                return Ok(Some(proof));
            }
            if !left.range {
                break;
            }
            if !self.further {
                self.has_more = true;
                break;
            }
        }
        Ok(None)
    }

    /// A goal `∃ x => P x`: `Witness w proof`, `w` fixed by a fact that
    /// `P w` is, or that a side of it is if `P w` is an `∧`, the rest of it
    /// then proved as a premise is. The witness is never guessed: without
    /// such a fact, `None`, or in the last further search the value that the
    /// shape of a side allows alone ([`shape_fixes`]).
    fn witness(&mut self, cx: &mut Ctx, goal: &Value, depth: usize) -> Result<Option<(Term, Txt)>> {
        let g = cx.g();
        let reg = g.env.registry();
        let Value::Data(d, args) = force(&g, goal.clone())? else {
            return Ok(None);
        };
        if !reg.is_data(Builtin::Exists, d) || args.len() != 2 || depth >= MAX_DEPTH {
            return Ok(None);
        }
        let snapshot = Snapshot::take(cx);
        let saved = self.save();
        let found = (|| -> Result<Option<(Term, Txt)>> {
            let m = cx.fresh_meta_of(&args[0]);
            let premise = stitchwort_core::value::apply(&g, args[1].clone(), cx.eval(&m)?)?;
            let premise = force(&g, premise)?;
            let sides: Vec<Value> = match &premise {
                Value::Data(a, parts) if reg.is_data(Builtin::And, *a) && parts.len() == 2 => {
                    vec![premise.clone(), parts[0].clone(), parts[1].clone()]
                }
                _ => vec![premise.clone()],
            };
            let candidates: Vec<(usize, Txt)> = self
                .facts
                .iter()
                .rev()
                .map(|f| (f.level, f.text.clone()))
                .collect();
            // Each fact that fixes the witness, in turn, until one gives a
            // proof of the rest.
            let mut tried = false;
            for (k, side) in sides.iter().enumerate() {
                for (level, text) in &candidates {
                    let before = Snapshot::take(cx);
                    let ty = cx.types[*level].clone();
                    if !crate::undo::unify(cx, &ty, side)? {
                        continue;
                    }
                    if !solved(cx, &m)? {
                        before.restore(cx);
                        continue;
                    }
                    if tried && !self.count() {
                        before.restore(cx);
                        return Ok(None);
                    }
                    tried = true;
                    let proof = if k == 0 {
                        Some((Term::Var(cx.level() - 1 - level), text.clone()))
                    } else {
                        let premise = cx.eval(&cx.quote_folded(&premise)?)?;
                        let mark = cx.mark();
                        let saved = self.save();
                        let proof = self.node(cx, premise, Vec::new(), depth + 1, false, false);
                        cx.reset(mark);
                        self.restore(saved);
                        proof?
                    };
                    let Some(proof) = proof else {
                        before.restore(cx);
                        continue;
                    };
                    let shown = value_text(cx, &m)?;
                    let term = Term::ctor(d, 0, vec![m.clone(), proof.0]);
                    return Ok(Some((
                        term,
                        Txt::s("Witness").applied(vec![shown, proof.1]),
                    )));
                }
            }
            // The shape of a side may fix it, as `Some k = Some x` does.
            let binders = [(Icit::Explicit, args[0].clone(), m.clone())];
            if !self.later {
                let found = !self.has_later
                    && worth_it(cx, |cx| {
                        for side in &sides {
                            if !shape_fixes(cx, side, &binders)?.is_empty() {
                                return Ok(true);
                            }
                        }
                        Ok(false)
                    });
                self.has_later |= found;
                return Ok(None);
            }
            for side in &sides {
                let fixed = shape_fixes(cx, side, &binders)?;
                if fixed.is_empty() {
                    continue;
                }
                if !self.count() {
                    return Ok(None);
                }
                let before = Snapshot::take(cx);
                let mut fits = true;
                for (unknown, value) in &fixed {
                    fits = fits && crate::undo::unify(cx, unknown, value)?;
                }
                if fits && solved(cx, &m)? {
                    let premise = cx.eval(&cx.quote_folded(&premise)?)?;
                    let mark = cx.mark();
                    let saved = self.save();
                    let proof = self.node(cx, premise, Vec::new(), depth + 1, false, false);
                    cx.reset(mark);
                    self.restore(saved);
                    if let Some((proof, written)) = proof? {
                        let shown = value_text(cx, &m)?;
                        let term = Term::ctor(d, 0, vec![m.clone(), proof]);
                        let text = Txt::s("Witness").applied(vec![shown, written]);
                        return Ok(Some((term, text)));
                    }
                }
                before.restore(cx);
            }
            Ok(None)
        })();
        match found {
            Ok(Some(found)) => Ok(Some(found)),
            Err(e) if crate::undo::fatal(&e) => Err(e),
            _ => {
                snapshot.restore(cx);
                self.restore(saved);
                Ok(None)
            }
        }
    }

    /// `arithmetic`, listing the parts of facts that are comparisons: it
    /// reads hypotheses, not their parts.
    fn arithmetic_text(&self, cx: &Ctx) -> Txt {
        let parts: Vec<Txt> = self
            .facts
            .iter()
            .filter(|f| {
                cx.names[f.level].starts_with(PART)
                    && force(&cx.g(), cx.types[f.level].clone())
                        .is_ok_and(|ty| is_arithmetic(&ty) && !matches!(ty, Value::Pi(..)))
            })
            .map(|f| f.text.clone())
            .collect();
        if parts.is_empty() {
            return Txt::s("arithmetic");
        }
        let mut text = Txt::s("arithmetic [");
        for (i, p) in parts.into_iter().enumerate() {
            if i > 0 {
                text = text.word(", ");
            }
            text = text.then(p);
        }
        text.word("]")
    }

    /// `term: ty`, applied to fit `goal`: each unknown fixed by the goal or
    /// by a fact one of its premises is, each other premise proved to
    /// `depth + 1`. Undone if it doesn't fit. `name` is how `E-FACTS` names
    /// it. With a `path`, the part of its conclusion there has to fit
    /// ([`conclusion_parts`]).
    #[allow(clippy::too_many_arguments)]
    fn apply(
        &mut self,
        cx: &mut Ctx,
        term: Term,
        ty: Value,
        text: Txt,
        name: &str,
        path: &[usize],
        goal: &Value,
        depth: usize,
    ) -> Result<Option<(Term, Txt)>> {
        if !self.count() {
            return Ok(None);
        }
        let g = cx.g();
        let snapshot = Snapshot::take(cx);
        let found = (|| -> Result<Option<(Term, Txt)>> {
            // The binders, each an unknown for now.
            let mut binders: Vec<(Icit, Value, Term)> = Vec::new();
            let whole = ty.clone();
            let mut ty = ty;
            let mut steps = path.iter();
            loop {
                while let Value::Pi(_, icit, dom, cod, _) = force(&g, ty.clone())? {
                    if binders.len() > 32 {
                        return Ok(None);
                    }
                    let m = cx.fresh_meta_of(&dom);
                    let v = cx.eval(&m)?;
                    binders.push((icit, (*dom).clone(), m));
                    ty = cod.apply(&g, v)?;
                }
                let Some(&step) = steps.next() else {
                    break;
                };
                let Some((_, part)) = parts_of(cx, &ty)?.into_iter().nth(step) else {
                    return Ok(None);
                };
                ty = part;
            }
            let waiting = if !self.further {
                if !cx.unify(&ty, goal)? {
                    self.has_more =
                        self.has_more || worth_it(cx, |cx| conclusion_waits(cx, &ty, &binders));
                    return Ok(None);
                }
                None
            } else if crate::undo::unify(cx, &ty, goal)? {
                None
            } else if conclusion_waits(cx, &ty, &binders)? {
                Some((ty, goal))
            } else {
                return Ok(None);
            };
            let rule = Rule { name, waiting };
            // Which are premises: propositions not fixed by the goal.
            let mut premise = vec![false; binders.len()];
            for (i, (_, dom, m)) in binders.iter().enumerate() {
                premise[i] = !solved(cx, m)? && is_fact(cx, dom)?;
            }
            let mut proofs: Vec<Option<(Term, Txt)>> = vec![None; binders.len()];
            if !self.fit(cx, &binders, &premise, &mut proofs, 0, &rule, depth)? {
                return Ok(None);
            }
            if !path.is_empty() {
                return applied_part(cx, (term, whole, text), path, &binders, proofs);
            }
            let mut out = term.clone();
            let mut args = Vec::new();
            for ((icit, _, m), proof) in binders.iter().zip(proofs) {
                let (arg, shown) = match proof {
                    Some((t, s)) => (t, s),
                    None => (m.clone(), value_text(cx, m)?),
                };
                out = Term::app_icit(out, arg, *icit);
                if *icit == Icit::Explicit {
                    args.push(shown);
                }
            }
            Ok(Some((out, text.clone().applied(args))))
        })();
        match found {
            Ok(Some(found)) => Ok(Some(found)),
            Ok(None) => {
                snapshot.restore(cx);
                Ok(None)
            }
            Err(e) if crate::undo::fatal(&e) => Err(e),
            Err(_) => {
                snapshot.restore(cx);
                Ok(None)
            }
        }
    }

    /// The premises from the `i`-th on: one that still has an unknown takes
    /// each fact that fits it in turn, nearest first, each try an attempt;
    /// once none has, every value must be fixed (nothing is guessed) and the
    /// other premises are proved. Fills `proofs`; false if no choice works.
    #[allow(clippy::too_many_arguments)]
    fn fit(
        &mut self,
        cx: &mut Ctx,
        binders: &[(Icit, Value, Term)],
        premise: &[bool],
        proofs: &mut Vec<Option<(Term, Txt)>>,
        i: usize,
        rule: &Rule,
        depth: usize,
    ) -> Result<bool> {
        let Some(i) = (i..binders.len()).find(|&k| premise[k] && proofs[k].is_none()) else {
            return self.prove_premises(cx, binders, premise, proofs, rule, depth);
        };
        let dom = binders[i].1.clone();
        if !has_unknown(cx, &dom)? {
            // Proved with the rest, once every unknown is fixed.
            return self.fit_after(cx, binders, premise, proofs, i, rule, depth);
        }
        let candidates: Vec<(usize, Txt)> = self
            .facts
            .iter()
            .rev()
            .map(|f| (f.level, f.text.clone()))
            .collect();
        let mut tried = false;
        for (level, text) in candidates {
            let snapshot = Snapshot::take(cx);
            let ty = cx.types[level].clone();
            if !crate::undo::unify(cx, &ty, &dom)? {
                continue;
            }
            if tried && !self.count() {
                snapshot.restore(cx);
                return Ok(false);
            }
            tried = true;
            proofs[i] = Some((Term::Var(cx.level() - 1 - level), text));
            if self.fit(cx, binders, premise, proofs, i + 1, rule, depth)? {
                return Ok(true);
            }
            proofs[i] = None;
            snapshot.restore(cx);
        }
        if !tried {
            let mut others = false;
            for k in i + 1..binders.len() {
                others |= premise[k] && proofs[k].is_none() && has_unknown(cx, &binders[k].1)?;
            }
            if others && self.further {
                if self.fit_waiting(cx, binders, premise, proofs, i, rule, depth)? {
                    return Ok(true);
                }
            } else {
                self.has_more |= others;
                if depth == 0 {
                    self.note_premise(rule.name, cx.show(&dom));
                }
            }
        }
        self.fit_by_shape(cx, binders, premise, proofs, i, rule, depth)
    }

    /// `fit` where no choice of facts for the premises from the `i`-th on
    /// works, in the further search: an unknown that the shape of one of them
    /// fixes ([`shape_fixes`]) has that value, and all are looked at again from
    /// the first. Ends, as each time round fixes one more unknown.
    #[allow(clippy::too_many_arguments)]
    fn fit_by_shape(
        &mut self,
        cx: &mut Ctx,
        binders: &[(Icit, Value, Term)],
        premise: &[bool],
        proofs: &mut Vec<Option<(Term, Txt)>>,
        i: usize,
        rule: &Rule,
        depth: usize,
    ) -> Result<bool> {
        for k in i..binders.len() {
            if !premise[k] || proofs[k].is_some() {
                continue;
            }
            if !self.further {
                self.has_more = self.has_more
                    || worth_it(cx, |cx| {
                        Ok(!shape_fixes(cx, &binders[k].1, binders)?.is_empty())
                    });
                continue;
            }
            let fixed = shape_fixes(cx, &binders[k].1, binders)?;
            if fixed.is_empty() {
                continue;
            }
            if !self.count() {
                return Ok(false);
            }
            let snapshot = Snapshot::take(cx);
            let mut fits = true;
            for (unknown, value) in &fixed {
                fits = fits && crate::undo::unify(cx, unknown, value)?;
            }
            if fits && self.fit(cx, binders, premise, proofs, 0, rule, depth)? {
                return Ok(true);
            }
            snapshot.restore(cx);
        }
        Ok(false)
    }

    /// `fit` where premise `i` holds an unknown and no fact fits it, in the
    /// further search: it waits while a later one that holds an unknown is
    /// given a fact, which may fix `i`'s too. Then all are looked at again
    /// from the first. Ends, as each time round one more has its fact.
    #[allow(clippy::too_many_arguments)]
    fn fit_waiting(
        &mut self,
        cx: &mut Ctx,
        binders: &[(Icit, Value, Term)],
        premise: &[bool],
        proofs: &mut Vec<Option<(Term, Txt)>>,
        i: usize,
        rule: &Rule,
        depth: usize,
    ) -> Result<bool> {
        let candidates: Vec<(usize, Txt)> = self
            .facts
            .iter()
            .rev()
            .map(|f| (f.level, f.text.clone()))
            .collect();
        for k in i + 1..binders.len() {
            if !premise[k] || proofs[k].is_some() || !has_unknown(cx, &binders[k].1)? {
                continue;
            }
            let mut tried = false;
            for (level, text) in &candidates {
                let snapshot = Snapshot::take(cx);
                let ty = cx.types[*level].clone();
                if !crate::undo::unify(cx, &ty, &binders[k].1)? {
                    continue;
                }
                if !self.count() {
                    snapshot.restore(cx);
                    return Ok(false);
                }
                tried = true;
                proofs[k] = Some((Term::Var(cx.level() - 1 - level), text.clone()));
                if self.fit(cx, binders, premise, proofs, 0, rule, depth)? {
                    return Ok(true);
                }
                proofs[k] = None;
                snapshot.restore(cx);
            }
            // Every fact that fits it was tried: another order meets the same.
            if tried {
                return Ok(false);
            }
        }
        if depth == 0 {
            self.note_premise(rule.name, cx.show(&binders[i].1));
        }
        Ok(false)
    }

    /// `fit` past premise `i`, which has no unknown left: it is proved with
    /// the others at the end.
    #[allow(clippy::too_many_arguments)]
    fn fit_after(
        &mut self,
        cx: &mut Ctx,
        binders: &[(Icit, Value, Term)],
        premise: &[bool],
        proofs: &mut Vec<Option<(Term, Txt)>>,
        i: usize,
        rule: &Rule,
        depth: usize,
    ) -> Result<bool> {
        let Some(next) = (i + 1..binders.len()).find(|&k| {
            premise[k] && proofs[k].is_none() && has_unknown(cx, &binders[k].1).unwrap_or(false)
        }) else {
            return self.prove_premises(cx, binders, premise, proofs, rule, depth);
        };
        self.fit(cx, binders, premise, proofs, next, rule, depth)
    }

    /// Every value fixed, then each premise not yet given a fact proved to
    /// `depth + 1`.
    fn prove_premises(
        &mut self,
        cx: &mut Ctx,
        binders: &[(Icit, Value, Term)],
        premise: &[bool],
        proofs: &mut [Option<(Term, Txt)>],
        rule: &Rule,
        depth: usize,
    ) -> Result<bool> {
        if let Some((conclusion, goal)) = &rule.waiting
            && !crate::undo::unify(cx, conclusion, goal)?
        {
            return Ok(false);
        }
        for (i, (_, _, m)) in binders.iter().enumerate() {
            if !premise[i] && !solved(cx, m)? {
                return Ok(false);
            }
        }
        let mut done: Vec<usize> = Vec::new();
        for i in 0..binders.len() {
            if !premise[i] || proofs[i].is_some() {
                continue;
            }
            let dom = binders[i].1.clone();
            let dom = cx.eval(&cx.quote_folded(&dom)?)?;
            let mark = cx.mark();
            let saved = self.save();
            let proof = self.node(cx, dom.clone(), Vec::new(), depth + 1, false, false);
            cx.reset(mark);
            self.restore(saved);
            match proof? {
                Some(p) => {
                    proofs[i] = Some(p);
                    done.push(i);
                }
                None => {
                    if depth == 0 {
                        self.note_premise(rule.name, cx.show(&dom));
                    }
                    for k in done {
                        proofs[k] = None;
                    }
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Records, for `E-FACTS`, that `name`'s premise `premise` wasn't proved.
    fn note_premise(&mut self, name: &str, premise: String) {
        if !self.premise_failed.iter().any(|(n, _)| n == name) {
            self.premise_failed.push((name.to_string(), premise));
        }
    }

    /// Each equation among the facts with a variable side replaces that
    /// variable in the goal and the facts, until none is left. Gives the
    /// goal to prove under the substitutions, which `wraps` turn back.
    fn substitute(
        &mut self,
        cx: &mut Ctx,
        mut goal: Value,
        wraps: &mut Vec<Wrap>,
    ) -> Result<Value> {
        loop {
            let Some((fact, x, t, var_on_right, a)) = self.substitution(cx, &goal)? else {
                break;
            };
            if self.substitutions >= MAX_SUBSTITUTIONS {
                self.substitutions_over = true;
                break;
            }
            self.substitutions += 1;
            let g = cx.g();
            let n = cx.level();
            let at = |l: usize| Term::Var(n - 1 - l);
            // `fwd: x = t` and `back: t = x`, from the fact either way round.
            let fact_term = at(fact.level);
            let turned = flip(cx, &a, &cx.types[fact.level].clone(), fact_term.clone())?;
            let (fwd, back) = if var_on_right {
                (turned, fact_term)
            } else {
                (fact_term, turned)
            };
            let x_name = cx.show(&Value::var_unmarked(x));
            let rule = fact.text.clone().in_rewrite();
            let rule = if var_on_right {
                Txt::s("<- ").then(rule)
            } else {
                rule
            };
            // The goal `G[x]` is `J (z q => G[z]) (proof of G[t]) back`.
            let goal_term = cx.quote_folded(&goal)?;
            let new_goal = if crate::matching::free_levels(&goal_term, n).contains(&x) {
                let motive = motive_from(cx, n, x, &a, &t, &goal_term)?;
                wraps.push(Wrap::Subst {
                    motive,
                    equation: back,
                    text: rule.clone(),
                });
                replaced(cx, n, &goal_term, x, t.clone())?
            } else {
                goal
            };
            // Each other fact mentioning `x`, `F[x]`, as `F[t]`:
            // `J (z q => F[z]) f fwd` along `x = t` turned to start at `x`.
            let mut kept = Vec::new();
            let old = std::mem::take(&mut self.facts);
            let mut moved = Vec::new();
            for f in old {
                if f.level == fact.level {
                    continue;
                }
                let ty_term = cx.quote_folded(&cx.types[f.level])?;
                if !crate::matching::free_levels(&ty_term, n).contains(&x) {
                    kept.push(f);
                    continue;
                }
                moved.push((f, ty_term));
            }
            self.facts = kept;
            self.changed();
            for (f, ty_term) in moved {
                let new_ty = replaced(cx, n, &ty_term, x, t.clone())?;
                let x_value = cx.env[x].clone();
                let motive = motive_from(cx, n, x, &a, &x_value, &ty_term)?;
                let proof = Term::transport(
                    Rc::new(motive),
                    Rc::new(Term::Var(cx.level() - 1 - f.level)),
                    Rc::new(fwd.shift(&g, cx.level() - n, 0)?),
                    ProofMark::Unknown,
                );
                let part = self.define(cx, new_ty, proof, wraps)?;
                let text = Txt::s("rewrite ")
                    .then(rule.clone())
                    .word(" at ")
                    .then(f.text.clone().in_rewrite());
                self.add(cx, part, text, &new_goal, wraps, 1)?;
            }
            let _ = x_name;
            goal = new_goal;
        }
        Ok(goal)
    }

    /// An equation among the facts, `x = t` or `t = x` with `x` a variable
    /// that `t` doesn't mention, and nothing but facts depending on `x`.
    #[allow(clippy::type_complexity)]
    fn substitution(
        &self,
        cx: &Ctx,
        goal: &Value,
    ) -> Result<Option<(Fact, usize, Value, bool, Value)>> {
        let g = cx.g();
        let n = cx.level();
        let mut goal_free: Option<Vec<usize>> = None;
        for fact in self.facts.iter().rev() {
            let named = (&cx.types[fact.level], Named::Level(fact.level));
            let sides = read_fact(cx, named, Against::Nothing, |_| {
                let Value::Eq(a, l, r) = force(&g, named.0.clone())? else {
                    return Ok(None);
                };
                let (l, r) = (force(&g, (*l).clone())?, force(&g, (*r).clone())?);
                Ok((!conv(&g, n, &l, &r)?).then_some((a, l, r)))
            })?;
            let Some((a, l, r)) = sides.flatten() else {
                continue;
            };
            for (var_on_right, side, other) in [(true, &r, &l), (false, &l, &r)] {
                let Value::Neutral(Head::Var(x, _, _), spine) = side else {
                    continue;
                };
                let x = *x;
                if !spine.is_empty()
                    || !crate::matching::is_var(&cx.env[x], x)
                    || cx.lets[x].is_some()
                {
                    continue;
                }
                let other_term = cx.quote_folded(other)?;
                if crate::matching::free_levels(&other_term, n).contains(&x) {
                    continue;
                }
                let free = match &mut goal_free {
                    Some(free) => free,
                    None => {
                        goal_free.insert(crate::matching::free_levels(&cx.quote_folded(goal)?, n))
                    }
                };
                let goal_mentions = free.clone();
                // A variable whose type depends on `x` would need its own
                // copy. A fact does not: one in the list is moved, and one
                // that isn't (moved already, or hidden) stays as it is, unless
                // the goal or a fact that is moved mentions it, as a
                // dependent proof (`pr m p`). One bound before `x` counts
                // too: a split puts its fields into the types of variables
                // bound before them (SW-6995).
                let mut dependents = Vec::new();
                let mut blocked = false;
                for l in (0..n).filter(|&l| l != x) {
                    if cx.lets[l].is_some() {
                        continue;
                    }
                    let ty = cx.quote_folded(&cx.types[l])?;
                    if !crate::matching::free_levels(&ty, n).contains(&x) {
                        continue;
                    }
                    if !is_fact(cx, &cx.types[l])? || goal_mentions.contains(&l) {
                        blocked = true;
                        break;
                    }
                    dependents.push(l);
                }
                if !blocked && !dependents.is_empty() {
                    for f in &self.facts {
                        let ty = cx.quote_folded(&cx.types[f.level])?;
                        let free = crate::matching::free_levels(&ty, n);
                        if free.contains(&x) && dependents.iter().any(|l| free.contains(l)) {
                            blocked = true;
                            break;
                        }
                    }
                }
                if blocked {
                    continue;
                }
                // Worth it only if the goal or another fact mentions `x`.
                let mut mentioned = goal_mentions.contains(&x);
                for f in &self.facts {
                    if mentioned {
                        break;
                    }
                    if f.level != fact.level {
                        let ty = cx.quote_folded(&cx.types[f.level])?;
                        mentioned = crate::matching::free_levels(&ty, n).contains(&x);
                    }
                }
                if !mentioned {
                    continue;
                }
                return Ok(Some((
                    fact.clone(),
                    x,
                    other.clone(),
                    var_on_right,
                    (**a.rc()).clone(),
                )));
            }
        }
        Ok(None)
    }

    /// The facts and listed terms whose conclusions have `goal`'s head,
    /// nearest first, as shown in `E-FACTS`.
    fn near(&self, cx: &Ctx, goal: &Value) -> Result<Vec<String>> {
        let goal_key = key(cx, &force(&cx.g(), goal.clone())?, cx.level())?;
        let mut out = Vec::new();
        for fact in self.facts.iter().rev() {
            if out.len() >= 4 {
                break;
            }
            let fits = fits(fact.key, goal_key) && fact.key != Some(Key::Any);
            if fits || fact.function && has_part_of(cx, fact.key, &cx.types[fact.level], goal_key)?
            {
                let name = plain(&fact.text);
                let line = format!("{name}: {}", cx.show(&cx.types[fact.level]));
                out.push(self.with_premise(line, &name));
            }
        }
        for item in &self.items {
            if fits(item.key, goal_key) || has_part_of(cx, item.key, &item.ty, goal_key)? {
                let line = format!("{} (listed): {}", item.written, cx.show(&item.ty));
                out.push(self.with_premise(line, &item.written));
            }
        }
        Ok(out)
    }

    /// `line`, and the premise of `name` that nothing closed, if one didn't.
    fn with_premise(&self, line: String, name: &str) -> String {
        match self.premise_failed.iter().find(|(n, _)| n == name) {
            Some((_, premise)) => format!("{line}\n    its premise `{premise}` wasn't proved"),
            None => line,
        }
    }

    fn warn_unused(&self, cx: &Ctx) {
        let mut warnings = cx.e.attempt.lambda_warnings.borrow_mut();
        for item in self.items.iter().filter(|i| !i.used) {
            if warnings.iter().any(|w| {
                w.code == UNUSED_ITEM && w.labels.first().is_some_and(|l| l.span == item.span)
            }) {
                continue;
            }
            warnings.push(
                Diagnostic::warning(UNUSED_ITEM, "`byFacts` didn't use this term")
                    .with_label(item.span, "unused")
                    .with_note(
                        "remove it from the brackets: every part of the goal closed without it",
                    ),
            );
        }
    }

    fn error(&self, _cx: &Ctx, call: &ast::Facts) -> Diagnostic {
        let parts = self.open.len();
        let mut d = Diagnostic::error(
            "E-FACTS",
            if parts == 1 {
                "`byFacts` left a part of the goal open".to_string()
            } else {
                format!("`byFacts` left {parts} parts of the goal open")
            },
        )
        .with_label(call.keyword, "not proved from the facts in scope");
        for (i, open) in self.open.iter().enumerate() {
            let mut note = if parts == 1 {
                format!("left open: `{}`", open.goal)
            } else {
                format!("part {} left open: `{}`", i + 1, open.goal)
            };
            if open.near.is_empty() {
                note.push_str("\nno fact or listed term concludes something of its form");
            } else {
                note.push_str("\nnearest, by the head of their conclusions:");
                for n in &open.near {
                    note.push_str(&format!("\n  {n}"));
                }
            }
            d = d.with_note(note);
        }
        if self.over {
            d = d.with_note(format!(
                "the search stopped after {ATTEMPTS} attempts: name the lemma's premises, or \
                 prove a part on its own"
            ));
        }
        if self.substitutions_over {
            d = d.with_note(format!(
                "a branch of the search stopped substituting after {MAX_SUBSTITUTIONS} equations: \
                 `rewrite` with the equations it needs first"
            ));
        }
        if self.parts_over {
            d = d.with_note(format!(
                "the facts were taken apart into {MAX_PARTS} parts and no more: give `byFacts` a \
                 smaller context, or the part it needs by name"
            ));
        }
        d.with_note(
            "`byFacts then ?` shows each part left open as a goal; `byFacts [lemma]` adds a \
             lemma to apply",
        )
    }
}

/// Whether `look` finds something for a further search to go on. It has steps of
/// its own, and one that runs out of them, or fails, says no: a search that
/// goes on to succeed never pays for it, or fails by it.
fn worth_it(cx: &mut Ctx, look: impl FnOnce(&mut Ctx) -> Result<bool>) -> bool {
    let limits = stitchwort_core::Limits {
        work: LOOK_STEPS,
        stack: 128 * 1024,
        size: 10_000,
        frames: 10_000,
        native_frames: 10_000,
    };
    let found = crate::omega::within_try(cx, limits, look);
    if found.is_none() {
        cx.e.decl.further.ran_out();
    }
    matches!(found, Some(Ok(true)))
}

/// What `h: ty` says of a test's value, where `ty` is `¬(e = True)` or `¬(e =
/// False)`: `e = False` or `e = True`, with its proof and the name of the
/// lemma that gives it.
pub(crate) fn other_value(
    cx: &mut Ctx,
    h: Term,
    ty: &Value,
) -> Result<Option<(Term, Value, &'static str)>> {
    let g = cx.g();
    let Value::Pi(_, Icit::Explicit, dom, cod, _) = force(&g, ty.clone())? else {
        return Ok(None);
    };
    let void = crate::check::builtin_data(cx, Builtin::Void)?;
    let result = force(&g, cod.apply(&g, cx.fresh_var(&dom))?)?;
    if !matches!(result, Value::Data(d, _) if d == void) {
        return Ok(None);
    }
    let Some((test, polarity)) = crate::reading::test_fact(cx, &dom)? else {
        return Ok(None);
    };
    let lemma = if polarity {
        "Bool.falseOfNotTrue"
    } else {
        "Bool.trueOfNotFalse"
    };
    // Not before the library has it.
    let Some(def) = lookup_def(cx, lemma) else {
        return Ok(None);
    };
    let bool_ty = Term::data(crate::check::builtin_data(cx, Builtin::Bool)?, Vec::new());
    let bool_ty = cx.eval(&bool_ty)?;
    let test = cx.quote_folded(&test)?;
    let applied = apply_global(cx, def, vec![(test, bool_ty), (h, ty.clone())], None)?;
    Ok(applied.map(|(proof, says)| {
        let name = if polarity {
            "Std.Bool.falseOfNotTrue"
        } else {
            "Std.Bool.trueOfNotFalse"
        };
        (proof, says, name)
    }))
}

/// The pieces as a comparable key.
fn pieces_key(pieces: &[Piece]) -> Vec<(u8, String)> {
    pieces
        .iter()
        .map(|p| match p {
            Piece::Text(t) => (0, t.clone()),
            Piece::Source(s) => (1, format!("{}:{}", s.start, s.end)),
            Piece::Child(c) => (2, c.to_string()),
        })
        .collect()
}

/// `x y => body`.
fn lambda(params: &[String], body: Txt) -> Txt {
    Txt::s(format!("{} => ", params.join(" "))).then(body)
}

/// The text without source pieces, for a message.
fn plain(text: &Txt) -> String {
    text.0
        .iter()
        .map(|p| match p {
            Piece::Text(t) => t.as_str(),
            _ => "…",
        })
        .collect::<String>()
        .replace(UNWRITTEN, "")
}

/// A name not in scope, from `base`.
fn fresh(cx: &Ctx, base: &str) -> String {
    if cx.lookup(base).is_none() {
        return base.to_string();
    }
    (1..)
        .map(|i| format!("{base}{i}"))
        .find(|n| cx.lookup(n).is_none())
        .expect("a fresh name")
}

/// The definition with full name `name`, under `Std.` or not.
pub(crate) fn lookup_def(cx: &Ctx, name: &str) -> Option<DefId> {
    [format!("Std.{name}"), name.to_string()]
        .iter()
        .find_map(|k| match cx.e.scope.get(k) {
            Some((Global::Def(id), _)) => Some(id),
            _ => None,
        })
}

/// Definition `f` applied to its implicit arguments (unknowns) and to
/// `explicit`, each of the type given, which must fit; its result unified
/// with `expected` if given. The term and its type, or `None` if they
/// don't fit.
pub(crate) fn apply_global(
    cx: &mut Ctx,
    f: DefId,
    explicit: Vec<(Term, Value)>,
    expected: Option<&Value>,
) -> Result<Option<(Term, Value)>> {
    let g = cx.g();
    let mut ty = eval(&g, &[], g.def(f).ty())?;
    let mut term = Term::Def(f);
    let mut args = explicit.into_iter();
    let mut next = args.next();
    while let Value::Pi(_, icit, dom, cod, _) = force(&g, ty.clone())? {
        if icit == Icit::Explicit {
            let Some((arg, arg_ty)) = next.take() else {
                break;
            };
            if !crate::undo::unify(cx, &arg_ty, &dom)? {
                return Ok(None);
            }
            let v = cx.eval(&arg)?;
            term = Term::app(term, arg);
            ty = cod.apply(&g, v)?;
            next = args.next();
        } else {
            let m = cx.fresh_meta_of(&dom);
            let v = cx.eval(&m)?;
            term = Term::app_icit(term, m, icit);
            ty = cod.apply(&g, v)?;
        }
    }
    if next.is_some() {
        return Ok(None);
    }
    if let Some(expected) = expected
        && !crate::undo::unify(cx, &ty, expected)?
    {
        return Ok(None);
    }
    Ok(Some((term, ty)))
}

/// `e: l = r` turned round, `r = l`: `Eq.flipped e`, from `ty`, its type.
fn flip(cx: &Ctx, a: &Value, ty: &Value, e: Term) -> Result<Term> {
    let Value::Eq(_, l, r) = force(&cx.g(), ty.clone())? else {
        unreachable!("an equation")
    };
    flipped_equation(cx, a, &l, &r, e)
}

/// `e: l = r`, with `l` and `r` of type `a`, turned round: `r = l`.
/// `Eq.flipped` takes its type in `Type`, and universes aren't
/// polymorphic, so an equation in another universe (between types, say,
/// whose type is `Type`, in `Type 1`) is turned by `J (z q => z = l) Refl
/// e` instead, which has no universe of its own (SW-5721).
fn flipped_equation(cx: &Ctx, a: &Value, l: &Value, r: &Value, e: Term) -> Result<Term> {
    let a_term = cx.quote_or_written(a)?;
    let l_term = cx.quote_or_written(l)?;
    if in_type_zero(cx, &a_term)? {
        let mut term = Term::Def(builtin_def(cx, Builtin::EqFlipped)?);
        for implicit in [a_term, l_term, cx.quote_or_written(r)?] {
            term = Term::app_icit(term, implicit, Icit::Implicit);
        }
        return Ok(Term::app(term, e));
    }
    let g = cx.g();
    let body = Term::Eq(
        Some(Rc::new(a_term.shift(&g, 2, 0)?)),
        Rc::new(Term::Var(1)),
        Rc::new(l_term.shift(&g, 2, 0)?),
    );
    let motive = Term::Lam(
        "z".into(),
        Icit::Explicit,
        Rc::new(Term::Lam(
            "q".into(),
            Icit::Explicit,
            Rc::new(body),
            ProofMark::Unknown,
        )),
        ProofMark::Unknown,
    );
    Ok(Term::transport(
        Rc::new(motive),
        Rc::new(Term::Refl),
        Rc::new(e),
        ProofMark::Unknown,
    ))
}

/// Whether the type `a` is in `Type`, as the kernel infers it. A type it
/// can't infer counts as in `Type`, the common case, which `Eq.flipped`
/// covers as before.
fn in_type_zero(cx: &Ctx, a: &Term) -> Result<bool> {
    let g = cx.g();
    let mut kcx = crate::rewrite::kernel_context(cx)?;
    let Ok((_, sort)) = crate::kernel::without_glue(&g, || crate::kernel::infer(&mut kcx, a))
    else {
        return Ok(true);
    };
    Ok(!matches!(force(&g, sort)?, Value::Sort(s) if s != Sort::Type(0)))
}

/// `value` (a term in the context's first `n` variables) with `x` as
/// `with`.
fn replaced(cx: &Ctx, n: usize, value: &Term, x: usize, with: Value) -> Result<Value> {
    let mut env = cx.env[..n].to_vec();
    env[x] = with;
    Ok(eval(&cx.g(), &env, value)?)
}

/// `z q => B[z]` for `J` along an equation `from = z`, where `body` is a
/// term in the context's first `n0` variables and `x` the variable `z`
/// stands for.
fn motive_from(
    cx: &mut Ctx,
    n0: usize,
    x: usize,
    a: &Value,
    from: &Value,
    body: &Term,
) -> Result<Term> {
    let mark = cx.mark();
    let built = (|| -> Result<Term> {
        let z = cx.fresh_var(a);
        cx.bind_hidden("z".into(), a.clone());
        cx.bind_hidden(
            "q".into(),
            Value::Eq(
                Rc::new(a.clone()).into(),
                Rc::new(from.clone()).into(),
                Rc::new(z.clone()).into(),
            ),
        );
        let mut env = cx.env[..n0].to_vec();
        env[x] = z;
        let b = eval(&cx.g(), &env, body)?;
        cx.quote_folded(&b)
    })();
    cx.reset(mark);
    let b = built?;
    Ok(Term::Lam(
        "z".into(),
        Icit::Explicit,
        Rc::new(Term::Lam(
            "q".into(),
            Icit::Explicit,
            Rc::new(b),
            ProofMark::Unknown,
        )),
        ProofMark::Unknown,
    ))
}

/// The two sides of a test `a && b`, as `reading` recognises it.
pub(crate) fn and_sides(cx: &Ctx, test: &Value) -> Result<Option<(Value, Value)>> {
    let g = cx.g();
    let reg = g.env.registry();
    let (f, spine) = match test {
        Value::Call(f, spine, _) | Value::Neutral(Head::Def(f), spine) => (*f, spine),
        _ => return Ok(None),
    };
    if Some(f) != reg.def(Builtin::IfThenElse) {
        return Ok(None);
    }
    let mut args = Vec::new();
    for e in spine.iter() {
        match e {
            stitchwort_core::value::Elim::App(v, _) => args.push(v.clone()),
            _ => return Ok(None),
        }
    }
    let [_, cond, then, otherwise] = &args[..] else {
        return Ok(None);
    };
    let Some(trivial) = reg.ctor(Builtin::Trivial) else {
        return Ok(None);
    };
    let unit = Value::Ctor(trivial.0, trivial.1, Vec::new().into());
    let then = stitchwort_core::value::apply(&g, then.clone(), unit.clone())?;
    let otherwise = stitchwort_core::value::apply(&g, otherwise.clone(), unit)?;
    let is_false = matches!(force(&g, otherwise)?, Value::Ctor(d, c, _) if Some((d, c)) == reg.ctor(Builtin::False));
    Ok(is_false.then(|| (cond.clone(), then)))
}

/// Whether data type `d` is a record of proofs: one constructor, not a
/// builtin connective, every field a proof whose type no other field's
/// mentions.
pub(crate) fn is_record_of_proofs(cx: &Ctx, d: DataId) -> bool {
    let g = cx.g();
    let reg = g.env.registry();
    if reg.is_data(Builtin::And, d)
        || reg.is_data(Builtin::Exists, d)
        || reg.data(Builtin::Unit) == Some(d)
    {
        return false;
    }
    let data = g.data(d);
    let [ctor] = data.ctors() else {
        return false;
    };
    data.indices().is_empty()
        && !ctor.fields.is_empty()
        && ctor.field_sorts.iter().all(|s| *s == Sort::Prop)
        && (0..ctor.fields.len()).all(|i| !crate::cases::mentions_fields(&ctor.fields[i].1, i))
}

/// The fields of `proof: ty` when `ty` is a record of proofs
/// ([`is_record_of_proofs`]), each by name with its proof and type, so a
/// tactic can use them as it uses a conjunction's sides; `None` for any
/// other `ty`. `proof` is a term in `cx`.
///
/// A field's proof is its accessor applied to `proof` (`R.f [params]
/// proof`): only the field of a proof the caller already has, which the
/// kernel checks with the rest of the term. A field whose accessor isn't in
/// scope (an interface's, `R.%f`) is left out.
pub(crate) fn record_field_proofs(
    cx: &Ctx,
    proof: &Term,
    ty: &Value,
) -> Result<Option<Vec<(Name, Term, Value)>>> {
    let g = cx.g();
    let Value::Data(d, args) = force(&g, ty.clone())? else {
        return Ok(None);
    };
    let Some(fields) = record_field_types(cx, ty)? else {
        return Ok(None);
    };
    let key = cx.e.data_key(d);
    // The accessor `R.f: ∀ [params] => (r: R params) → …` takes the
    // parameters implicitly (`shared.rs`, `accessors`); a record of proofs
    // has no indices.
    let mut head = Vec::new();
    for arg in &args[..g.data(d).params().len()] {
        head.push(cx.quote_or_written(arg)?);
    }
    let mut out = Vec::with_capacity(fields.len());
    for (name, part_ty) in fields {
        let key = crate::Elaborator::member_key(&key, name.as_ref());
        let Some((Global::Def(accessor), _)) = cx.e.scope.get(&key) else {
            continue;
        };
        let applied = head.iter().fold(Term::Def(accessor), |f, p| {
            Term::app_icit(f, p.clone(), Icit::Implicit)
        });
        out.push((name, Term::app(applied, proof.clone()), part_ty));
    }
    Ok(Some(out))
}

/// The fields of the record of proofs `ty` ([`is_record_of_proofs`]) by
/// name, with their types, in order; `None` for any other `ty`.
pub(crate) fn record_field_types(cx: &Ctx, ty: &Value) -> Result<Option<Vec<(Name, Value)>>> {
    let g = cx.g();
    let Value::Data(d, args) = force(&g, ty.clone())? else {
        return Ok(None);
    };
    if !is_record_of_proofs(cx, d) {
        return Ok(None);
    }
    let data = g.data(d);
    let np = data.params().len();
    let mut out = Vec::new();
    for (i, (name, field_ty)) in data.ctors()[0].fields.iter().enumerate() {
        // A field's type is under the earlier fields, which it doesn't
        // mention (`is_record_of_proofs`).
        let env: Vec<Value> = args[..np]
            .iter()
            .cloned()
            .chain(std::iter::repeat_n(Value::Refl, i))
            .collect();
        out.push((name.clone(), eval(&g, &env, field_ty)?));
    }
    Ok(Some(out))
}

/// Whether a value of type `ty` is a fact: a proof, or a function giving
/// one.
///
/// A function's type is judged by its conclusion, under its binders given
/// variables past the context. Most conclusions are judged by their shape;
/// one only the kernel can judge (`Small x` for a `Small` stuck on `x`)
/// can't be read back in the context while it mentions those variables, so
/// then the whole type is, whose sort is its conclusion's (`Prop` is
/// impredicative, docs/core.md).
pub(crate) fn is_fact(cx: &Ctx, ty: &Value) -> Result<bool> {
    let g = cx.g();
    let mut conclusion = force(&g, ty.clone())?;
    let mut k = cx.level();
    // The types of the variables the walk added, from level `cx.level()`.
    let mut binders: Vec<Value> = Vec::new();
    while let Value::Pi(_, _, dom, cod, binder) = conclusion {
        binders.push((**dom.rc()).clone());
        conclusion = force(&g, cod.open(&g, k, binder)?)?;
        k += 1;
    }
    Ok(match conclusion {
        Value::Eq(..) => true,
        Value::Data(d, _) => g.data(d).sort() == Sort::Prop,
        Value::Sort(_) | Value::Ctor(..) | Value::Nat(_) | Value::Lam(..) => false,
        Value::Neutral(Head::Var(l, _, _), spine) if spine.is_empty() => {
            // A variable the walk added is a proposition by its binder's
            // type: `∀ (A: Type), A` concludes in data, `∀ (P: Prop), P` in
            // a proposition.
            matches!(
                force(&g, variable_type(cx, &binders, l))?,
                Value::Sort(Sort::Prop)
            )
        }
        applied @ Value::Neutral(Head::Var(..), _) => {
            // `g x` for `g: Nat → Prop`.
            is_prop_family_application(cx, &binders, &applied)?
        }
        other => {
            let binders = k - cx.level();
            let under = crate::check::quote_folded(&g, k, &other)?;
            if (0..binders).any(|i| under.mentions(i)) {
                crate::cases::is_proposition(cx, ty)?
            } else {
                crate::cases::is_proposition(cx, &other)?
            }
        }
    })
}

/// The type of the variable at `level`: in the context, or one of
/// `binders`, the variables [`is_fact`]'s walk added past it.
fn variable_type(cx: &Ctx, binders: &[Value], level: usize) -> Value {
    cx.types
        .get(level)
        .or_else(|| binders.get(level.checked_sub(cx.level())?))
        .cloned()
        .unwrap_or(Value::Sort(Sort::Prop))
}

/// Whether `ty`, a variable applied to arguments, is a proposition by the
/// variable's type (`g: Nat → Prop`).
fn is_prop_family_application(cx: &Ctx, binders: &[Value], ty: &Value) -> Result<bool> {
    let g = cx.g();
    let Value::Neutral(Head::Var(l, _, _), spine) = force(&g, ty.clone())? else {
        return Ok(false);
    };
    let mut fty = variable_type(cx, binders, l);
    for e in spine.iter() {
        let stitchwort_core::value::Elim::App(v, _) = e else {
            return Ok(false);
        };
        let Value::Pi(_, _, _, cod, _) = force(&g, fty)? else {
            return Ok(false);
        };
        fty = cod.apply(&g, v.clone())?;
    }
    Ok(matches!(force(&g, fty)?, Value::Sort(Sort::Prop)))
}

/// Whether a goal is one `arithmetic` might prove: an equation or test, a
/// negation, or a definition's statement; never a variable's (`g x`).
fn is_arithmetic(goal: &Value) -> bool {
    matches!(
        goal,
        Value::Eq(..) | Value::Neutral(Head::Def(_), _) | Value::Call(..) | Value::Pi(..)
    )
}

/// Whether unknown `m` has been solved.
fn solved(cx: &Ctx, m: &Term) -> Result<bool> {
    let v = force(&cx.g(), cx.eval(m)?)?;
    Ok(!matches!(v, Value::Neutral(Head::Meta(_), _)))
}

/// The unknowns among `binders` that the premise `dom` can hold for one value
/// of only, each with that value: `Some k = Some ?x` holds for `k` alone, as a
/// constructor's fields are equal where what it makes is. Those a side of the
/// equation is, or a field of the constructors both sides are. Not one inside
/// a call (`f k = f ?x`), which may hold for others too.
fn shape_fixes(
    cx: &Ctx,
    dom: &Value,
    binders: &[(Icit, Value, Term)],
) -> Result<Vec<(Value, Value)>> {
    let g = cx.g();
    let Value::Eq(_, l, r) = force(&g, dom.clone())? else {
        return Ok(Vec::new());
    };
    let is_unknown = |v: &Value| -> Result<bool> {
        // `?n + 1` is a constructor of `?n`.
        let base = match v {
            Value::NatAdd(_, base) => force(&g, (**base).clone())?,
            _ => v.clone(),
        };
        let Value::Neutral(Head::Meta(m), args) = &base else {
            return Ok(false);
        };
        for (_, _, binder) in binders {
            // With as many arguments: `?f x` doesn't fix `?f`.
            if let Value::Neutral(Head::Meta(own), scope) = force(&g, cx.eval(binder)?)?
                && own == *m
                && scope.len() == args.len()
            {
                return Ok(true);
            }
        }
        Ok(false)
    };
    let mut fixed = Vec::new();
    let mut pairs = vec![((*l).clone(), (*r).clone())];
    while let Some((l, r)) = pairs.pop() {
        let (l, r) = (force(&g, l)?, force(&g, r)?);
        if let (Value::Ctor(_, a, left), Value::Ctor(_, b, right)) = (&l, &r) {
            if a != b {
                return Ok(Vec::new());
            }
            pairs.extend(left.iter().cloned().zip(right.iter().cloned()));
        } else if is_unknown(&l)? && !has_unknown(cx, &r)? {
            fixed.push((l, r));
        } else if is_unknown(&r)? && !has_unknown(cx, &l)? {
            fixed.push((r, l));
        }
    }
    Ok(fixed)
}

/// Whether `v` mentions an unknown not yet solved.
fn has_unknown(cx: &Ctx, v: &Value) -> Result<bool> {
    let t = cx.quote_folded(v)?;
    Ok(t.subterms().any(|(t, _)| matches!(t, Term::Meta(_))))
}

/// Whether `conclusion`, which isn't the goal as it stands, may turn out to
/// be once a premise has fixed one of its unknowns: it has one inside
/// something that can't be undone to find it, a field (`new.book`) or a
/// call, and a premise is about an unknown. Without either, its shape
/// already says no.
fn conclusion_waits(cx: &Ctx, conclusion: &Value, binders: &[(Icit, Value, Term)]) -> Result<bool> {
    let unknown = |t: &Term| t.subterms().any(|(t, _)| matches!(t, Term::Meta(_)));
    let head_is_def = |mut t: &Term| {
        while let Term::App(f, ..) | Term::Loc(_, f) = t {
            t = f;
        }
        matches!(t, Term::Def(_))
    };
    let conclusion = cx.quote_folded(conclusion)?;
    let hidden = conclusion.subterms().any(|(t, _)| match t {
        Term::Proj(_, _, of) => unknown(of),
        Term::App(f, arg, _) => head_is_def(f) && unknown(arg),
        _ => false,
    });
    if !hidden {
        return Ok(false);
    }
    for (_, dom, _) in binders {
        if has_unknown(cx, dom)? && is_fact(cx, dom)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// A solved value argument as written: a name or a number, else `_`, which
/// the elaborator fills in from the goal and the premises again.
fn value_text(cx: &Ctx, m: &Term) -> Result<Txt> {
    let v = force(&cx.g(), cx.eval(m)?)?;
    let simple = match &v {
        Value::Nat(_) => true,
        Value::Neutral(Head::Var(l, _, _), s) => {
            s.is_empty() && cx.name_of_level(*l).is_some_and(|n| !n.starts_with('%'))
        }
        _ => false,
    };
    Ok(Txt::s(if simple { cx.show(&v) } else { "_".to_string() }))
}

/// The head of `ty`'s conclusion, past its `∀`s and `→`s: those binders
/// are given variables past the context, whose heads fit anything.
fn conclusion_key(cx: &Ctx, ty: &Value) -> Result<Option<Key>> {
    let g = cx.g();
    let mut ty = force(&g, ty.clone())?;
    let mut k = cx.level();
    while let Value::Pi(_, _, _, cod, binder) = ty {
        ty = force(&g, cod.open(&g, k, binder)?)?;
        k += 1;
        if k > cx.level() + 64 {
            return Ok(None);
        }
    }
    key(cx, &ty, cx.level())
}

/// Whether a conclusion with head `key` is an `∧` or a record of proofs.
fn has_parts(cx: &Ctx, key: Option<Key>) -> bool {
    let Some(Key::Data(d)) = key else {
        return false;
    };
    cx.g().env.registry().is_data(Builtin::And, d) || is_record_of_proofs(cx, d)
}

/// The sides of the `∧`, or the fields of the record of proofs, that `ty` is,
/// by name; none for any other `ty`.
fn parts_of(cx: &Ctx, ty: &Value) -> Result<Vec<(Name, Value)>> {
    let g = cx.g();
    if let Value::Data(d, args) = force(&g, ty.clone())?
        && g.env.registry().is_data(Builtin::And, d)
        && args.len() == 2
    {
        return Ok(vec![
            ("left".into(), args[0].clone()),
            ("right".into(), args[1].clone()),
        ]);
    }
    Ok(record_field_types(cx, ty)?.unwrap_or_default())
}

/// The parts of the conclusion of `ty`, an `∧` or a record of proofs, taken
/// apart to the end, `∀`s and `→`s inside it too: for each, which part to take
/// at each step ([`parts_of`]), and its own conclusion's head. At most
/// [`MAX_PARTS`] are looked at.
fn conclusion_parts(cx: &Ctx, ty: &Value) -> Result<Vec<(Vec<usize>, Option<Key>)>> {
    let g = cx.g();
    let mut found = Vec::new();
    let mut waiting = vec![(Vec::new(), ty.clone(), cx.level())];
    let mut looked = 0;
    while let Some((path, ty, mut k)) = waiting.pop() {
        looked += 1;
        if looked > MAX_PARTS {
            break;
        }
        let mut ty = force(&g, ty)?;
        while let Value::Pi(_, _, _, cod, binder) = ty {
            ty = force(&g, cod.open(&g, k, binder)?)?;
            k += 1;
            if k > cx.level() + 64 {
                return Ok(found);
            }
        }
        let parts = parts_of(cx, &ty)?;
        if parts.is_empty() {
            if !path.is_empty() {
                found.push((path, key(cx, &ty, cx.level())?));
            }
            continue;
        }
        for (i, (_, part)) in parts.into_iter().enumerate().rev() {
            let mut path = path.clone();
            path.push(i);
            waiting.push((path, part, k));
        }
    }
    Ok(found)
}

/// Whether `ty`, whose conclusion has the head `of`, concludes in parts, one of
/// which a goal with the head `goal_key` may be.
fn has_part_of(cx: &Ctx, of: Option<Key>, ty: &Value, goal_key: Option<Key>) -> Result<bool> {
    Ok(has_parts(cx, of)
        && (conclusion_parts(cx, ty)?.into_iter()).any(|(_, key)| fits(key, goal_key)))
}

/// `term: ty`, written as `text`, applied to `binders`' values, or where a
/// premise was proved to its proof, with the part taken at each step of `path`:
/// `(mk c).left`.
fn applied_part(
    cx: &mut Ctx,
    (mut term, mut ty, mut text): (Term, Value, Txt),
    path: &[usize],
    binders: &[(Icit, Value, Term)],
    proofs: Vec<Option<(Term, Txt)>>,
) -> Result<Option<(Term, Txt)>> {
    let g = cx.g();
    let mut args = binders.iter().zip(proofs);
    let mut steps = path.iter();
    loop {
        let mut shown = Vec::new();
        while let Value::Pi(_, icit, _, cod, _) = force(&g, ty.clone())? {
            let Some(((_, _, m), proof)) = args.next() else {
                return Ok(None);
            };
            let (arg, written) = match proof {
                Some(proof) => proof,
                None => (m.clone(), value_text(cx, m)?),
            };
            ty = cod.apply(&g, cx.eval(&arg)?)?;
            term = Term::app_icit(term, arg, icit);
            if icit == Icit::Explicit {
                shown.push(written);
            }
        }
        text = text.applied(shown);
        let Some(&step) = steps.next() else {
            return Ok(Some((term, text)));
        };
        let Some((name, part)) = parts_of(cx, &ty)?.into_iter().nth(step) else {
            return Ok(None);
        };
        term = match record_field_proofs(cx, &term, &ty)? {
            Some(fields) => match fields.into_iter().find(|(field, ..)| *field == name) {
                Some((_, proof, _)) => proof,
                None => return Ok(None),
            },
            None => conjunct(cx, term, &ty, step)?,
        };
        ty = part;
        text = text.field(&name);
    }
}

/// The left side of `proof`, a proof of the `∧` `ty`, or the right for `side` 1.
fn conjunct(cx: &Ctx, proof: Term, ty: &Value, side: usize) -> Result<Term> {
    let sides = parts_of(cx, ty)?;
    let of = [Builtin::AndLeft, Builtin::AndRight][side];
    let mut head = Term::Def(builtin_def(cx, of)?);
    for (_, side) in &sides {
        head = Term::app_icit(head, cx.quote_or_written(side)?, Icit::Implicit);
    }
    Ok(Term::app(head, proof))
}

/// The head of a proposition, already computed; a variable at or past
/// `limit` is one a conclusion binds.
fn key(cx: &Ctx, ty: &Value, limit: usize) -> Result<Option<Key>> {
    let _ = cx;
    Ok(Some(match ty {
        Value::Eq(..) => Key::Eq,
        Value::Data(d, _) => Key::Data(*d),
        Value::Neutral(Head::Var(l, _, _), _) if *l >= limit => Key::Any,
        Value::Neutral(Head::Var(l, _, _), _) => Key::Var(*l),
        Value::Neutral(Head::Meta(_), _) => Key::Any,
        Value::Neutral(Head::Def(f), _) | Value::Call(f, ..) => Key::Def(*f),
        _ => return Ok(None),
    }))
}

/// Whether a conclusion with head `a` may fit a goal with head `b`.
fn fits(a: Option<Key>, b: Option<Key>) -> bool {
    match (a, b) {
        (Some(Key::Any), _) | (_, Some(Key::Any)) => true,
        (Some(a), Some(b)) => a == b,
        _ => false,
    }
}

impl crate::Elaborator {
    /// What each `byFacts` checked so far would be written as, for `check
    /// --expand-facts`: for one checked more than once, the last.
    /// What `check --expand-facts` writes for each `byFacts` checked, and
    /// the calls it leaves as they are, with why: one whose proof uses a
    /// part no term a person writes gives, and one checked more than once
    /// (under `cases then`) that found a different term in some check.
    pub fn take_facts_expansions(&self) -> (Vec<WalkExpansion>, Vec<(Span, &'static str)>) {
        let all = self.session.facts.borrow();
        let mut calls: Vec<(WalkExpansion, Option<&'static str>)> = Vec::new();
        for e in all.iter() {
            let unwritten = e
                .pieces
                .iter()
                .any(|p| matches!(p, Piece::Text(t) if t.contains(UNWRITTEN)));
            let why = unwritten.then_some(
                "its proof uses a field of a constructor equation, which has no written form",
            );
            match calls.iter_mut().find(|(o, _)| o.span == e.span) {
                Some((first, kept)) => {
                    if kept.is_none() && pieces_key(&first.pieces) != pieces_key(&e.pieces) {
                        *kept = Some("it found a different term in the cases it is checked in");
                    }
                    if kept.is_none() {
                        *kept = why;
                    }
                }
                None => calls.push((e.clone(), why)),
            }
        }
        let mut out = Vec::new();
        let mut kept = Vec::new();
        for (e, why) in calls {
            match why {
                Some(why) => kept.push((e.span, why)),
                None => out.push(e),
            }
        }
        (out, kept)
    }
}

//! What a sealed definition's home says it is, for `cases` (SW-8487).
//!
//! A function in the home of an abstract type is sealed outside it
//! ([`crate::abstract_types`]): a goal that waits for a call of one goes no
//! further by computing. Where the home has a theorem that says of every call
//! what it is, a proof goes on by rewriting with that:
//!
//! ```text
//! theorem Sql.Closed.aroundIs: ∃ (closed: Sql.Closed) => ∀ … =>
//!   Sql.Closed.around body = Sql.transactionWith closed body
//!
//! let (closed, same) := Sql.Closed.aroundIs
//! rewrite same then cases
//! ```
//!
//! `cases` writes those two lines itself where it would otherwise fail
//! (`cases_start`, `through_seal` in `cases.rs`). Here is what it asks: which
//! sealed calls a goal waits for ([`waits_at`]), and what their homes say of
//! them ([`law_of`]). Nothing is known by name: a theorem is found by its
//! statement ([`Law`]).

use stitchwort_core::globals::State;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Elim, Head, force, hidden, is_folded, unfold_folded};
use stitchwort_core::{DefId, Icit, Term, Value};

use crate::Elaborator;
use crate::cases::waits_for;
use crate::check::{Ctx, Result, quote_folded};

/// A theorem `f x y = …` under any `∀` and `∃`, whose left side is a call of
/// the sealed `f` with a different `∀` variable for each argument, and every
/// `∀` variable among them: what every call of `f` is, with nothing left to
/// find or prove. One whose right side calls `f` again says no such thing.
#[derive(Clone, Debug)]
pub(crate) struct Law {
    pub(crate) id: DefId,
    /// Its `∀`s and `∃`s up to the last `∃`, outermost first. The `∀`s after
    /// that are left to `rewrite`.
    pub(crate) opening: Vec<Bound>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Bound {
    /// A `∀` whose variable is the call's argument of this place.
    Argument(usize, Icit),
    Witness,
}

/// What the home of a sealed definition says every call of it is.
#[derive(Clone, Debug)]
pub(crate) enum Said {
    /// By no theorem.
    Nothing,
    By(Law),
    /// By several, as written from outside: `cases` doesn't choose.
    Several(Vec<String>),
}

/// The law `theorem` states of `f`, if it states one.
fn law(e: &Elaborator, theorem: DefId, f: DefId) -> Option<Law> {
    let g = e.ev();
    let registry = g.env.registry();
    let mut bounds: Vec<Option<Icit>> = Vec::new();
    let mut statement = g.def(theorem).ty().strip_loc();
    let (left, right) = loop {
        statement = match statement {
            Term::Pi(_, icit, _, rest, _) => {
                bounds.push(Some(*icit));
                rest.strip_loc()
            }
            Term::Data(d, args) if registry.is_data(Builtin::Exists, *d) => {
                let Term::Lam(_, _, rest, _) = args.get(1)?.strip_loc() else {
                    return None;
                };
                bounds.push(None);
                rest.strip_loc()
            }
            Term::Eq(_, left, right) => break (left, right),
            _ => return None,
        };
    };
    let (head, args) = left.spine();
    if !matches!(head, Term::Def(id) if *id == f) {
        return None;
    }
    let mut places: Vec<Option<usize>> = vec![None; bounds.len()];
    for (place, arg) in args.iter().enumerate() {
        let Term::Var(i) = arg.strip_loc() else {
            return None;
        };
        let bound = bounds.len().checked_sub(1 + i)?;
        if bounds[bound].is_none() || places[bound].replace(place).is_some() {
            return None;
        }
    }
    let every = (bounds.iter().zip(&places)).all(|(b, place)| b.is_none() || place.is_some());
    let again = right
        .subterms()
        .any(|(t, _)| matches!(t, Term::Def(id) if *id == f));
    if !every || again {
        return None;
    }
    let opened = bounds
        .iter()
        .rposition(Option::is_none)
        .map_or(0, |i| i + 1);
    let opening = (bounds.iter().zip(places))
        .take(opened)
        .map(|(b, place)| match (b, place) {
            (Some(icit), Some(place)) => Bound::Argument(place, *icit),
            _ => Bound::Witness,
        })
        .collect();
    Some(Law {
        id: theorem,
        opening,
    })
}

/// What the home of `f` says every call of it is. Only by theorems of the
/// file or namespace that declares `f`, which is there wherever `f` is: what
/// else is imported or loaded doesn't change the answer.
pub(crate) fn law_of(e: &Elaborator, f: DefId) -> Said {
    let g = e.ev();
    let Some(home) = e.sealed_outside(f) else {
        return Said::Nothing;
    };
    let mut found: Vec<Law> = Vec::new();
    for theorem in g.env.def_ids() {
        if g.def(theorem).state() == State::Final
            && e.written_in(theorem, &home)
            && let Some(law) = law(e, theorem, f)
            && e.declared_together(theorem, f)
        {
            found.push(law);
        }
    }
    match found.len() {
        0 => Said::Nothing,
        1 => Said::By(found.remove(0)),
        _ => Said::Several(
            found
                .iter()
                .map(|law| e.shown_outside(law.id, &home))
                .collect(),
        ),
    }
}

/// The most values [`waits_at`] looks at in one goal.
const VISITS: usize = 5_000;

/// The calls of definitions sealed here that `goal` waits for, in the order
/// met: each at the end of a chain of stuck calls that starts in the goal, or
/// in an argument of something there. Not one that mentions a
/// variable the goal itself binds, which can't be spoken of outside it.
pub(crate) fn waits_at(cx: &Ctx, goal: &Value) -> Result<Vec<(DefId, Value)>> {
    let mut search = Search {
        cx,
        left: VISITS,
        found: Vec::new(),
    };
    search.look(goal, 0)?;
    Ok(search.found)
}

struct Search<'a, 'e> {
    cx: &'a Ctx<'e>,
    left: usize,
    found: Vec<(DefId, Value)>,
}

impl Search<'_, '_> {
    /// Looks at `value`, under `under` variables that the goal binds.
    ///
    /// Depth: as deep as the goal's connectives nest, at most [`VISITS`].
    fn look(&mut self, value: &Value, under: usize) -> Result<()> {
        if self.left == 0 {
            return Ok(());
        }
        self.left -= 1;
        let g = self.cx.g();
        g.machine.budget.step()?;
        g.machine.budget.nesting(crate::check::PASS)?;
        let level = self.cx.level() + under;
        match force(&g, value.clone())? {
            Value::Eq(_, l, r) => {
                self.look(&l, under)?;
                self.look(&r, under)
            }
            Value::Pi(_, _, dom, cod, mark) => {
                self.look(&dom, under)?;
                self.look(&cod.open(&g, level, mark)?, under + 1)
            }
            Value::Lam(_, _, body, mark) => self.look(&body.open(&g, level, mark)?, under + 1),
            Value::Data(_, args) => args.iter().try_for_each(|a| self.look(a, under)),
            Value::Ctor(_, _, fields) => fields.iter().try_for_each(|f| self.look(f, under)),
            Value::Neutral(Head::Var(..), spine) => self.look_at_arguments(&spine, under),
            stuck @ Value::Neutral(Head::Def(_), _) if is_folded(&g, &stuck) => {
                match unfold_folded(&g, &stuck)? {
                    Some(unfolded) => self.look(&unfolded, under),
                    None => self.follow(stuck, under),
                }
            }
            stuck @ Value::Neutral(Head::Def(_), _) => self.follow(stuck, under),
            _ => Ok(()),
        }
    }

    fn look_at_arguments(&mut self, spine: &[Elim], under: usize) -> Result<()> {
        spine.iter().try_for_each(|elim| match elim {
            Elim::App(a, _) => self.look(a, under),
            _ => Ok(()),
        })
    }

    /// Follows what the stuck call `start` waits for inwards, to its end. If
    /// that is no sealed call, one may be in an argument that `start` hasn't
    /// got to: `count ≤ f x` waits for `count` first.
    fn follow(&mut self, start: Value, under: usize) -> Result<()> {
        let g = self.cx.g();
        let mut stuck = start.clone();
        while self.left > 0 {
            self.left -= 1;
            if is_folded(&g, &stuck)
                && let Some(unfolded) = unfold_folded(&g, &stuck)?
            {
                stuck = force(&g, unfolded)?;
            }
            let Value::Neutral(Head::Def(id), spine) = &stuck else {
                break;
            };
            if hidden(&g, *id) {
                if self.cx.e.sealed_outside(*id).is_some() {
                    return self.note(*id, spine, under);
                }
                break;
            }
            match waits_for(self.cx, &stuck)? {
                Some(on) => stuck = force(&g, on)?,
                None => break,
            }
        }
        match &start {
            Value::Neutral(_, spine) => self.look_at_arguments(spine, under),
            _ => Ok(()),
        }
    }

    /// Notes the call of `id`, sealed here, with the arguments `spine` starts
    /// with.
    fn note(&mut self, id: DefId, spine: &[Elim], under: usize) -> Result<()> {
        let g = self.cx.g();
        let arguments = spine
            .iter()
            .take_while(|elim| matches!(elim, Elim::App(..)));
        let call = Value::Neutral(Head::Def(id), arguments.cloned().collect());
        let written = quote_folded(&g, self.cx.level() + under, &call)?;
        let bound = written.subterms().any(
            |(t, binders)| matches!(t, Term::Var(i) if (binders..binders + under).contains(i)),
        );
        if !bound {
            self.found.push((id, call));
        }
        Ok(())
    }
}

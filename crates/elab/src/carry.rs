//! A decision's proofs carried along an equation of its test.
//!
//! An `if` on a decided proposition is `Decidable.elim d y n`, and `d`, once
//! computed, is a record `{ holds = s, sound = S, complete = C }` with `S: s =
//! True → p`. A `match` on `s` or a `rewrite` of it replaces `s` by a variable
//! `X` throughout the goal, which would leave `S` in a field now typed `X =
//! True → p`: an ill-formed motive, unless `p` is `s = True` itself (a
//! comparison on numbers), where `p` is replaced too. So where the record
//! (or `d.sound a`, `d.complete a` for a decision `d` whose test is `s`) is
//! met, its proofs are carried along the equation `c: s = X` the `match` or
//! the `rewrite`'s `J` provides:
//!
//! `{ holds = X, sound = e => S (J (y _ => y = True → s = True) (e => e) c
//! e), complete = h => J (y _ => y = True) (C h) c }`
//!
//! Proofs compare equal whatever they are, so in each arm, or once `X` is
//! the other side, the record is the decision the `if` holds. Where `p`
//! mentions `s` the usual generalisation is already well-formed, and
//! carrying would make it ill-formed: so `matching.rs` and `rewrite.rs`
//! carry only when the usual motive fails (for `rewrite.rs`, or can't be
//! checked yet), `rewrite.rs` first only where `p` doesn't mention the left
//! side, then everywhere.

use std::rc::Rc;
use stitchwort_core::ProofMark;

use stitchwort_core::registry::Builtin;
use stitchwort_core::{DataId, DefId, Ev, Icit, Term};

use crate::Global;
use crate::check::{Ctx, Result, builtin_ctor, builtin_data};

pub(crate) struct Carry {
    pub(crate) decidable: DataId,
    bool_ty: Term,
    tru: Term,
    /// The accessors `Decidable.sound` and `Decidable.complete`, if `d.sound
    /// a` is met as a call of the first as well as a projection: a goal read
    /// back with calls kept folded holds it so (SW-2708).
    accessors: [Option<DefId>; 2],
    /// The mark of the `J` that carries `d.complete a` back (`X = True`, so
    /// a proof). Marked so in [`Carry::with_calls`], so that the goal a
    /// `rewrite` rebuilds matches the goal it started from by proof
    /// irrelevance, where the carried proof is an argument compared as it is
    /// (`P d.holds (d.complete y)`, SW-6421); unknown in [`Carry::new`],
    /// whose terms stay as they were.
    complete_mark: ProofMark,
}

/// The parts of a decision met in a term: a record built in place, or a
/// proof field of some decision applied to an argument.
pub(crate) enum Met<'a> {
    /// `{ holds, sound, complete }`: the proofs.
    Record(&'a Term, &'a Term),
    /// `d.sound a`: `d` and `a`.
    Sound(&'a Term, &'a Term, Icit),
    /// `d.complete a`.
    Complete(&'a Term, &'a Term, Icit),
}

impl Met<'_> {
    /// The decision's `sound`, whose type says what it decides.
    pub(crate) fn sound(&self, decidable: DataId) -> Term {
        match self {
            Met::Record(sound, _) => (*sound).clone(),
            Met::Sound(d, ..) | Met::Complete(d, ..) => {
                Term::Proj(decidable, 1, Rc::new((*d).clone()))
            }
        }
    }
}

impl Carry {
    /// A carrier that meets `d.sound a` and `d.complete a` only as
    /// projections.
    pub(crate) fn new(cx: &Ctx) -> Result<Carry> {
        let (bool_data, tru) = builtin_ctor(cx, Builtin::True)?;
        Ok(Carry {
            decidable: builtin_data(cx, Builtin::Decidable)?,
            bool_ty: Term::Data(bool_data, Vec::new()),
            tru: Term::Ctor(bool_data, tru, Vec::new()),
            accessors: [None, None],
            complete_mark: ProofMark::Unknown,
        })
    }

    /// [`Carry::new`], also meeting them as calls of the accessors.
    pub(crate) fn with_calls(cx: &Ctx) -> Result<Carry> {
        let mut carry = Carry::new(cx)?;
        carry.complete_mark = ProofMark::Proof;
        let g = cx.g();
        // Each must be the accessor it is named for, so that the projection
        // `carried` writes in its place is the same term by computation.
        carry.accessors = [(1, "sound"), (2, "complete")].map(|(k, f)| {
            [format!("Std.Decidable.{f}"), format!("Decidable.{f}")]
                .iter()
                .find_map(|key| match cx.e.scope.get(key) {
                    Some((Global::Def(id), _)) => Some(id),
                    _ => None,
                })
                .filter(|&id| field_of(&g, id, carry.decidable) == Some(k))
        });
        Ok(carry)
    }

    /// `t` as one of the forms whose proofs need carrying, with the test it
    /// is about: the record's `holds`, or `d.holds`.
    pub(crate) fn met<'a>(&self, t: &'a Term) -> Option<(Met<'a>, Term)> {
        match t.strip_loc() {
            Term::Ctor(d, 0, fields) if *d == self.decidable && fields.len() == 3 => {
                Some((Met::Record(&fields[1], &fields[2]), (*fields[0]).clone()))
            }
            Term::App(f, a, icit) => match f.strip_loc() {
                Term::Proj(d, k @ (1 | 2), r) if *d == self.decidable => {
                    let holds = Term::Proj(*d, 0, Rc::clone(r));
                    let met = if *k == 1 {
                        Met::Sound(r, a, *icit)
                    } else {
                        Met::Complete(r, a, *icit)
                    };
                    Some((met, holds))
                }
                _ => self.met_call(t),
            },
            _ => None,
        }
    }

    /// [`Carry::met`] for `Decidable.sound p d a` (or `.complete`) written
    /// as a call of the accessor. Its test is given as the projection
    /// `d.holds`, as a scrutinee's normal form holds it.
    fn met_call<'a>(&self, t: &'a Term) -> Option<(Met<'a>, Term)> {
        let (head, args) = t.spine_icit();
        let (Term::Def(f), [_, (d, Icit::Explicit), (a, icit)]) = (head, &args[..]) else {
            return None;
        };
        let met = match self.accessors.iter().position(|&id| id == Some(*f))? {
            0 => Met::Sound(d, a, *icit),
            _ => Met::Complete(d, a, *icit),
        };
        let holds = Term::Proj(self.decidable, 0, Rc::new((*d).clone()));
        Some((met, holds))
    }

    /// `met` rebuilt with `x` for its test: its parts (`part` replaces
    /// inside each, in the same context as `t`), carried along `c: s = x`.
    /// `s`, `c` and `x` are terms in the result's context.
    pub(crate) fn carried(
        &self,
        g: &Ev,
        met: Met,
        s: &Term,
        c: &Term,
        x: Term,
        part: &dyn Fn(&Term) -> Result<Term>,
    ) -> Result<Term> {
        let field = |d: Term, k| Term::Proj(self.decidable, k, Rc::new(d));
        Ok(match met {
            Met::Record(sound, complete) => {
                let sound = part(sound)?.shift(g, 1, 0)?;
                let complete = part(complete)?.shift(g, 1, 0)?;
                let (s1, c1) = (s.shift(g, 1, 0)?, c.shift(g, 1, 0)?);
                let e = self.forward(g, &s1, &c1, Term::Var(0))?;
                // The kernel can't infer a lambda's type, so a redex `(h =>
                // S) e` wouldn't check (`Nat.decEq`'s proofs are lambdas):
                // `S` takes `e` through a `let`, and `complete`'s body takes
                // its argument, a variable, by substitution.
                let sound = match sound.strip_loc() {
                    Term::Lam(h, Icit::Explicit, body, _) => {
                        Term::let_(h.clone(), self.is_true(s1), e, (**body).clone())
                    }
                    _ => Term::app(sound, e),
                };
                let complete = match complete.strip_loc() {
                    Term::Lam(_, Icit::Explicit, body, _) => body.instantiate_var(g, 0)?,
                    _ => Term::app(complete, Term::Var(0)),
                };
                let complete = self.backward(&c1, complete, ProofMark::Unknown);
                let lam = |x: &str, body| {
                    Rc::new(Term::Lam(
                        x.into(),
                        Icit::Explicit,
                        Rc::new(body),
                        ProofMark::Unknown,
                    ))
                };
                Term::Ctor(
                    self.decidable,
                    0,
                    vec![Rc::new(x), lam("e", sound), lam("h", complete)],
                )
            }
            Met::Sound(d, a, icit) => {
                let e = self.forward(g, s, c, part(a)?)?;
                Term::App(Rc::new(field(part(d)?, 1)), Rc::new(e), icit)
            }
            Met::Complete(d, a, icit) => {
                let h = Term::App(Rc::new(field(part(d)?, 2)), Rc::new(part(a)?), icit);
                self.backward(c, h, self.complete_mark)
            }
        })
    }

    /// `s = True` from `e: X = True`: `J (y _ => y = True → s = True) (e =>
    /// e) c e`, by `J` on `c` so that it computes away where `c` is `rfl`.
    fn forward(&self, g: &Ev, s: &Term, c: &Term, e: Term) -> Result<Term> {
        let is_true = |t| self.is_true(t);
        let body = Term::Pi(
            "_".into(),
            Icit::Explicit,
            Rc::new(is_true(Term::Var(1))),
            Rc::new(is_true(s.shift(g, 3, 0)?)),
            ProofMark::Unknown,
        );
        let id = Term::Lam(
            "e".into(),
            Icit::Explicit,
            Rc::new(Term::Var(0)),
            ProofMark::Unknown,
        );
        let along = Term::transport(
            Rc::new(motive(body)),
            Rc::new(id),
            Rc::new(c.clone()),
            ProofMark::Unknown,
        );
        Ok(Term::app(along, e))
    }

    /// `t = True`.
    fn is_true(&self, t: Term) -> Term {
        Term::Eq(
            Some(Rc::new(self.bool_ty.clone())),
            Rc::new(t),
            Rc::new(self.tru.clone()),
        )
    }

    /// `X = True` from `h: s = True`: `J (y _ => y = True) h c`, marked `mark`.
    fn backward(&self, c: &Term, h: Term, mark: ProofMark) -> Term {
        let body = Term::Eq(
            Some(Rc::new(self.bool_ty.clone())),
            Rc::new(Term::Var(1)),
            Rc::new(self.tru.clone()),
        );
        Term::transport(Rc::new(motive(body)), Rc::new(h), Rc::new(c.clone()), mark)
    }

    /// `s = t[X]` from `c: s0 = X`, where `s = t[s0]`: `J (y _ => s = t[y])
    /// rfl c`. `ty` is `t[y]` under the motive's two binders.
    pub(crate) fn along(&self, g: &Ev, s: &Term, ty: Term, c: &Term) -> Result<Term> {
        let body = Term::Eq(
            Some(Rc::new(self.bool_ty.clone())),
            Rc::new(s.shift(g, 2, 0)?),
            Rc::new(ty),
        );
        Ok(Term::transport(
            Rc::new(motive(body)),
            Rc::new(Term::Refl),
            Rc::new(c.clone()),
            ProofMark::Unknown,
        ))
    }

    /// `lhs = y` from `k: lhs = rhs` and `q: rhs = y`: `J (y _ => lhs = y) k q`.
    /// `lhs` is a term in the result's context.
    pub(crate) fn then(&self, g: &Ev, lhs: &Term, k: Term, q: Term) -> Result<Term> {
        then_of(g, &self.bool_ty, lhs, k, q)
    }

    /// `lhs = rhs` from `p: rhs = lhs`: `J (y _ => y = rhs) byComputing p`.
    pub(crate) fn sym(&self, g: &Ev, rhs: &Term, p: Term) -> Result<Term> {
        sym_of(g, &self.bool_ty, rhs, p)
    }
}

/// [`Carry::then`] for an equation between terms of type `ty`, a term in
/// the result's context.
pub(crate) fn then_of(g: &Ev, ty: &Term, lhs: &Term, k: Term, q: Term) -> Result<Term> {
    let body = Term::Eq(
        Some(Rc::new(ty.shift(g, 2, 0)?)),
        Rc::new(lhs.shift(g, 2, 0)?),
        Rc::new(Term::Var(1)),
    );
    Ok(Term::transport(
        Rc::new(motive(body)),
        Rc::new(k),
        Rc::new(q),
        ProofMark::Unknown,
    ))
}

/// [`Carry::sym`] for an equation between terms of type `ty`, a term in the
/// result's context.
pub(crate) fn sym_of(g: &Ev, ty: &Term, rhs: &Term, p: Term) -> Result<Term> {
    let body = Term::Eq(
        Some(Rc::new(ty.shift(g, 2, 0)?)),
        Rc::new(Term::Var(1)),
        Rc::new(rhs.shift(g, 2, 0)?),
    );
    Ok(Term::transport(
        Rc::new(motive(body)),
        Rc::new(Term::Refl),
        Rc::new(p),
        ProofMark::Unknown,
    ))
}

/// `y q => body`, a `J` motive.
pub(crate) fn motive(body: Term) -> Term {
    let lam =
        |b: Term, x: &str| Term::Lam(x.into(), Icit::Explicit, Rc::new(b), ProofMark::Unknown);
    lam(lam(body, "q"), "y")
}

/// The field of `decidable` that definition `id` gives, if it is that
/// field's accessor: two parameters, the proposition and the decision, and a
/// `case` on the decision returning one of its fields.
fn field_of(g: &Ev, id: DefId, decidable: DataId) -> Option<usize> {
    let def = g.def(id);
    if def.opaque() {
        return None;
    }
    let body = def.computing_body()?;
    if body.count_lams() != 2 {
        return None;
    }
    let Term::Case(0, data, branches) = body.peel_lams(2).strip_loc() else {
        return None;
    };
    let [branch] = &**branches else {
        return None;
    };
    let Some(Term::Var(k)) = branch.body.as_deref().map(Term::strip_loc) else {
        return None;
    };
    (*data == decidable && *k < branch.names.len()).then(|| branch.names.len() - 1 - k)
}

/// `term`, in a context of `depth` variables, with each proof the compiler
/// read off a decision written out (`pretty::made_decision_proof`) left out
/// as `…`. For asking what a goal says to its reader: such a proof still
/// holds the test an `if` was on, where nothing the goal computes with does.
pub(crate) fn without_made_proofs(g: &Ev, term: &Term, depth: usize) -> Result<Term> {
    crate::lift::replace_with(
        g,
        term,
        depth,
        &|l| Ok(Term::Var(depth - 1 - l)),
        &|t, _| {
            stitchwort_core::pretty::made_decision_proof(g, t)
                .then_some(Term::Meta(stitchwort_core::value::ELIDED))
        },
    )
}

/// The helper `Decidable.elim` computes to, `Decidable.elim.%match1 p a d
/// yes no t e`: a case on the test `t` (`d.holds`) with its equation `e`.
/// An `if` on a decided proposition, once computed, is a call of it stuck
/// on the test.
pub(crate) fn elim_helper(g: &Ev) -> Option<stitchwort_core::DefId> {
    let elim = g.env.registry().def(Builtin::ElimDec)?;
    let mut body = g.def(elim).body()?.strip_loc();
    while let Term::Lam(_, _, b, _) = body {
        body = b.strip_loc();
    }
    match body.spine().0.strip_loc() {
        Term::Def(id) => Some(*id),
        _ => None,
    }
}

/// Whether `id` is the helper of a `match` the user wrote (`owner.%matchN`),
/// not the one an `if` computes to ([`elim_helper`]), which has the same kind
/// of name.
pub(crate) fn is_user_match_helper(g: &Ev, id: stitchwort_core::DefId) -> bool {
    g.def(id).name().contains(".%match") && Some(id) != elim_helper(g)
}

/// An `if h: prop then yes h else no h` on the decision `decision`, computed
/// to [`elim_helper`]'s call stuck on `test` (`decision.holds`).
pub(crate) struct DecidedIf {
    pub prop: stitchwort_core::Value,
    pub decision: stitchwort_core::Value,
    pub test: stitchwort_core::Value,
    /// A function of the proof of `prop`.
    pub yes: stitchwort_core::Value,
    /// A function of the refutation of `prop`.
    pub no: stitchwort_core::Value,
}

/// `value` as an `if`, if it is a decision's `if` computed to
/// [`elim_helper`]'s call.
pub(crate) fn as_if(
    helper: Option<stitchwort_core::DefId>,
    value: &stitchwort_core::Value,
) -> Option<DecidedIf> {
    use stitchwort_core::value::{Elim, Head, Value};
    let (Some(helper), Value::Neutral(Head::Def(id), spine)) = (helper, value) else {
        return None;
    };
    if *id != helper {
        return None;
    }
    let args: Option<Vec<&Value>> = spine
        .iter()
        .map(|e| match e {
            Elim::App(v, _) => Some(v),
            _ => None,
        })
        .collect();
    let Some([prop, _, decision, yes, no, test, _]) = args.as_deref() else {
        return None;
    };
    Some(DecidedIf {
        prop: (*prop).clone(),
        decision: (*decision).clone(),
        test: (*test).clone(),
        yes: (*yes).clone(),
        no: (*no).clone(),
    })
}

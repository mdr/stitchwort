//! The type checker for core terms. See `docs/core.md` for the rules.
//!
//! Checking also completes terms: it fills in the type of each `a = b`, which
//! evaluation needs.

use crate::ev::Ev;
use crate::machine::in_kernel_modes;
use crate::term::ProofMark;
use num_bigint::BigUint;
use std::rc::Rc;

use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::budget;
use crate::collections::HashSet;
use crate::globals::{
    Ctor, Data, Def, FieldValidator, Kernel, NotNestable, ParamUse, State, Validator,
};
use crate::pretty;
use crate::term::{Branch, DataId, DefId, Icit, MAX_LEVEL, Name, NumArm, QuotForm, Sort, Term};
use crate::termination;
use crate::unify_index::{Constraint, Outcome, Reason, Scope, unify};
use crate::value::{
    Apart, Closure, DataArgs, Elim, Env, Head, Shared, Spine, Value, Values, apply, conv, eval,
    eval_shared, force, force_ref, quot_value, quote, quote_as_written, quote_as_written_or,
    quote_folded, unused, uses_parameter,
};

type Result<T> = std::result::Result<T, Diagnostic>;

/// The values of a context's variables ([`Ctx`]), with a shared copy of
/// them made when an evaluation first needs one and kept until they change.
/// The evaluator's environments are shared sequences, so evaluating in a
/// plain list copies it; a context is evaluated in many times between
/// changes, and copying it each time made every evaluation cost as much as
/// the context is long (SW-7101). Read through `Deref`; every change goes
/// through a method here, which drops the copy.
#[derive(Clone, Default)]
struct Slots {
    values: Vec<Value>,
    shared: std::cell::OnceCell<Env>,
}

impl std::ops::Deref for Slots {
    type Target = [Value];
    fn deref(&self) -> &[Value] {
        &self.values
    }
}

impl From<Vec<Value>> for Slots {
    fn from(values: Vec<Value>) -> Slots {
        Slots {
            values,
            shared: std::cell::OnceCell::new(),
        }
    }
}

impl From<Slots> for Vec<Value> {
    fn from(slots: Slots) -> Vec<Value> {
        slots.values
    }
}

impl Slots {
    /// The values as a shared sequence.
    fn shared(&self) -> Env {
        self.shared
            .get_or_init(|| Env::from(&self.values[..]))
            .clone()
    }

    fn changed(&mut self) -> &mut Vec<Value> {
        self.shared.take();
        &mut self.values
    }

    fn push(&mut self, value: Value) {
        self.changed().push(value);
    }

    fn truncate(&mut self, len: usize) {
        self.changed().truncate(len);
    }

    fn set(&mut self, level: usize, value: Value) {
        self.changed()[level] = value;
    }
}

/// The typing context: a value and a type for each variable in scope.
pub struct Ctx<'g> {
    g: Ev<'g>,
    /// What each variable evaluates to. Normally the variable itself, but
    /// inside a case branch the matched variable is the constructor value.
    /// For a `let` whose value hasn't been needed yet, its slot holds a
    /// placeholder (the slot's own variable) and `pending` holds the value
    /// term; see [`Ctx::define`].
    env: Slots,
    types: Vec<Value>,
    names: Vec<Name>,
    /// For each slot, the value term of a `let` not computed yet, in the
    /// context of the slots before it. Kernel-local: nothing computed here
    /// is kept in a term or shared with the elaborator.
    pending: Vec<Option<Rc<Term>>>,
    /// How many entries of `pending` are `Some`: when none are, evaluation
    /// needs no look at its term first.
    unforced: usize,
    span: Span,
    /// A run of directly nested `let`s, whose `skip`s are decided bottom-up
    /// ([`let_term`]). Set just before checking a `let` body that is itself
    /// a `let` (under any `Loc`s), when the outer one will want the inner
    /// one's free variables; that inner `let` takes it on entry.
    let_link: bool,
    /// The free variables, by level, of the last `let` that was asked for
    /// them ([`Ctx::let_link`]), with a weak reference to that `let`'s body,
    /// which says which `let` they are for: a weak reference keeps the
    /// allocation, so no other term can be put at that address meanwhile.
    ///
    /// Invariant: it is `Some` only between an asked `let` finishing
    /// ([`let_term`]) and the `let` that asked it finishing right after, the
    /// one whose body that `let` is, which takes it (`take`), so the set is
    /// that `let`'s alone. The address check is a guard for the cases where
    /// that doesn't hold (an error left it behind, or the body isn't the
    /// `let` asked); then the taker falls back to [`Term::mentions`].
    let_free: Option<(std::rc::Weak<Term>, HashSet<usize>)>,
}

impl<'g> Ctx<'g> {
    pub fn new(g: &Ev<'g>, span: Span) -> Self {
        Ctx {
            g: *g,
            env: Slots::default(),
            types: Vec::new(),
            names: Vec::new(),
            pending: Vec::new(),
            unforced: 0,
            span,
            let_link: false,
            let_free: None,
        }
    }

    /// A context with the elaborator's variables in scope, to check a term
    /// the elaborator is working on (`rewrite`'s motive and the types of
    /// the occurrences it compares).
    pub fn with_variables(
        g: &Ev<'g>,
        env: &[Value],
        types: &[Value],
        names: &[Name],
        span: Span,
    ) -> Self {
        Ctx {
            g: *g,
            env: env.to_vec().into(),
            types: types.to_vec(),
            names: names.to_vec(),
            pending: vec![None; env.len()],
            unforced: 0,
            span,
            let_link: false,
            let_free: None,
        }
    }

    pub fn level(&self) -> usize {
        self.env.len()
    }

    /// Binds a variable of type `ty`; `mark` says whether it's a proof,
    /// which the caller derived from `ty`'s sort ([`prop_mark`]).
    /// The variable bound last, with its mark.
    pub fn last_var(&self) -> Value {
        self.env.last().cloned().expect("a variable is bound")
    }

    pub fn bind(&mut self, name: Name, ty: Value, mark: ProofMark) {
        self.env.push(Value::var_marked(self.level(), mark));
        self.types.push(ty);
        self.names.push(name);
        self.pending.push(None);
    }

    /// A transparent local definition `x : ty := value`: it takes a slot
    /// (terms under it count it), but no neutral variable stands for it,
    /// since it evaluates to `value` (docs/proposals/let.md §A.2). So no
    /// value computed under it can mention it, and none can escape its scope.
    ///
    /// `value` is computed only when checking first evaluates a term that
    /// mentions `x`, and then once ([`Ctx::eval`]): a `let` whose value no
    /// type needs costs nothing to check, as the function form `(x => b) v`
    /// didn't (docs/proposals/let.md §A.2, "Cost at check time"). Until then
    /// the slot holds its own variable as a placeholder, which nothing reads:
    /// every evaluation in the checker goes through `Ctx::eval`.
    fn define(&mut self, name: Name, ty: Value, value: Rc<Term>, mark: ProofMark) {
        self.env.push(Value::var_marked(self.level(), mark));
        self.types.push(ty);
        self.names.push(name);
        self.pending.push(Some(value));
        self.unforced += 1;
    }

    pub(crate) fn unbind(&mut self, n: usize) {
        let keep = self.level() - n;
        self.env.truncate(keep);
        self.types.truncate(keep);
        self.names.truncate(keep);
        self.unforced -= self.pending[keep..].iter().filter(|p| p.is_some()).count();
        self.pending.truncate(keep);
    }

    /// Evaluates `term` in the context, first computing the value of each
    /// `let` it mentions whose value hasn't been needed yet.
    pub(crate) fn eval(&mut self, term: &Term) -> Result<Value> {
        self.force_mentioned(term, self.level())?;
        Ok(eval_shared(&self.g, self.env.shared(), term)?)
    }

    /// Computes the pending `let`s that `term`, in the context of the first
    /// `depth` slots, mentions (and, through their values, the ones those
    /// mention).
    fn force_mentioned(&mut self, term: &Term, depth: usize) -> Result<()> {
        if self.unforced == 0 {
            return Ok(());
        }
        let mut wanted = Vec::new();
        for (t, binders) in term.subterms() {
            if let Term::Var(ix) | Term::Case(ix, ..) | Term::NumCase(ix, ..) = t
                && let Some(ix) = ix.checked_sub(binders)
                && let Some(level) = depth.checked_sub(ix + 1)
                && self.pending.get(level).is_some_and(Option::is_some)
            {
                wanted.push(level);
            }
        }
        for level in wanted {
            self.force(level)?;
        }
        Ok(())
    }

    /// Computes the value of the pending `let` in slot `level`, if it's still
    /// pending. On an error (out of resources) it stays pending.
    fn force(&mut self, level: usize) -> Result<()> {
        let Some(value) = self.pending[level].clone() else {
            return Ok(());
        };
        self.g.machine.budget.nesting(PASS)?;
        self.force_mentioned(&value, level)?;
        let computed = eval(&self.g, &self.env[..level], &value)?;
        self.env.set(level, computed);
        self.pending[level] = None;
        self.unforced -= 1;
        Ok(())
    }

    /// Computes every pending `let`, for code that reads the whole
    /// environment.
    fn force_all(&mut self) -> Result<()> {
        for level in 0..self.level() {
            self.force(level)?;
        }
        Ok(())
    }

    fn quote(&self, value: &Value) -> Result<Term> {
        Ok(quote(&self.g, self.level(), value)?)
    }

    /// Every glued call kept as the call, also one that steps at once, or
    /// [`quote_folded`] where that is too large to write out or the
    /// costlier ([`quote_as_written_or`]). Only for a term the kernel
    /// evaluates again
    /// or checks, never one put in a checked term (see "Read-backs that keep
    /// calls", by [`substitute`]).
    fn quote_kept(&self, value: &Value) -> Result<Term> {
        let (g, level) = (&self.g, self.level());
        Ok(quote_as_written_or(g, level, value, || {
            quote_folded(g, level, value).map(Some)
        })?)
    }

    #[inline(never)]
    #[track_caller]
    fn conv(&self, a: &Value, b: &Value) -> Result<bool> {
        Ok(conv(&self.g, self.level(), a, b)?)
    }

    #[cold]
    #[inline(never)]
    fn show(&self, value: &Value) -> String {
        pretty::value_for_message(&self.g, &self.names, value)
    }

    fn error(
        &self,
        code: &'static str,
        message: impl Into<String>,
        label: impl Into<String>,
    ) -> Diagnostic {
        Diagnostic::error(code, message).with_label(self.span, label)
    }

    #[cold]
    #[inline(never)]
    fn mismatch(&self, expected: &Value, found: &Value) -> Diagnostic {
        if let (Value::Sort(_), Value::Sort(_)) = (expected, found) {
            return self
                .error(
                    "E-UNIVERSE",
                    "universe mismatch",
                    format!(
                        "expected something of type `{}`, but this has type `{}`",
                        self.show(expected),
                        self.show(found)
                    ),
                )
                .with_note("`Type n` lives in `Type (n+1)`; allowing `Type: Type` would make the logic inconsistent");
        }
        self.error(
            "E-TYPE-MISMATCH",
            "type mismatch",
            format!(
                "expected `{}`, but this has type `{}`",
                self.show(expected),
                self.show(found)
            ),
        )
    }
}

/// The name the type checker's depth guard reports.
const PASS: &str = "type checker";

// `infer` and `check` recurse once per level of a term, and a term read back
// from a normal form can be hundreds of levels deep (a list of 100 numbers
// computed out in a `match`'s motive), so their own frames are kept small:
// only the forms they pass through on the way down are handled in them, and
// the rest are in functions of their own, never inlined. In the playground
// the whole check must fit a stack of 320 KiB (`crates/web/build.rs`).

#[inline(never)]
pub fn infer(cx: &mut Ctx, term: &Term) -> Result<(Term, Value)> {
    let g = cx.g;
    g.machine.budget.nesting(PASS)?;
    match term {
        Term::Loc(span, inner) => {
            let saved = std::mem::replace(&mut cx.span, *span);
            let result = infer(cx, inner);
            cx.span = saved;
            let (inner, ty) = result?;
            Ok((Term::Loc(*span, Rc::new(inner)), ty))
        }
        Term::Var(ix) if *ix < cx.level() => {
            Ok((term.clone(), cx.types[cx.level() - 1 - ix].clone()))
        }
        Term::App(..) => infer_app(cx, term),
        Term::Data(d, args) => infer_data(cx, *d, args),
        _ => infer_other(cx, term),
    }
}

/// [`infer`] of an application.
#[inline(never)]
fn infer_app(cx: &mut Ctx, term: &Term) -> Result<(Term, Value)> {
    infer_spine(cx, term)
}

/// The type of `f a1 … an`, `term`, already visited: the head, then each
/// argument in turn, in one frame for the whole spine rather than one per
/// argument. Each application inside it counts as a visit, as [`infer`]
/// counts the terms it is given.
#[inline(always)]
fn infer_spine(cx: &mut Ctx, term: &Term) -> Result<(Term, Value)> {
    let mut apps = Apps::new();
    let head = push_apps(cx, term, &mut apps)?;
    let (mut f, mut f_ty) = infer(cx, head)?;
    for app in apps.iter().rev() {
        let Term::App(_, a, icit) = app else {
            unreachable!("an application, pushed above")
        };
        let icit = *icit;
        let (dom, cod) = function_type(cx, f_ty, icit)?;
        let a = check(cx, a, &dom)?;
        f_ty = result_type(cx, &cod, &a)?;
        f = Term::app_icit(f, a, icit);
    }
    Ok((f, f_ty))
}

/// The applications of a spine, outermost first, each the `App` term
/// itself (the argument and its implicitness are in it): one pointer each,
/// so that the frame that holds them stays small.
type Apps<'t> = smallvec::SmallVec<[&'t Term; 8]>;

/// Pushes the applications of `term`'s spine onto `apps`, outermost first,
/// and returns its head. `term` is already visited; each application inside
/// it counts as a visit, as [`infer`] counts the terms it is given.
fn push_apps<'t>(cx: &Ctx, term: &'t Term, apps: &mut Apps<'t>) -> Result<&'t Term> {
    let mut head = term;
    let mut first = true;
    while let Term::App(f, _, _) = head {
        if !first {
            cx.g.machine.budget.nesting(PASS)?;
        }
        first = false;
        apps.push(head);
        head = f;
    }
    Ok(head)
}

/// The domain and codomain of `ty`, the type of a function applied to an
/// argument whose implicitness is `icit`.
#[inline(never)]
fn function_type(cx: &Ctx, ty: Value, icit: Icit) -> Result<(Shared, Closure)> {
    match force(&cx.g, ty)? {
        Value::Pi(_, pi_icit, dom, cod, _) if pi_icit == icit => Ok((dom, cod)),
        other => Err(not_a_function(cx, &other)),
    }
}

/// The type of a function whose codomain is `cod` applied to `a`.
#[inline(never)]
fn result_type(cx: &mut Ctx, cod: &Closure, a: &Term) -> Result<Value> {
    // As `Closure::apply_lazy`: `a` is computed only if the result type
    // depends on it.
    let arg = if uses_parameter(cod) {
        cx.eval(a)?
    } else {
        unused()
    };
    Ok(cod.apply(&cx.g, arg)?)
}

#[cold]
#[inline(never)]
fn not_a_function(cx: &Ctx, ty: &Value) -> Diagnostic {
    cx.error(
        "E-NOT-A-FUNCTION",
        "this isn't a function",
        format!(
            "it's applied to an argument, but its type is `{}`",
            cx.show(ty)
        ),
    )
}

/// [`infer`] of data type `d` applied to `args`.
#[inline(never)]
fn infer_data(cx: &mut Ctx, d: DataId, args: &[Rc<Term>]) -> Result<(Term, Value)> {
    let g = cx.g;
    let Some(data) = g.env.get_data(DataId(d.0)) else {
        return Err(malformed(cx, "reference to an unknown data type"));
    };
    if args.len() != data.params.len() + data.indices.len() {
        return Err(data_arity_error(cx, data));
    }
    // The parameters then the indices: one telescope.
    let telescope: std::borrow::Cow<[(Name, Term)]> = if data.indices.is_empty() {
        std::borrow::Cow::Borrowed(&data.params)
    } else {
        std::borrow::Cow::Owned(data.params.iter().chain(&data.indices).cloned().collect())
    };
    let mut params = Vec::new();
    let mut out = Vec::new();
    for (i, ((_, param_ty), arg)) in telescope.iter().zip(args).enumerate() {
        let ty = eval(&g, &params, param_ty)?;
        let arg = check(cx, arg, &ty)?;
        params.push(if later_types_mention(&telescope, i) {
            cx.eval(&arg)?
        } else {
            unused()
        });
        out.push(arg);
    }
    Ok((Term::data(d, out), Value::Sort(data.sort)))
}

/// The error for data type `data` given the wrong number of arguments.
#[cold]
#[inline(never)]
fn data_arity_error(cx: &Ctx, data: &Data) -> Diagnostic {
    let wanted = if data.indices.is_empty() {
        format!("{} parameter(s)", data.params.len())
    } else {
        format!(
            "{} parameter(s) and {} index(es)",
            data.params.len(),
            data.indices.len()
        )
    };
    malformed(cx, format!("`{}` needs {wanted}", data.name))
}

/// [`infer`] of the forms it doesn't handle itself. Each form that recurses
/// is in a function of its own, so that the frame a deep term stands on at
/// each level holds that form's locals only.
#[inline(never)]
fn infer_other(cx: &mut Ctx, term: &Term) -> Result<(Term, Value)> {
    match term {
        Term::Loc(..) | Term::App(..) | Term::Data(..) => infer(cx, term),
        Term::Var(ix) if *ix < cx.level() => infer(cx, term),
        Term::Pi(x, icit, dom, cod, given) => infer_pi(cx, x, *icit, dom, cod, *given),
        Term::Ann(e, ty) => infer_ann(cx, e, ty),
        Term::Let(x, ty, value, body, _, given) => infer_let(cx, x, ty, value, body, *given),
        Term::Eq(Some(ty), a, b) => infer_eq_typed(cx, ty, a, b),
        Term::Eq(None, a, b) => infer_eq(cx, a, b),
        Term::J(motive, base, proof, given) => infer_j(cx, motive, base, proof, *given),
        Term::Proj(d, i, t) => infer_proj(cx, *d, *i, t),
        Term::Quot(form, args, _, given) => infer_quot(cx, *form, args, *given),
        Term::Ctor(..) => infer_ctor(cx, term),
        _ => infer_leaf(cx, term),
    }
}

/// [`infer`] of the forms with no subterms to check, and of a variable out
/// of scope.
#[inline(never)]
fn infer_leaf(cx: &mut Ctx, term: &Term) -> Result<(Term, Value)> {
    let g = cx.g;
    match term {
        Term::Var(ix) => Err(malformed(cx, format!("variable {ix} is out of scope"))),
        Term::Def(id) => match g.env.get_def(DefId(id.0)) {
            Some(def) => Ok((term.clone(), def_type(&g, def)?)),
            None => Err(malformed(cx, "reference to an unknown definition")),
        },
        Term::Sort(s) => Ok((term.clone(), Value::Sort(universe_above(cx, *s)?))),
        Term::Nat(_) => match g.env.builtins().nat {
            Some(nat) => Ok((term.clone(), Value::Data(nat, DataArgs::default()))),
            None => Err(malformed(cx, "a number, but `Nat` isn't defined")),
        },
        // A compact list of characters is a `List Char`: its expansion's
        // `byComputing`s prove `isScalar c = True` because each `c` is a Rust `char`
        // (a scalar value) and `isScalar` is the one it was registered with.
        Term::Chars(_) => match &g.env.builtins().text {
            Some(text) => Ok((
                term.clone(),
                Value::Data(
                    text.list,
                    vec![Value::Data(text.char, DataArgs::default())].into(),
                ),
            )),
            None => Err(malformed(
                cx,
                "a compact list of characters, but `List` and `Char` aren't registered for it",
            )),
        },
        Term::Meta(_) => Err(malformed(cx, "unsolved metavariable")),
        Term::Lam(..) | Term::Refl | Term::Case(..) | Term::NumCase(..) => Err(cx
            .error(
                "E-CANNOT-INFER",
                "can't work out the type of this",
                "add a type annotation: `(…: T)`",
            )
            .with_kind(Kind::CannotInfer)),
        Term::Loc(..)
        | Term::App(..)
        | Term::Data(..)
        | Term::Pi(..)
        | Term::Ann(..)
        | Term::Let(..)
        | Term::Eq(..)
        | Term::J(..)
        | Term::Proj(..)
        | Term::Quot(..)
        | Term::Ctor(..) => unreachable!("handled by `infer_other`"),
    }
}

#[inline(never)]
fn infer_pi(
    cx: &mut Ctx,
    x: &Name,
    icit: Icit,
    dom: &Term,
    cod: &Term,
    given: ProofMark,
) -> Result<(Term, Value)> {
    let (dom, s1) = check_type(cx, dom)?;
    let mark = settle_mark(cx, given, ProofMark::of_sort(s1), "function type's binder")?;
    let dom_value = cx.eval(&dom)?;
    cx.bind(x.clone(), dom_value, mark);
    let result = check_type(cx, cod);
    cx.unbind(1);
    let (cod, s2) = result?;
    Ok((
        Term::Pi(x.clone(), icit, Rc::new(dom), Rc::new(cod), mark),
        Value::Sort(Sort::pi(s1, s2)),
    ))
}

#[inline(never)]
fn infer_ann(cx: &mut Ctx, e: &Term, ty: &Term) -> Result<(Term, Value)> {
    let (ty, _) = check_type(cx, ty)?;
    let ty_value = cx.eval(&ty)?;
    let e = check(cx, e, &ty_value)?;
    Ok((Term::Ann(Rc::new(e), Rc::new(ty)), ty_value))
}

/// The body's type is a value computed with `x` evaluating to `v`, so it
/// doesn't mention `x`: it's `B[v/x]` already, usable outside.
#[inline(never)]
fn infer_let(
    cx: &mut Ctx,
    x: &Name,
    ty: &Rc<Term>,
    value: &Rc<Term>,
    body: &Term,
    given: ProofMark,
) -> Result<(Term, Value)> {
    let asked = std::mem::take(&mut cx.let_link);
    let head = check_let_value(cx, x, ty, value, given)?;
    cx.let_link = link_body(head.3, asked, body);
    let result = infer(cx, body);
    cx.let_link = false;
    cx.unbind(1);
    let (body, body_ty) = result?;
    Ok((let_term(cx, head, body, asked), body_ty))
}

/// Whether a `let` (`head`) should ask the `let` that is its `body` for
/// that one's free variables ([`Ctx::let_link`]): when the body is one, and
/// this `let` will need them, for its own `skip` (an erased `let` is
/// skipped whatever its body) or because the `let` around it asked.
fn link_body(erased: bool, asked: bool, body: &Term) -> bool {
    (asked || !erased) && matches!(body.strip_loc(), Term::Let(..))
}

/// The checked `let` of `head` and its checked `body`, with its `skip`:
/// erased, or a body that doesn't mention its variable.
///
/// Asked whether its body mentions the variable one at a time, a run of `n`
/// directly nested `let`s walked the rest of the run for each, `n²/2`
/// walks' worth (a block of `let`s, a chain of branch equations' shared
/// tails; SW-7113). So along a run each `let` the one around it asked
/// ([`link_body`]) leaves its free variables, by level, in
/// [`Ctx::let_free`], built from the inner one's: the run's last body and
/// each `let`'s type and value are walked once. The answer is the one
/// [`Term::mentions`] gives, so `skip` is the same either way.
fn let_term(cx: &mut Ctx, head: LetHead, body: Term, asked: bool) -> Term {
    let (x, ty, value, erased, mark) = head;
    let level = cx.level();
    let inner = cx
        .let_free
        .take()
        .and_then(|(weak, free)| match body.strip_loc() {
            Term::Let(_, _, _, b, _, _) if std::ptr::eq(weak.as_ptr(), Rc::as_ptr(b)) => Some(free),
            _ => None,
        });
    // A `let` that linked its body ([`link_body`]) gets the set back, or the
    // run silently goes back to a walk per `let`.
    debug_assert!(
        inner.is_some() || !link_body(erased, asked, &body),
        "a `let` that asked its body for its free variables got none"
    );
    if !asked {
        let skip = erased
            || match inner {
                Some(free) => !free.contains(&level),
                None => {
                    #[cfg(test)]
                    tests::walked(body.subterms().count());
                    !body.mentions(0)
                }
            };
        return Term::Let(x, ty, value, Rc::new(body), skip, mark);
    }
    let mut free = inner.unwrap_or_else(|| {
        let mut free = HashSet::default();
        free_levels(&body, level + 1, &mut free);
        free
    });
    let used = free.remove(&level);
    free_levels(&ty, level, &mut free);
    free_levels(&value, level, &mut free);
    let body = Rc::new(body);
    cx.let_free = Some((Rc::downgrade(&body), free));
    Term::Let(x, ty, value, body, erased || !used, mark)
}

/// Adds to `free` the levels of the variables `term` mentions in a context
/// of `depth` slots: what [`Term::mentions`] looks for, a variable, case
/// or number case on a variable bound outside `term`.
fn free_levels(term: &Term, depth: usize, free: &mut HashSet<usize>) {
    for (t, binders) in term.subterms() {
        #[cfg(test)]
        tests::walked(1);
        if let Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) = t
            && let Some(ix) = i.checked_sub(binders)
            && let Some(level) = depth.checked_sub(ix + 1)
        {
            free.insert(level);
        }
    }
}

#[inline(never)]
fn infer_eq_typed(cx: &mut Ctx, ty: &Term, a: &Term, b: &Term) -> Result<(Term, Value)> {
    let (ty, _) = check_type(cx, ty)?;
    let ty_value = cx.eval(&ty)?;
    let a = check(cx, a, &ty_value)?;
    let b = check(cx, b, &ty_value)?;
    Ok((
        Term::Eq(Some(Rc::new(ty)), Rc::new(a), Rc::new(b)),
        Value::Sort(Sort::Prop),
    ))
}

#[inline(never)]
fn infer_eq(cx: &mut Ctx, a: &Term, b: &Term) -> Result<(Term, Value)> {
    let (a, b, ty) = match infer(cx, a) {
        Ok((a, ty)) => (a, check(cx, b, &ty)?, ty),
        Err(e) if e.kind == Kind::CannotInfer => {
            let (b, ty) = infer(cx, b)?;
            (check(cx, a, &ty)?, b, ty)
        }
        Err(e) => return Err(e),
    };
    let ty = cx.quote(&ty)?;
    Ok((
        Term::Eq(Some(Rc::new(ty)), Rc::new(a), Rc::new(b)),
        Value::Sort(Sort::Prop),
    ))
}

/// [`infer`] of a constructor, which is possible only where its data type
/// has no parameters.
#[inline(never)]
fn infer_ctor(cx: &mut Ctx, term: &Term) -> Result<(Term, Value)> {
    let g = cx.g;
    let Term::Ctor(d, c, args) = term else {
        unreachable!("a constructor")
    };
    match g.env.get_data(DataId(d.0)) {
        // A constructor of a data type without parameters has only one
        // possible type.
        Some(data) if data.params.is_empty() && data.indices.is_empty() => {
            let ty = Value::Data(*d, DataArgs::default());
            Ok((check(cx, term, &ty)?, ty))
        }
        // With indices but no parameters, its type is the type applied to
        // its result indices.
        Some(data) if data.params.is_empty() => {
            if *c >= g.data(*d).ctors.len() {
                return Err(malformed(cx, "reference to an unknown constructor"));
            }
            let (out, env) = check_ctor_fields(cx, *d, *c, Vec::new(), args)?;
            let ctor = &g.data(*d).ctors[*c];
            let indices = ctor
                .result
                .iter()
                .map(|r| eval(&g, &env, r))
                .collect::<budget::Result<Vec<Value>>>()?;
            Ok((Term::ctor(*d, *c, out), Value::Data(*d, indices.into())))
        }
        _ => Err(cx
            .error(
                "E-CANNOT-INFER",
                "can't work out the type of this",
                "add a type annotation: `(…: T)`",
            )
            .with_kind(Kind::CannotInfer)),
    }
}

pub fn check(cx: &mut Ctx, term: &Term, expected: &Value) -> Result<Term> {
    cx.g.machine.budget.nesting(PASS)?;
    // An application, the form a deep term nests through most, in a frame
    // of its own; the rest in another.
    match term {
        Term::App(..) => check_app(cx, term, expected),
        _ => check_form(cx, term, expected),
    }
}

/// [`check`] of an application: inferred, then compared.
///
/// An argument that is itself an application (`f (g (h x))`, the shape a
/// deep term nests through most) is checked in the same loop rather than by
/// a call of [`check`]: the spine waiting for it is set aside on a list on
/// the heap, and taken up again once the argument is checked. So a level of
/// such nesting takes no Rust stack. The steps are those [`check`] and a
/// call of this function would take, in the same order: the visit `check`
/// counts, the expected type forced, the visit [`infer`] would count, the
/// head inferred, each argument checked against its domain, and the type
/// found compared with the one expected.
#[inline(never)]
fn check_app(cx: &mut Ctx, term: &Term, expected: &Value) -> Result<Term> {
    let g = cx.g;
    let mut apps = Apps::new();
    // The spines set aside for an argument, innermost last.
    let mut waiting: Vec<Waiting> = Vec::new();
    // The spine in hand: its applications are `apps[base..]`, `f` is its
    // head applied to the arguments checked so far, of type `f_ty`, and
    // `forced` the type it is checked against, if forcing that made a new
    // value (otherwise the type is `expected`, or the domain of the spine
    // waiting for it).
    let forced = force_type(&g, expected)?;
    g.machine.budget.nesting(PASS)?;
    let (mut base, mut forced, (mut f, mut f_ty)) = (0, forced, start_spine(cx, term, &mut apps)?);
    loop {
        if apps.len() > base {
            let Some(Term::App(_, a, icit)) = apps.pop() else {
                unreachable!("an application, pushed by push_apps")
            };
            let icit = *icit;
            let (dom, cod) = function_type(cx, f_ty, icit)?;
            if let Term::App(..) = &**a {
                // `check(cx, a, &dom)`, as `check` and `check_app` take it.
                g.machine.budget.nesting(PASS)?;
                let inner_forced = force_type(&g, &dom)?;
                g.machine.budget.nesting(PASS)?;
                let inner_base = apps.len();
                let (inner_f, inner_ty) = start_spine(cx, a, &mut apps)?;
                waiting.push(Waiting {
                    f,
                    forced,
                    base,
                    dom,
                    cod,
                    icit,
                });
                (base, forced, f, f_ty) = (inner_base, inner_forced, inner_f, inner_ty);
                continue;
            }
            let a = check(cx, a, &dom)?;
            f_ty = result_type(cx, &cod, &a)?;
            f = Term::app_icit(f, a, icit);
        } else {
            let expected = match (&forced, waiting.last()) {
                (Some(forced), _) => forced,
                (None, Some(outer)) => &*outer.dom,
                (None, None) => expected,
            };
            let checked = found_as_expected(cx, f, &f_ty, expected)?;
            drop(f_ty);
            drop(forced);
            let Some(outer) = waiting.pop() else {
                return Ok(checked);
            };
            let Waiting {
                f: outer_f,
                forced: outer_forced,
                base: outer_base,
                dom,
                cod,
                icit,
            } = outer;
            (base, forced) = (outer_base, outer_forced);
            f_ty = result_type(cx, &cod, &checked)?;
            f = Term::app_icit(outer_f, checked, icit);
            // As when the argument's check returns: the codomain, then the
            // domain.
            drop(cod);
            drop(dom);
        }
    }
}

/// A spine [`check_app`] has set aside while it checks an argument that is
/// an application: what it held in hand then, and the argument's domain
/// (`dom`, the type the argument is checked against) and codomain.
struct Waiting {
    f: Term,
    forced: Option<Value>,
    base: usize,
    dom: Shared,
    cod: Closure,
    icit: Icit,
}

/// `ty` forced, as [`force_ref`] forces it, if that makes a new value.
#[inline(never)]
fn force_type(g: &Ev, ty: &Value) -> Result<Option<Value>> {
    Ok(match force_ref(g, ty)? {
        std::borrow::Cow::Owned(forced) => Some(forced),
        std::borrow::Cow::Borrowed(_) => None,
    })
}

/// The applications of `term`, an application already visited, pushed onto
/// `apps`, and its head inferred.
#[inline(never)]
fn start_spine<'t>(cx: &mut Ctx, term: &'t Term, apps: &mut Apps<'t>) -> Result<(Term, Value)> {
    let head = push_apps(cx, term, apps)?;
    infer(cx, head)
}

/// `term`, whose type is `found`, if that is `expected`.
#[inline(never)]
fn found_as_expected(cx: &Ctx, term: Term, found: &Value, expected: &Value) -> Result<Term> {
    if cx.conv(found, expected)? {
        Ok(term)
    } else {
        Err(cx.mismatch(expected, found))
    }
}

/// [`check`] of a term that isn't an application.
#[inline(never)]
fn check_form(cx: &mut Ctx, term: &Term, expected: &Value) -> Result<Term> {
    let g = cx.g;
    // A type the elaborator passed in may be a call (`Value::Call`); the
    // kernel's own values never are, so this changes nothing for them.
    let expected = &*force_ref(&g, expected)?;
    match (term, expected) {
        (Term::Loc(span, inner), _) => {
            let saved = std::mem::replace(&mut cx.span, *span);
            let result = check(cx, inner, expected);
            cx.span = saved;
            Ok(Term::Loc(*span, Rc::new(result?)))
        }
        (Term::Lam(x, icit, body, given), Value::Pi(_, pi_icit, dom, cod, _))
            if icit == pi_icit =>
        {
            // From the domain's sort, not the function type's mark: the
            // expected type may be one the elaborator passed in.
            let derived = prop_mark(cx, dom)?;
            let mark = settle_mark(cx, *given, derived, "lambda's binder")?;
            let body_ty = body_type(cx, cod, mark)?;
            cx.bind(x.clone(), (**dom).clone(), mark);
            let result = check(cx, body, &body_ty);
            cx.unbind(1);
            Ok(Term::Lam(x.clone(), *icit, Rc::new(result?), mark))
        }
        (Term::Ctor(d, c, args), _) => check_ctor(cx, *d, *c, args, expected),
        (Term::Let(x, ty, value, body, _, given), _) => {
            let asked = std::mem::take(&mut cx.let_link);
            let head = check_let_value(cx, x, ty, value, *given)?;
            cx.let_link = link_body(head.3, asked, body);
            let result = check(cx, body, expected);
            cx.let_link = false;
            cx.unbind(1);
            let body = result?;
            Ok(let_term(cx, head, body, asked))
        }
        (Term::Lam(..) | Term::Refl | Term::Case(..) | Term::NumCase(..), _) => {
            check_other(cx, term, expected)
        }
        _ => {
            let (term, found) = infer(cx, term)?;
            if cx.conv(&found, expected)? {
                Ok(term)
            } else {
                Err(cx.mismatch(expected, &found))
            }
        }
    }
}

/// The type of a function's body, where the function's type has codomain
/// `cod`: the codomain at the variable the function binds.
#[inline(never)]
fn body_type(cx: &Ctx, cod: &Closure, mark: ProofMark) -> Result<Value> {
    Ok(cod.apply(&cx.g, Value::var_marked(cx.level(), mark))?)
}

/// The mark the kernel derives, checked against the one the term gave:
/// `E-MALFORMED` if it gave one and it differs (docs/core.md, "Proof
/// marks"). A wrong mark that called data a proof would, once proofs are
/// compared as equal (docs/proposals/full-proof-irrelevance.md stage 5),
/// make two different values equal, so a given mark is never trusted.
fn settle_mark(cx: &Ctx, given: ProofMark, derived: ProofMark, what: &str) -> Result<ProofMark> {
    debug_assert!(derived != ProofMark::Unknown, "a derived mark is decided");
    if given == ProofMark::Unknown || given == derived {
        return Ok(derived);
    }
    let says = |m: ProofMark| {
        if m.is_proof() {
            "a proof"
        } else {
            "not a proof"
        }
    };
    Err(malformed(
        cx,
        format!(
            "a {what} is marked {}, but its type's sort says {}",
            says(given),
            says(derived)
        ),
    ))
}

/// Whether values of type `ty` are proofs: whether `ty`, well typed in
/// `cx`, is a proposition. A function type is one exactly when its
/// codomain is (impredicativity), so that's read under the binder without
/// working out the domain's sort.
pub(crate) fn prop_mark(cx: &mut Ctx, ty: &Value) -> Result<ProofMark> {
    let level = cx.level();
    let mark = prop_mark_binding(cx, ty);
    cx.unbind(cx.level() - level);
    mark
}

/// A function type whose domain [`prop_mark_binding`] is reading.
struct DomainInProgress {
    name: Name,
    dom: Shared,
    cod: Closure,
    /// The context's level outside the function type.
    level: usize,
}

/// [`prop_mark`], leaving the binders it went under in `cx`. A loop: a type
/// can be computed, so its functions nest, on either side of the arrow, as
/// deeply as a number is large.
fn prop_mark_binding(cx: &mut Ctx, ty: &Value) -> Result<ProofMark> {
    let mut waiting: Vec<DomainInProgress> = Vec::new();
    let mut ty = ty.clone();
    loop {
        let sort = match sort_of_stuck(cx, &ty)? {
            Some(sort) => sort,
            None => match force(&cx.g, ty)? {
                Value::Pi(name, _, dom, cod, _) => {
                    ty = (*dom).clone();
                    waiting.push(DomainInProgress {
                        name,
                        dom,
                        cod,
                        level: cx.level(),
                    });
                    continue;
                }
                forced => sort_of(cx, &forced)?,
            },
        };
        let mark = ProofMark::of_sort(sort);
        let Some(function) = waiting.pop() else {
            return Ok(mark);
        };
        // The binder's mark is derived, never read off the value: it may
        // be an unchecked term's, and the codomain's sort can depend on
        // a comparison rule I answers (the SW-4671 review's F2).
        cx.unbind(cx.level() - function.level);
        ty = (function.cod).apply(&cx.g, Value::var_marked(function.level, mark))?;
        cx.bind(function.name, (*function.dom).clone(), mark);
    }
}

/// [`check`] of constructor `c` of `d` applied to `args`.
///
/// A field that is itself a constructor (`Cons x (Cons y …)`, or the
/// `NAdd a (NAdd b …)` of an `arithmetic` proof's reflected sum, 850 deep
/// for `853 * x`: SW-5650) is checked in the same loop rather than by a
/// call of [`check`]: the constructor waiting for it is set aside on a list
/// on the heap, and taken up again once the field is checked. So a level of
/// such nesting takes no Rust stack. The steps are those [`check`],
/// [`check_form`] and a call of this function would take, in the same
/// order: the visit `check` counts, the field's type forced, the
/// constructor's fields checked in turn, its result indices compared.
#[inline(never)]
fn check_ctor(
    cx: &mut Ctx,
    d: DataId,
    c: usize,
    args: &[Rc<Term>],
    expected: &Value,
) -> Result<Term> {
    let g = cx.g;
    // The constructors set aside for a field, innermost last.
    let mut waiting: Vec<CtorInProgress> = Vec::new();
    let mut ctor = start_ctor(cx, d, c, args, expected.clone())?;
    loop {
        let fields = &g.data(ctor.d).ctors[ctor.c].fields;
        if let Some(arg) = ctor.args.get(ctor.out.len()) {
            let ty = eval(&g, &ctor.env, &fields[ctor.out.len()].1)?;
            if let Term::Ctor(d, c, args) = &**arg {
                // `check(cx, arg, &ty)`, as `check` and `check_form` take it.
                g.machine.budget.nesting(PASS)?;
                let ty = force_ref(&g, &ty)?.into_owned();
                let inner = start_ctor(cx, *d, *c, args, ty)?;
                waiting.push(std::mem::replace(&mut ctor, inner));
                continue;
            }
            let arg = check(cx, arg, &ty)?;
            ctor.add_field(cx, arg)?;
        } else {
            let checked = finish_ctor(cx, ctor)?;
            let Some(outer) = waiting.pop() else {
                return Ok(checked);
            };
            ctor = outer;
            ctor.add_field(cx, checked)?;
        }
    }
}

/// A constructor [`check_ctor`] is checking: constructor `c` of `d` applied
/// to `args`, against `expected`, a `d` applied to `np` parameters and its
/// indices. Its first `out.len()` fields are checked; `env` holds the
/// parameters followed by those fields' values (as [`check_ctor_fields`]
/// keeps them).
struct CtorInProgress<'t> {
    d: DataId,
    c: usize,
    args: &'t [Rc<Term>],
    expected: Value,
    np: usize,
    env: Vec<Value>,
    out: Vec<Term>,
}

/// The checks [`check_ctor`] makes before the fields: that the constructor
/// exists, the expected type is its data type with the right number of
/// arguments, and it has as many fields as `args`.
#[inline(never)]
fn start_ctor<'t>(
    cx: &Ctx,
    d: DataId,
    c: usize,
    args: &'t [Rc<Term>],
    expected: Value,
) -> Result<CtorInProgress<'t>> {
    let g = cx.g;
    if g.env.get_data(d).and_then(|d| d.ctors.get(c)).is_none() {
        return Err(malformed(cx, "reference to an unknown constructor"));
    }
    let Value::Data(d2, type_args) = &expected else {
        return Err(ctor_mismatch(cx, d, c, &expected));
    };
    if d != *d2 {
        return Err(ctor_mismatch(cx, d, c, &expected));
    }
    let data = g.data(d);
    let np = data.params.len();
    if type_args.len() != np + data.indices.len() {
        return Err(malformed(
            cx,
            "a data type with the wrong number of arguments",
        ));
    }
    let env = type_args[..np].to_vec();
    let ctor = &data.ctors[c];
    let n = ctor.fields.len();
    if args.len() != n {
        return Err(malformed(cx, format!("`{}` needs {n} field(s)", ctor.name)));
    }
    Ok(CtorInProgress {
        d,
        c,
        args,
        expected,
        np,
        env,
        out: Vec::new(),
    })
}

impl CtorInProgress<'_> {
    /// Takes the next field, checked: its value is computed only if a later
    /// field's type or a result index mentions it.
    fn add_field(&mut self, cx: &mut Ctx, arg: Term) -> Result<()> {
        let g = cx.g;
        let ctor = &g.data(self.d).ctors[self.c];
        let (i, n) = (self.out.len(), ctor.fields.len());
        let needed = later_types_mention(&ctor.fields, i)
            || ctor.result.iter().any(|r| r.mentions(n - 1 - i));
        self.env
            .push(if needed { cx.eval(&arg)? } else { unused() });
        self.out.push(arg);
        Ok(())
    }
}

/// The constructor, its fields all checked, once its result indices (with
/// the parameters and fields substituted) are found to be the expected
/// type's.
#[inline(never)]
fn finish_ctor(cx: &mut Ctx, ctor: CtorInProgress) -> Result<Term> {
    let g = cx.g;
    let CtorInProgress {
        d,
        c,
        expected,
        np,
        env,
        out,
        ..
    } = ctor;
    let Value::Data(_, type_args) = &expected else {
        unreachable!("start_ctor checked the expected type is data")
    };
    let (params, indices) = type_args.split_at(np);
    for (r, expected_index) in g.data(d).ctors[c].result.iter().zip(indices) {
        let found = eval(&g, &env, r)?;
        if !cx.conv(&found, expected_index)? {
            return Err(ctor_index_mismatch(cx, d, c, params, &env, &expected)?);
        }
    }
    Ok(Term::ctor(d, c, out))
}

/// The error for constructor `c` of `d` where `expected` is another type.
#[cold]
#[inline(never)]
fn ctor_mismatch(cx: &Ctx, d: DataId, c: usize, expected: &Value) -> Diagnostic {
    let g = cx.g;
    cx.error(
        "E-TYPE-MISMATCH",
        "type mismatch",
        format!(
            "`{}` builds {}, but the expected type is `{}`",
            g.data(d).ctors[c].name,
            stitchwort_syntax::a_type(&g.data(d).name),
            cx.show(expected)
        ),
    )
}

/// The error for constructor `c` of `d`, its fields' values and the
/// parameters in `env`, whose result indices aren't `expected`'s.
#[cold]
#[inline(never)]
fn ctor_index_mismatch(
    cx: &Ctx,
    d: DataId,
    c: usize,
    params: &[Value],
    env: &[Value],
    expected: &Value,
) -> Result<Diagnostic> {
    let g = cx.g;
    let ctor = &g.data(d).ctors[c];
    let found_indices = ctor
        .result
        .iter()
        .map(|r| eval(&g, env, r))
        .collect::<budget::Result<Vec<Value>>>()?;
    let found_ty = Value::Data(d, params.iter().cloned().chain(found_indices).collect());
    Ok(cx.error(
        "E-TYPE-MISMATCH",
        "type mismatch",
        format!(
            "`{}` builds {}, but the expected type is `{}`",
            ctor.name,
            stitchwort_syntax::a_type(&cx.show(&found_ty)),
            cx.show(expected)
        ),
    ))
}

/// [`check`] of the forms it doesn't handle itself.
#[inline(never)]
fn check_other(cx: &mut Ctx, term: &Term, expected: &Value) -> Result<Term> {
    match (term, expected) {
        (Term::Lam(..), _) => Err(cx.error(
            "E-TYPE-MISMATCH",
            "type mismatch",
            format!(
                "this is a function, but the expected type is `{}`",
                cx.show(expected)
            ),
        )),
        (Term::Refl, Value::Eq(ty, a, b)) => {
            // Rule I at the point of use, under the reference evaluator:
            // two sides both marked proofs must be proofs, their type a
            // proposition (the SW-4671 review's F5). This is where `p = q`
            // checks for two proofs, so a wrong mark would show here first.
            #[cfg(feature = "reference")]
            if crate::value::both_proofs(&cx.g, a, b) {
                let sort = sort_of(cx, ty)?;
                assert_eq!(
                    sort,
                    Sort::Prop,
                    "internal error: rule I would equate two values marked proofs whose type isn't a proposition"
                );
            }
            #[cfg(not(feature = "reference"))]
            let _ = ty;
            if cx.conv(a, b)? {
                Ok(Term::Refl)
            } else {
                Err(cx
                    .error(
                        "E-REFL",
                        "`byComputing` can't prove this",
                        format!("`{}` and `{}` aren't equal", cx.show(a), cx.show(b)),
                    )
                    .with_generic_note(
                        "`byComputing` proves `a = b` only when both sides compute to the same value",
                    ))
            }
        }
        (Term::Refl, _) => Err(cx.error(
            "E-TYPE-MISMATCH",
            "type mismatch",
            format!(
                "`byComputing` proves an equation, but the expected type is `{}`",
                cx.show(expected)
            ),
        )),
        (Term::Case(ix, d, branches), _) => check_case(cx, *ix, *d, branches, expected),
        (Term::NumCase(ix, arms, default), _) => check_num_case(cx, *ix, arms, default, expected),
        _ => unreachable!("`check` handles the other forms itself"),
    }
}

/// Checks the fields `args` of constructor `c` of `d`, with `params` for the
/// data type's parameters. Returns the checked fields, and the parameters
/// followed by the fields' values: the context the constructor's result
/// indices are in. A field's value is computed only if a later field's type
/// or a result index mentions it.
fn check_ctor_fields(
    cx: &mut Ctx,
    d: DataId,
    c: usize,
    params: Vec<Value>,
    args: &[Rc<Term>],
) -> Result<(Vec<Term>, Vec<Value>)> {
    let g = cx.g;
    let ctor = &g.data(d).ctors[c];
    let n = ctor.fields.len();
    if args.len() != n {
        return Err(malformed(cx, format!("`{}` needs {n} field(s)", ctor.name)));
    }
    let mut env = params;
    let mut out = Vec::new();
    for (i, ((_, field_ty), arg)) in ctor.fields.iter().zip(args).enumerate() {
        let ty = eval(&g, &env, field_ty)?;
        let arg = check(cx, arg, &ty)?;
        let needed = later_types_mention(&ctor.fields, i)
            || ctor.result.iter().any(|r| r.mentions(n - 1 - i));
        env.push(if needed { cx.eval(&arg)? } else { unused() });
        out.push(arg);
    }
    Ok((out, env))
}

pub fn check_type(cx: &mut Ctx, term: &Term) -> Result<(Term, Sort)> {
    let (term, ty) = infer(cx, term)?;
    match force(&cx.g, ty)? {
        Value::Sort(s) => Ok((term, s)),
        other => Err(cx.error(
            "E-NOT-A-TYPE",
            "expected a type",
            format!("this has type `{}`, so it isn't a type", cx.show(&other)),
        )),
    }
}

/// The checked `let` before its body: name, type, value, erased, mark.
type LetHead = (Name, Rc<Term>, Rc<Term>, bool, ProofMark);

/// The premises of `Let(x, A, v, b)` before its body: `A` is a type (in
/// any universe: a proof, data and a type are all defined the same way), and
/// `v : A`. Leaves `x := v` defined in the context, for the body; the caller
/// removes it. Also whether `x` is erased when running: exactly when a
/// parameter of type `A` would be (a proposition, or a type former;
/// docs/proposals/let.md §6.1 rule 5), whatever the term said.
#[inline(never)]
fn check_let_value(
    cx: &mut Ctx,
    x: &Name,
    ty: &Term,
    value: &Term,
    given: ProofMark,
) -> Result<LetHead> {
    let (ty, sort) = check_type(cx, ty)?;
    let mark = settle_mark(cx, given, ProofMark::of_sort(sort), "`let`")?;
    let ty_value = cx.eval(&ty)?;
    let erased = sort == Sort::Prop || is_type_former(&cx.g, cx.level(), &ty_value)?;
    let value = Rc::new(check(cx, value, &ty_value)?);
    // Computed only when checking the body needs it (`Ctx::define`).
    cx.define(x.clone(), ty_value, value.clone(), mark);
    Ok((x.clone(), Rc::new(ty), value, erased, mark))
}

/// The universe that `ty` lives in. `ty` must be well typed in `cx`: the
/// arms for equations, data types and applied variables answer without
/// looking at its arguments.
pub(crate) fn sort_of(cx: &mut Ctx, ty: &Value) -> Result<Sort> {
    if let Some(sort) = sort_of_stuck(cx, ty)? {
        return Ok(sort);
    }
    match &*force_ref(&cx.g, ty)? {
        Value::Sort(s) => return universe_above(cx, *s),
        // An equation is a proposition. Answered without quoting it: the
        // quote of its sides can be exponentially larger than their values,
        // which share.
        Value::Eq(..) => return Ok(Sort::Prop),
        // A data type lives in its declared universe whatever its arguments
        // are, so they aren't quoted: an argument can be a list whose
        // normal form is enormous.
        Value::Data(d, _) => return Ok(cx.g.data(*d).sort),
        // Stuck once forced, `q (settle x k 3000)`: as above.
        forced @ Value::Neutral(..) => {
            if let Some(sort) = sort_of_stuck(cx, forced)? {
                return Ok(sort);
            }
        }
        _ => {}
    }
    let term = cx.quote_kept(ty)?;
    Ok(check_type(cx, &term)?.1)
}

/// The sort of a stuck type `ty` (a call, as glued, or a neutral value),
/// read off its head's type elimination by elimination, never computing the
/// call or reading back an argument: an argument can be enormous written
/// out (`f.fam (grow 22 (Leaf x))`). `None` for anything else, or when a
/// step isn't of the shape a well-typed elimination has.
fn sort_of_stuck(cx: &mut Ctx, ty: &Value) -> Result<Option<Sort>> {
    let (head, spine) = match ty {
        Value::Call(id, spine, _) => (Head::Def(*id), spine),
        Value::Neutral(head, spine) => (*head, spine),
        _ => return Ok(None),
    };
    // Glued, as in [`kept_type`]: going under the head's function type
    // must not compute a call in it either.
    let was = cx.g.machine.glue.replace(true);
    let ty = type_of_stuck(cx, &head, spine);
    cx.g.machine.glue.set(was);
    Ok(match ty? {
        Some(ty) => match force(&cx.g, ty)? {
            Value::Sort(s) => Some(s),
            _ => None,
        },
        None => None,
    })
}

/// The type of `head` eliminated by `spine`: the head's type, then for an
/// application the codomain at the argument, for a projection the field's
/// type at the parameters and earlier fields, for a `J` the motive at the
/// equation's right side and the proof. Arguments are substituted as
/// values, never read back. `None` for an unknown's head, a quotient form
/// that's a proof, or a step whose type isn't the shape it needs.
fn type_of_stuck(cx: &mut Ctx, head: &Head, spine: &Spine) -> Result<Option<Value>> {
    let g = cx.g;
    let elims: Vec<&Elim> = spine.iter().collect();
    let (mut ty, start) = match head {
        Head::Var(level, ..) => match cx.types.get(*level) {
            Some(ty) => (ty.clone(), 0),
            None => return Ok(None),
        },
        Head::Def(id) => (g.def(*id).ty_value.clone(), 0),
        Head::Meta(_) => return Ok(None),
        Head::Quot(form, _) => {
            let n = form.arity();
            let mut args = Vec::with_capacity(n);
            for elim in elims.iter().take(n) {
                let Elim::App(arg, _) = elim else {
                    return Ok(None);
                };
                args.push(arg.clone());
            }
            if args.len() < n {
                return Ok(None);
            }
            let ty = match form {
                // `Quot A R : Sort s` for `A : Sort s`.
                QuotForm::Type => Value::Sort(sort_of(cx, &args[0])?),
                QuotForm::Mk => quot_value(
                    QuotForm::Type,
                    vec![args[0].clone(), args[1].clone()],
                    ProofMark::NotProof,
                ),
                // `Quot.lift [A] [R] B f h q : B`.
                QuotForm::Lift => args[2].clone(),
                QuotForm::Ind | QuotForm::Sound => return Ok(None),
            };
            (ty, n)
        }
    };
    // The stuck value up to elimination `k`, for the steps whose type
    // mentions it.
    let prefix = |k: usize| {
        let mut spine = Spine::new();
        for elim in &elims[..k] {
            spine.push((*elim).clone());
        }
        Value::Neutral(*head, spine)
    };
    for (k, elim) in elims.iter().enumerate().skip(start) {
        let forced = force(&g, ty)?;
        ty = match (elim, &forced) {
            (Elim::App(arg, _), Value::Pi(_, _, _, cod, _)) => cod.apply(&g, arg.clone())?,
            (Elim::Proj(d, i), Value::Data(d2, params)) if d == d2 => {
                let Some(field) = g.data(*d).ctors.first().and_then(|c| c.fields.get(*i)) else {
                    return Ok(None);
                };
                let mut env = params.to_vec();
                for j in 0..*i {
                    let Value::Neutral(head, mut spine) = prefix(k) else {
                        unreachable!("a neutral value")
                    };
                    spine.push(Elim::Proj(*d, j));
                    env.push(Value::Neutral(head, spine));
                }
                eval(&g, &env, &field.1)?
            }
            (Elim::J { motive, .. }, Value::Eq(_, _, b)) => {
                let motive_at = apply(&g, (**motive).clone(), (**b).clone())?;
                apply(&g, motive_at, prefix(k))?
            }
            _ => return Ok(None),
        };
    }
    Ok(Some(ty))
}

#[inline(never)]
fn infer_j(
    cx: &mut Ctx,
    motive: &Term,
    base: &Term,
    proof: &Term,
    given: ProofMark,
) -> Result<(Term, Value)> {
    let g = cx.g;
    let (proof, proof_ty) = infer(cx, proof)?;
    let proof_ty = force(&g, proof_ty)?;
    // Ends given on the proof (`(p : x = y)`, from a term checked before)
    // were checked as an annotation by `infer`. Under the reference
    // evaluator they are also derived again from the bare proof's own type,
    // where it has one to infer (`byComputing` has none: it is checked
    // against the annotation), and compared, so rule K never rests on ends
    // the kernel didn't derive (the SW-4673 review).
    #[cfg(feature = "reference")]
    if let Term::Ann(bare, _) = proof.strip_loc()
        && Term::j_ends(&proof).is_some()
        && let Ok((_, derived)) = infer(cx, bare)
    {
        assert!(
            crate::value::conv(&g, cx.level(), &derived, &proof_ty)?,
            "internal error: a cast's ends aren't its proof's type"
        );
    }
    let Value::Eq(ty, x, y) = proof_ty else {
        return Err(cx.error(
            "E-TYPE-MISMATCH",
            "`J` needs a proof of an equation",
            format!("its last argument has type `{}`", cx.show(&proof_ty)),
        ));
    };
    let Term::Lam(y_name, Icit::Explicit, inner, y_given) = motive.strip_loc() else {
        return Err(motive_error(cx));
    };
    let Term::Lam(p_name, Icit::Explicit, body, p_given) = inner.strip_loc() else {
        return Err(motive_error(cx));
    };
    let y_mark = prop_mark(cx, &ty)?;
    let y_mark = settle_mark(cx, *y_given, y_mark, "`J` motive's binder")?;
    let p_mark = settle_mark(cx, *p_given, ProofMark::Proof, "`J` motive's binder")?;
    let level = cx.level();
    cx.bind(y_name.clone(), (*ty).clone(), y_mark);
    cx.bind(
        p_name.clone(),
        Value::Eq(
            ty.clone(),
            x.clone(),
            Shared::new(Value::var_marked(level, y_mark)),
        ),
        p_mark,
    );
    let result = check_type(cx, body);
    cx.unbind(2);
    let (body, body_sort) = result?;
    let result_mark = settle_mark(cx, given, ProofMark::of_sort(body_sort), "`J`")?;
    let motive = Term::Lam(
        y_name.clone(),
        Icit::Explicit,
        Rc::new(Term::Lam(
            p_name.clone(),
            Icit::Explicit,
            Rc::new(body),
            p_mark,
        )),
        y_mark,
    );
    let motive_value = cx.eval(&motive)?;
    let base_ty = apply(
        &g,
        apply(&g, motive_value.clone(), (*x).clone())?,
        Value::Refl,
    )?;
    let base = check(cx, base, &base_ty)?;
    let proof_value = cx.eval(&proof)?;
    let result = apply(&g, apply(&g, motive_value, (*y).clone())?, proof_value)?;
    // A cast into data carries its ends on its proof, `(p : x = y)`, for
    // rule K (docs/core.md, "The equality rule"); one already annotated
    // with its equation (checked again, or written so) keeps that. The ends
    // are written with every call as a call: one written out may hold
    // casts carrying ends of their own, each with the next call, so a
    // recursive definition's would double in size at each level.
    let proof = if result_mark == ProofMark::NotProof && Term::j_ends(&proof).is_none() {
        let written =
            |v: &Value| Ok::<_, Diagnostic>(Rc::new(quote_as_written(&g, cx.level(), v)?));
        let eq = Term::Eq(Some(written(&ty)?), written(&x)?, written(&y)?);
        Term::Ann(Rc::new(proof), Rc::new(eq))
    } else {
        proof
    };
    Ok((
        Term::J(Rc::new(motive), Rc::new(base), Rc::new(proof), result_mark),
        result,
    ))
}

/// The typing rule of a projection `t.i` of data type `d`
/// (docs/proposals/record-eta.md §6.2): `t`'s type, inferred, must be `d`
/// itself applied to parameters `ps` (never another type with the same
/// layout: the Lean projection bug, records.md §7.6), and `d` must have eta,
/// which says it has one constructor, no indices and is in `Type`, so taking
/// a field out never takes data out of a proof, or be a proposition with
/// one constructor and only proof fields (rule S's projections). The type
/// is field `i`'s declared type with `ps` for the parameters and `t.j` for
/// each earlier field `j`, which it may mention.
#[inline(never)]
fn infer_proj(cx: &mut Ctx, d: DataId, i: usize, t: &Term) -> Result<(Term, Value)> {
    let g = cx.g;
    let Some(data) = g.env.get_data(DataId(d.0)) else {
        return Err(malformed(cx, "reference to an unknown data type"));
    };
    // Rule S's stand-in for a field of a proof (docs/core.md, "The equality
    // rule") reads back as a projection: a proposition with one
    // constructor and only proof fields has one too, which takes a proof
    // out of a proof. With indices too: a field's type mentions only the
    // parameters and earlier fields, never the indices, so a `case` into
    // `Prop` with a motive constant in the indices gives the same proof.
    let proof_record = data.sort == Sort::Prop
        && data.ctors.len() == 1
        && data.ctors[0].field_sorts.iter().all(|s| *s == Sort::Prop);
    if !data.eta && !proof_record {
        return Err(malformed(
            cx,
            format!("`{}` has no eta, so it has no projections", data.name),
        ));
    }
    let fields = &data.ctors[0].fields;
    if i >= fields.len() {
        return Err(malformed(cx, format!("`{}` has no field {i}", data.name)));
    }
    let (t, t_ty) = infer(cx, t)?;
    let t_ty = force(&g, t_ty)?;
    let params = match t_ty {
        Value::Data(d2, params) if d2 == d => params,
        other => {
            return Err(cx.error(
                "E-TYPE-MISMATCH",
                format!("a projection of `{}` needs a value of that type", data.name),
                format!("this has type `{}`", cx.show(&other)),
            ));
        }
    };
    let t = Rc::new(t);
    let mut env = params.into_vec();
    env.truncate(data.params.len());
    for j in 0..i {
        env.push(cx.eval(&Term::Proj(d, j, t.clone()))?);
    }
    let ty = eval(&g, &env, &fields[i].1)?;
    Ok((Term::Proj(d, i, t), ty))
}

/// The typing rules of the quotient forms (docs/proposals/map-equality.md
/// §7.1), with every check on the form itself, whichever path reached it
/// (inferring, or checking against a type, which infers): the elaborator
/// isn't trusted for any of them.
///
/// - C1: each form has exactly its number of arguments.
/// - Shared premises, first: the carrier `A` is a type in some `Type i` (C2:
///   never a proposition), and `R : A -> A -> Prop` exactly (C3).
/// - C4: `lift`'s and `ind`'s quotient argument has type `Quot A R` for the
///   form's own `A` and `R`; `sound`'s proof is of the form's `R x y`;
///   `ind`'s case is about the form's own `Quot.mk`.
/// - C5: `lift`'s `B` is a type (in any sort) and `f : A -> B` doesn't
///   depend on its argument's value; `ind`'s motive returns `Prop` exactly.
/// - C6: `lift`'s respects proof is about the form's own `f`, `R` and `B`.
///
/// Also records D921's erasure flag, whatever the term said: for `mk`, that
/// the representative is erased (`A` a type former: its elements are types);
/// for `lift`, that the result is (`B` a proposition or a type former).
#[inline(never)]
fn infer_quot(
    cx: &mut Ctx,
    form: QuotForm,
    args: &[Rc<Term>],
    given: ProofMark,
) -> Result<(Term, Value)> {
    let g = cx.g;
    if args.len() != form.arity() {
        return Err(malformed(
            cx,
            format!(
                "`{}` takes {} arguments, its implicit ones included, but has {}",
                form.name(),
                form.arity(),
                args.len()
            ),
        ));
    }
    let shift = |t: &Term, by: usize| t.shift(&g, by, 0);
    let rc = Rc::new;
    // Each binder's type below is in `Type` (the carrier, checked so, or
    // the quotient of it), except `r`'s, a proof of the relation.
    let arrow_marked = |x: &str, dom: Term, cod: Term, mark: ProofMark| {
        Term::Pi(x.into(), Icit::Explicit, Rc::new(dom), Rc::new(cod), mark)
    };
    let arrow = |x: &str, dom: Term, cod: Term| arrow_marked(x, dom, cod, ProofMark::NotProof);
    let app = |f: Term, a: Term| Term::app(f, a);
    // The shared premises.
    let (carrier, sort) = check_type(cx, &args[0])?;
    let carrier_value = cx.eval(&carrier)?;
    if sort == Sort::Prop {
        return Err(cx
            .error(
                "E-UNIVERSE",
                "a quotient of a proposition",
                format!(
                    "the carrier of a quotient must be a type in `Type`, but `{}` is a proposition",
                    cx.show(&carrier_value)
                ),
            )
            .with_note(
                "quotients are of types' elements, not of a proposition's proofs \
                 (docs/proposals/map-equality.md §7.1)",
            ));
    }
    let relation_ty = arrow(
        "x",
        carrier.clone(),
        arrow("y", shift(&carrier, 1)?, Term::Sort(Sort::Prop)),
    );
    let relation_ty = cx.eval(&relation_ty)?;
    let relation = check(cx, &args[1], &relation_ty)?;
    let relation_value = cx.eval(&relation)?;
    let quot_ty = Term::Quot(
        QuotForm::Type,
        vec![rc(carrier.clone()), rc(relation.clone())],
        false,
        ProofMark::NotProof,
    );
    let quot_ty_value = quot_value(
        QuotForm::Type,
        vec![carrier_value.clone(), relation_value.clone()],
        ProofMark::NotProof,
    );
    // The result's: a quotient and its elements aren't proofs;
    // `Quot.ind` and `Quot.sound` are; `Quot.lift`'s is `B`'s.
    let mut lift_mark = ProofMark::NotProof;
    let (out, ty, erased) = match form {
        QuotForm::Type => (vec![], Value::Sort(sort), false),
        QuotForm::Mk => {
            let a = check(cx, &args[2], &carrier_value)?;
            let erased = is_erased(cx, &carrier_value)?;
            (vec![a], quot_ty_value, erased)
        }
        QuotForm::Lift => {
            let (result, result_sort) = check_type(cx, &args[2])?;
            lift_mark = ProofMark::of_sort(result_sort);
            let result_value = cx.eval(&result)?;
            // f : A -> B
            let f_ty = arrow("x", carrier.clone(), shift(&result, 1)?);
            let f_ty = cx.eval(&f_ty)?;
            let f = check(cx, &args[3], &f_ty)?;
            // h : (x: A) -> (y: A) -> R x y -> f x = f y
            let f3 = shift(&f, 3)?;
            let respects = arrow(
                "x",
                carrier.clone(),
                arrow(
                    "y",
                    shift(&carrier, 1)?,
                    arrow_marked(
                        "r",
                        app(app(shift(&relation, 2)?, Term::Var(1)), Term::Var(0)),
                        Term::Eq(
                            Some(rc(shift(&result, 3)?)),
                            rc(app(f3.clone(), Term::Var(2))),
                            rc(app(f3, Term::Var(1))),
                        ),
                        ProofMark::Proof,
                    ),
                ),
            );
            let respects = cx.eval(&respects)?;
            let h = check(cx, &args[4], &respects)?;
            let q = check(cx, &args[5], &quot_ty_value)?;
            let erased = is_erased(cx, &result_value)?;
            (vec![result, f, h, q], result_value, erased)
        }
        QuotForm::Ind => {
            // P : Quot A R -> Prop
            let motive_ty = arrow("q", quot_ty.clone(), Term::Sort(Sort::Prop));
            let motive_ty = cx.eval(&motive_ty)?;
            let motive = check(cx, &args[2], &motive_ty)?;
            // h : (x: A) -> P (Quot.mk [A] [R] x)
            let mk = Term::Quot(
                QuotForm::Mk,
                vec![
                    rc(shift(&carrier, 1)?),
                    rc(shift(&relation, 1)?),
                    rc(Term::Var(0)),
                ],
                false,
                ProofMark::NotProof,
            );
            let case_ty = arrow("x", carrier.clone(), app(shift(&motive, 1)?, mk));
            let case_ty = cx.eval(&case_ty)?;
            let h = check(cx, &args[3], &case_ty)?;
            let q = check(cx, &args[4], &quot_ty_value)?;
            let ty = apply(&g, cx.eval(&motive)?, cx.eval(&q)?)?;
            (vec![motive, h, q], ty, false)
        }
        QuotForm::Sound => {
            let x = check(cx, &args[2], &carrier_value)?;
            let y = check(cx, &args[3], &carrier_value)?;
            // r : R x y
            let related = app(app(relation.clone(), x.clone()), y.clone());
            let related = cx.eval(&related)?;
            let r = check(cx, &args[4], &related)?;
            let mk = |v: Value| {
                Shared::new(quot_value(
                    QuotForm::Mk,
                    vec![carrier_value.clone(), relation_value.clone(), v],
                    ProofMark::NotProof,
                ))
            };
            let ty = Value::Eq(
                Shared::new(quot_ty_value),
                mk(cx.eval(&x)?),
                mk(cx.eval(&y)?),
            );
            (vec![x, y, r], ty, false)
        }
    };
    let args = [carrier, relation]
        .into_iter()
        .chain(out)
        .map(Rc::new)
        .collect();
    let derived = match form {
        QuotForm::Ind | QuotForm::Sound => ProofMark::Proof,
        QuotForm::Lift => lift_mark,
        QuotForm::Type | QuotForm::Mk => ProofMark::NotProof,
    };
    let mark = settle_mark(cx, given, derived, "quotient form")?;
    Ok((Term::Quot(form, args, erased, mark), ty))
}

fn motive_error(cx: &Ctx) -> Diagnostic {
    cx.error(
        "E-CANNOT-INFER",
        "the first argument of `J` must be a function of two arguments",
        "write it as `y p => …`",
    )
    .with_kind(Kind::CannotInfer)
}

/// `Case(x, D, branches) ⇐ G`, where `x : D ps is` (docs/core.md "Case
/// trees"; docs/proposals/indexed-families.md §6.3). In the branch for each
/// constructor: its fields are bound, its result indices are unified with
/// `is` (for a type with indices), the solutions refine the whole context
/// and the goal, and then `x` *is* the constructor value, which is
/// substituted likewise. A branch whose indices conflict is impossible and
/// must have no body; every other branch must have one, checked in the
/// refined context against the refined goal. If unification is stuck, the
/// case is refused (`E-INDEX-STUCK`).
fn check_case(
    cx: &mut Ctx,
    ix: usize,
    d: DataId,
    branches: &[Branch],
    goal: &Value,
) -> Result<Term> {
    let g = cx.g;
    g.machine.budget.nesting(PASS)?;
    if ix >= cx.level() {
        return Err(malformed(cx, format!("variable {ix} is out of scope")));
    }
    // Refinement rewrites the whole environment. (A case is never under a
    // `let`, so nothing's pending here; this keeps it so.)
    cx.force_all()?;
    let x = cx.level() - 1 - ix;
    let Some(data) = g.env.get_data(DataId(d.0)) else {
        return Err(malformed(cx, "reference to an unknown data type"));
    };
    // A data type whose constructors aren't in yet isn't empty.
    if data.state != State::Final {
        return Err(malformed(
            cx,
            format!("a match on `{}`, which isn't finished", data.name),
        ));
    }
    let args = match &*force_ref(&g, &cx.types[x])? {
        Value::Data(d2, args) if *d2 == d => args.clone(),
        other => {
            return Err(cx.error(
                "E-TYPE-MISMATCH",
                "type mismatch",
                format!(
                    "this matches on {}, but `{}` has type `{}`",
                    stitchwort_syntax::a_type(&data.name),
                    cx.names[x],
                    cx.show(other)
                ),
            ));
        }
    };
    if args.len() != data.params.len() + data.indices.len() {
        return Err(malformed(
            cx,
            "a data type with the wrong number of arguments",
        ));
    }
    if branches.len() != data.ctors.len() {
        return Err(cx.error(
            "E-NONEXHAUSTIVE",
            "missing cases",
            format!("`{}` has {} constructors", data.name, data.ctors.len()),
        ));
    }
    if let Some((ctor, branch)) = data
        .ctors
        .iter()
        .zip(branches)
        .find(|(ctor, branch)| ctor.fields.len() != branch.names.len())
    {
        return Err(malformed(
            cx,
            format!(
                "the `{}` branch binds {} field(s), but it has {}",
                ctor.name,
                branch.names.len(),
                ctor.fields.len()
            ),
        ));
    }
    let goal_term = cx.quote_kept(goal)?;
    if data.sort == Sort::Prop && sort_of(cx, goal)? != Sort::Prop {
        // Like Lean, propositions defined together never eliminate into
        // data: a deliberately conservative rule
        // (docs/proposals/mutual-recursion.md §7.3).
        // A proposition with a field that holds it inside another type counts
        // as defined together with (a copy of) that type
        // (docs/proposals/nested-data-types.md §5.4).
        let nested = nested_field(&g, d);
        // A proposition with a field holding a proof of itself (`MkLoop
        // (next: Loop)`) is refused too (D1980, Lean's rule). In the
        // proof-irrelevant model every `l: Loop` is `MkLoop (Loop.inv l)`, so
        // data computed by recursion on `l` could always be unfolded once
        // more, and an irrelevant comparison would be undecidable (Carneiro;
        // docs/proposals/proof-irrelevance.md §5.1, §7.11).
        let recursive = data.ctors.iter().enumerate().find_map(|(c, ctor)| {
            ctor.fields
                .iter()
                .position(|(_, ty)| occurs(ty, &[d]).is_some())
                .map(|f| (c, f))
        });
        let only_proofs = data.ctors.len() <= 1
            && data
                .ctors
                .iter()
                .all(|c| c.field_sorts.iter().all(|s| *s == Sort::Prop));
        let subsingleton =
            data.group.len() == 1 && nested.is_none() && recursive.is_none() && only_proofs;
        if subsingleton && !data.indices.is_empty() {
            crate::proof_counts::record(&g, crate::proof_counts::Kind::IndexedPropIntoData, 1);
        }
        // A case whose every branch is impossible is never reached, so it
        // may produce anything (docs/proposals/indexed-families.md §6.4).
        if !subsingleton && !every_branch_impossible(cx, x, d, &args, branches, &goal_term)? {
            let note = if data.group.len() > 1 {
                format!(
                    "`{}` is a proposition, so its proofs are erased at runtime. It's defined \
                     together with other types, and matching on a proof of one of those can only \
                     produce another proof.",
                    data.name
                )
            } else if let Some((c, f)) = nested {
                format!(
                    "`{}` is a proposition, so its proofs are erased at runtime. Its field `{}` \
                     (of `{}`) holds a `{}` inside another type, so it counts as defined together \
                     with that type, and matching on a proof of it can only produce another \
                     proof.",
                    data.name, data.ctors[c].fields[f].0, data.ctors[c].name, data.name
                )
            } else if let (true, Some((c, f))) = (only_proofs, recursive) {
                format!(
                    "`{}` is a proposition, so its proofs are erased at runtime. Its field `{}` \
                     holds a proof of `{}` itself, and matching on such a proof can only produce \
                     another proof: otherwise checking whether two of its uses are equal could go \
                     on forever.",
                    data.name, data.ctors[c].fields[f].0, data.name
                )
            } else {
                format!(
                    "`{}` is a proposition, so its proofs are erased at runtime. Matching on one \
                     can only produce data when the proposition has at most one constructor and \
                     every field is itself a proof.",
                    data.name
                )
            };
            return Err(cx
                .error(
                    "E-PROP-ELIM",
                    format!("can't match on a proof of `{}` to produce data", data.name),
                    format!("the result type `{}` isn't a proposition", cx.show(goal)),
                )
                .with_note(note));
        }
    }

    let mut out = Vec::new();
    for (c, (ctor, branch)) in data.ctors.iter().zip(branches).enumerate() {
        let (saved_env, saved_types, branch_goal) =
            enter_branch(cx, x, d, c, &args, &branch.names, &goal_term)?;
        let result = match (&branch_goal, &branch.body) {
            (Some(goal), Some(body)) => check(cx, body, goal).map(|b| Some(Rc::new(b))),
            (None, None) => Ok(None),
            (Some(_), None) => Err(malformed(
                cx,
                format!(
                    "the `{}` branch is marked impossible, but `{}` can be here: its indices \
                     unify with `{}`'s",
                    ctor.name, ctor.name, cx.names[x]
                ),
            )),
            (None, Some(_)) => Err(malformed(
                cx,
                format!(
                    "the `{}` branch has a body, but `{}` can't be here: its indices conflict \
                     with `{}`'s",
                    ctor.name, ctor.name, cx.names[x]
                ),
            )),
        };
        cx.unbind(ctor.fields.len());
        cx.env = saved_env;
        cx.types = saved_types;
        out.push(Branch {
            names: branch.names.clone(),
            body: result?,
        });
    }
    Ok(Term::Case(ix, d, out.into()))
}

/// Whether every branch of a case on `x` (of type `d` applied to `args`)
/// is impossible: each constructor's indices conflict with the scrutinee's.
fn every_branch_impossible(
    cx: &mut Ctx,
    x: usize,
    d: DataId,
    args: &[Value],
    branches: &[Branch],
    goal_term: &Term,
) -> Result<bool> {
    let g = cx.g;
    if g.data(d).indices.is_empty() {
        return Ok(g.data(d).ctors.is_empty());
    }
    for (c, branch) in branches.iter().enumerate() {
        let (saved_env, saved_types, goal) =
            enter_branch(cx, x, d, c, args, &branch.names, goal_term)?;
        cx.unbind(branch.names.len());
        cx.env = saved_env;
        cx.types = saved_types;
        if goal.is_some() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Enters branch `c` of a case on variable `x`, of type `d` applied to
/// `args` (docs/proposals/indexed-families.md §6.3.4), in this order:
///
/// 1. binds the constructor's fields, named `names`;
/// 2. for a type with indices, unifies the constructor's result indices
///    with the scrutinee's ([`unify`]), each solution refining the whole
///    context and the goal;
/// 3. unless that found a conflict, substitutes `x := c fields` in the
///    context and the goal.
///
/// Returns the context as it was before, to restore after the branch, and
/// the refined goal, or `None` if the branch is impossible. The fields stay
/// bound. On an error, the context is left as it was.
fn enter_branch(
    cx: &mut Ctx,
    x: usize,
    d: DataId,
    c: usize,
    args: &[Value],
    names: &[Name],
    goal_term: &Term,
) -> Result<(Slots, Vec<Value>, Option<Value>)> {
    let base = cx.level();
    let saved_env = cx.env.clone();
    let saved_types = cx.types.clone();
    match refine_branch(cx, x, d, c, args, names, goal_term) {
        Ok(goal) => Ok((saved_env, saved_types, goal)),
        Err(e) => {
            cx.env = saved_env;
            cx.types = saved_types;
            cx.names.truncate(base);
            cx.pending.truncate(base);
            Err(e)
        }
    }
}

/// The work of [`enter_branch`], which may leave the context half refined
/// on an error.
fn refine_branch(
    cx: &mut Ctx,
    x: usize,
    d: DataId,
    c: usize,
    args: &[Value],
    names: &[Name],
    goal_term: &Term,
) -> Result<Option<Value>> {
    let g = cx.g;
    let data = g.data(d);
    let ctor = &data.ctors[c];
    let (params, indices) = args.split_at(data.params.len());
    debug_assert_eq!(cx.unforced, 0);
    let mut goal = eval(&g, &cx.env, goal_term)?;
    let base = cx.level();
    // 1. The fields, bound after everything in scope.
    let mut field_env = params.to_vec();
    for (((_, field_ty), name), sort) in ctor.fields.iter().zip(names).zip(&ctor.field_sorts) {
        let ty = eval(&g, &field_env, field_ty)?;
        field_env.push(Value::var_marked(cx.level(), ProofMark::of_sort(*sort)));
        cx.bind(name.clone(), ty, ProofMark::of_sort(*sort));
    }
    // 2. The indices.
    if !data.indices.is_empty() {
        let result = ctor
            .result
            .iter()
            .map(|r| eval(&g, &field_env, r))
            .collect::<budget::Result<Vec<Value>>>()?;
        let mut scope = Scope {
            env: std::mem::take(&mut cx.env).into(),
            types: std::mem::take(&mut cx.types),
            extra: vec![goal],
            rigid: vec![x],
        };
        let outcome = unify(
            &g,
            &mut scope,
            &data.indices,
            params.to_vec(),
            indices.to_vec(),
            result,
        );
        cx.env = scope.env.into();
        cx.types = scope.types;
        goal = scope.extra.pop().expect("the goal");
        match outcome? {
            Outcome::Solved(_) => {}
            Outcome::Conflict(_) => return Ok(None),
            Outcome::Stuck(constraint, reason) => {
                return Err(index_stuck(cx, x, &ctor.name, &constraint, &reason));
            }
        }
    }
    // 3. The matched variable *is* the constructor value, with the fields
    // as the solutions left them. Neither the fields' types nor the
    // solutions mention `x`, so only what was in scope before needs it.
    let fields: Vec<Value> = cx.env[base..].to_vec();
    let value = Value::Ctor(d, c, fields.into());
    let mut env = substitute_in(&g, &cx.env, x, &value, &cx.env[..base])?;
    env[x] = value.clone();
    env.extend_from_slice(&cx.env[base..]);
    let mut types = substitute_in(&g, &cx.env, x, &value, &cx.types[..base])?;
    types.extend_from_slice(&cx.types[base..]);
    let goal = substitute_in(&g, &cx.env, x, &value, &[goal])?
        .pop()
        .expect("one value in, one out");
    cx.env = env.into();
    cx.types = types;
    Ok(Some(goal))
}

/// `E-INDEX-STUCK`: unification for constructor `ctor` of a case on `x`
/// got stuck at `constraint`.
fn index_stuck(
    cx: &Ctx,
    x: usize,
    ctor: &Name,
    constraint: &Constraint,
    reason: &Reason,
) -> Diagnostic {
    let (lhs, rhs) = (cx.show(&constraint.lhs), cx.show(&constraint.rhs));
    let note = match reason {
        Reason::NotConstructor => format!(
            "`{lhs}` and `{rhs}` aren't both constructors, and neither is a variable that can \
             be solved; matching works when each index is a variable or built from \
             constructors"
        ),
        Reason::TypeFormer => "types aren't taken apart by matching".to_string(),
        Reason::Occurs => {
            "solving it would make a variable contain itself (or its own type)".to_string()
        }
        Reason::Proof => format!(
            "they're proofs of `{}`, and matching never takes proofs apart",
            cx.show(&constraint.ty)
        ),
        Reason::TypesDiffer { ty_right } => format!(
            "their types, `{}` and `{}`, aren't known to be the same",
            cx.show(&constraint.ty),
            cx.show(ty_right)
        ),
    };
    cx.error(
        "E-INDEX-STUCK",
        format!("can't tell whether `{ctor}` can be here"),
        format!(
            "matching `{}` against `{ctor}` needs `{lhs} = {rhs}`",
            cx.names[x]
        ),
    )
    .with_note(note)
}

/// `NumCase(x, arms, default) ⇐ G`: `x` must be a variable of type `Nat`,
/// and the arms' numbers strictly increasing (and at least one). Each arm is
/// checked with its number substituted for `x` throughout the context and the
/// goal, as a `case` branch substitutes its constructor value. The default is
/// checked with nothing new known. That makes it a weakened form of the nested
/// `Zero`/`Succ` cases it stands for (docs/proposals/number-patterns.md).
fn check_num_case(
    cx: &mut Ctx,
    ix: usize,
    arms: &[NumArm],
    default: &Term,
    goal: &Value,
) -> Result<Term> {
    let g = cx.g;
    g.machine.budget.nesting(PASS)?;
    if ix >= cx.level() {
        return Err(malformed(cx, format!("variable {ix} is out of scope")));
    }
    // Refinement rewrites the whole environment. (A case is never under a
    // `let`, so nothing's pending here; this keeps it so.)
    cx.force_all()?;
    let x = cx.level() - 1 - ix;
    let Some(nat) = g.env.builtins().nat else {
        return Err(malformed(cx, "a number case without `Nat`"));
    };
    // Registering `Nat` requires it to be finished, but as for `case`, the
    // type matched on must be.
    if g.data(nat).state != State::Final {
        return Err(malformed(
            cx,
            "a number case on `Nat`, which isn't finished",
        ));
    }
    // The elaborator only compiles a column of a `Nat` to a number case, so
    // anything else is a compiler bug.
    match &*force_ref(&g, &cx.types[x])? {
        Value::Data(d, params) if *d == nat && params.is_empty() => {}
        other => {
            return Err(malformed(
                cx,
                format!(
                    "a number case on `{}`, which has type `{}`",
                    cx.names[x],
                    cx.show(other)
                ),
            ));
        }
    }
    if arms.is_empty() {
        return Err(malformed(cx, "a number case with no numbers"));
    }
    if arms.windows(2).any(|w| w[0].value >= w[1].value) {
        return Err(malformed(
            cx,
            "a number case's numbers aren't in strictly increasing order",
        ));
    }
    let goal_term = cx.quote_kept(goal)?;
    // Checks `body` with `value` substituted for `x` throughout the context
    // and the goal.
    let refined = |cx: &mut Ctx, value: Value, body: &Term| -> Result<Term> {
        let mut env = substitute_in(&g, &cx.env, x, &value, &cx.env)?;
        env[x] = value.clone();
        let refined_types = substitute_in(&g, &cx.env, x, &value, &cx.types)?;
        debug_assert_eq!(cx.unforced, 0);
        let goal = eval(&g, &cx.env, &goal_term)?;
        let refined_goal = substitute_in(&g, &cx.env, x, &value, &[goal])?
            .pop()
            .expect("one value in, one out");
        let saved_env = std::mem::replace(&mut cx.env, env.into());
        let saved_types = std::mem::replace(&mut cx.types, refined_types);
        let result = check(cx, body, &refined_goal);
        cx.env = saved_env;
        cx.types = saved_types;
        result
    };
    let mut out = Vec::new();
    for arm in arms {
        let body = refined(cx, Value::Nat(arm.value.clone()), &arm.body)?;
        out.push(NumArm {
            value: arm.value.clone(),
            body: Rc::new(body),
        });
    }
    // The default is taken only for a number none of the arms has, so if
    // `x` is still a variable, the default is checked with it known to be
    // apart from those numbers (and any it was already known apart from).
    // A number case on it with no other numbers then takes its default
    // (`value::branch`; docs/proposals/literal-match-facts.md).
    let default = match &cx.env[x] {
        Value::Neutral(Head::Var(l, known, mark), spine) if *l == x && spine.is_empty() => {
            let mut numbers: Vec<BigUint> = arms.iter().map(|arm| (*arm.value).clone()).collect();
            numbers.extend(known.numbers(&g).iter().cloned());
            numbers.sort_unstable();
            numbers.dedup();
            let apart = Apart::new(&g, numbers.into());
            refined(
                cx,
                Value::Neutral(Head::Var(x, apart, *mark), Spine::new()),
                default,
            )?
        }
        _ => check(cx, default, goal)?,
    };
    Ok(Term::NumCase(ix, out.into(), Rc::new(default)))
}

/// [`substitute`], in a context whose environment is `env`: a variable
/// known apart from some numbers there ([`Apart`]) stays so.
pub fn substitute_in(
    g: &Ev,
    env: &[Value],
    x: usize,
    value: &Value,
    values: &[Value],
) -> budget::Result<Vec<Value>> {
    let identity = identity_in(env, x, value);
    let unchanged = Unchanged::new(g, x, known_in(env));
    let mut rebuild = Rebuild::new(g, &identity, Readback::AsWrittenOrFolded, Some(unchanged));
    values.iter().map(|v| rebuild.substitute(v)).collect()
}

/// The environment [`substitute_in`] evaluates in: `x` is `value`, and
/// every other variable is itself, with the [`Apart`] facts `env` has for
/// it.
fn identity_in(env: &[Value], x: usize, value: &Value) -> Vec<Value> {
    let mut identity: Vec<Value> = env
        .iter()
        .enumerate()
        .map(|(l, v)| match v {
            Value::Neutral(Head::Var(at, _, _), spine) if *at == l && spine.is_empty() => v.clone(),
            _ => Value::var(l),
        })
        .collect();
    identity[x] = value.clone();
    identity
}

/// What [`identity_in`] gives back for each variable but `x`: its facts,
/// or none for a variable whose slot holds a value.
fn known_in(env: &[Value]) -> impl Fn(usize) -> Option<Apart> + '_ {
    |l: usize| match env.get(l)? {
        Value::Neutral(Head::Var(at, known, _), spine) if *at == l && spine.is_empty() => {
            Some(*known)
        }
        _ => Some(Apart::NONE),
    }
}

/// A context as a case split refined it ([`refine_in`]).
pub struct Refined {
    pub env: Vec<Value>,
    pub types: Vec<Value>,
    pub goal: Value,
    /// For each variable, whether its value and type came back as they
    /// were (always, for one kept).
    pub unchanged: Vec<bool>,
}

/// A case split's refinement of a whole context: [`substitute_in`] of
/// `value` for `x` in `env`'s values, in `types` and in `goal`, with
/// `x`'s own value then set to `value`. A variable `l` for which `kept(l)`
/// holds has its value and type returned as they are without being looked
/// at: the caller promises they're values [`substitute_in`] would give
/// back as they are (as [`substitution_reach`] finds), so the result is
/// the same, value for value.
///
/// That is what makes a deep match linear rather than quadratic: each
/// level of a nested `match` binds a few more variables, and each split
/// refines the whole context, so looking at every variable at every split
/// cost the square of the depth (SW-7086). The variables bound before the
/// split variable, which can't mention it, are most of them.
pub fn refine_in(
    g: &Ev,
    env: &[Value],
    types: &[Value],
    x: usize,
    value: &Value,
    goal: &Value,
    kept: impl Fn(usize) -> bool,
) -> budget::Result<Refined> {
    let identity = identity_in(env, x, value);
    let unchanged = Unchanged::new(g, x, known_in(env));
    let mut rebuild = Rebuild::new(g, &identity, Readback::AsWrittenOrFolded, Some(unchanged));
    // With erasure active, evaluation drops erased fields, so nothing
    // comes back as it was.
    let keeping = !g.machine.erasure.active();
    let mut out = Refined {
        env: Vec::with_capacity(env.len()),
        types: Vec::with_capacity(types.len()),
        goal: Value::Refl,
        unchanged: Vec::with_capacity(env.len()),
    };
    for (l, (v, ty)) in env.iter().zip(types).enumerate() {
        if keeping && l != x && kept(l) {
            // `substitution_reach` and `Unchanged::look` are two walks that
            // must agree; in debug builds, check that what `kept` vouched
            // for does come back as it was.
            #[cfg(debug_assertions)]
            {
                let (_, v_same) = rebuild.substitute_same(v)?;
                let (_, ty_same) = rebuild.substitute_same(ty)?;
                debug_assert!(
                    v_same && ty_same,
                    "refine_in kept variable {l} (substituting for {x}), but substitution changes it"
                );
            }
            out.env.push(v.clone());
            out.types.push(ty.clone());
            out.unchanged.push(true);
            continue;
        }
        let (v, v_same) = rebuild.substitute_same(v)?;
        let (ty, ty_same) = rebuild.substitute_same(ty)?;
        out.env.push(v);
        out.types.push(ty);
        out.unchanged.push(v_same && ty_same && l != x);
    }
    out.env[x] = value.clone();
    out.goal = rebuild.substitute(goal)?;
    Ok(out)
}

/// How far [`substitute_in`] gives a value back as it is
/// ([`substitution_reach`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reach {
    /// Substituting for any variable at this level or above gives the
    /// value back as it is...
    pub level: usize,
    /// ... provided evaluation is gluing ([`Machine::glue`]), if the value
    /// holds a glued call, which is evaluated again to the call only then.
    ///
    /// [`Machine::glue`]: crate::machine::Machine::glue
    pub calls: bool,
}

/// How far [`substitute_in`] in a context whose environment is `env`
/// gives `v` back as it is: for any variable `x ≥ r`, where `r` is the
/// [`Reach`]'s level; `None` if there's no such `r` this can tell. That
/// holds when every variable in `v` is below `r` with the facts `env` has
/// for it, and every other node is one [`Unchanged`] accepts whatever `x`
/// is (no closure, metavariable, definition or number sum, and a glued
/// call only while gluing). It stays so while `env` keeps those
/// variables' facts: substituting for a variable at `r` or above leaves
/// them as they are. [`Unchanged`] accepts an unsolved metavariable, but
/// this doesn't: callers keep its answer, and a metavariable can be solved
/// later, after which substitution would put its solution in.
pub fn substitution_reach(g: &Ev, env: &[Value], v: &Value) -> Option<Reach> {
    if g.machine.erasure.active() {
        return None;
    }
    let known = known_in(env);
    let nat = g.env.builtins().nat;
    let mut seen: crate::collections::HashSet<*const ()> = Default::default();
    let mut first = |ptr: *const (), len: usize| len > 0 && seen.insert(ptr);
    let mut reach = Reach {
        level: 0,
        calls: false,
    };
    let mut todo: Vec<&Value> = vec![v];
    fn push_spine<'a>(spine: &'a Spine, todo: &mut Vec<&'a Value>) {
        for elim in spine.iter() {
            match elim {
                Elim::App(arg, _) => todo.push(arg),
                Elim::J {
                    motive, base, ends, ..
                } => {
                    todo.extend([&**motive, &**base]);
                    if let Some(ends) = ends {
                        todo.extend([&ends.ty, &ends.x, &ends.y]);
                    }
                }
                Elim::Proj(..) => {}
            }
        }
    }
    while let Some(v) = todo.pop() {
        match v {
            Value::Sort(_) | Value::Nat(_) | Value::Chars(_) | Value::Refl => {}
            Value::Data(_, args) => todo.extend(args.iter()),
            // Evaluation makes these numbers, as [`Unchanged`] says.
            Value::Ctor(d, c, fields)
                if Some(*d) == nat
                    && (*c == 0
                        || matches!(fields.first(), Some(Value::Nat(_) | Value::NatAdd(..)))) =>
            {
                return None;
            }
            Value::Ctor(_, _, fields) => {
                if first(fields.as_ptr().cast(), fields.len()) {
                    todo.extend(fields.iter());
                }
            }
            Value::Eq(ty, a, b) => todo.extend([&**ty, &**a, &**b]),
            Value::Neutral(Head::Var(l, k, _), spine) => {
                if known(*l) != Some(*k) {
                    return None;
                }
                reach.level = reach.level.max(l + 1);
                if first(spine.as_ptr().cast(), spine.len()) {
                    push_spine(spine, &mut todo);
                }
            }
            Value::Call(_, spine, _) => {
                reach.calls = true;
                if first(spine.as_ptr().cast(), spine.len()) {
                    push_spine(spine, &mut todo);
                }
            }
            _ => return None,
        }
    }
    Some(reach)
}

/// Substitutes `value` for variable `x` in each of `values`, with `level`
/// variables in scope. Case branches use this to refine the whole context:
/// with nested patterns, a variable matched later can appear in the type of
/// one bound earlier (`rest : res o` after `o` is matched as `L o'`). Each
/// value is read back with its glued calls kept (below).
pub fn substitute(
    g: &Ev,
    level: usize,
    x: usize,
    value: &Value,
    values: &[Value],
) -> budget::Result<Vec<Value>> {
    let mut env: Vec<Value> = (0..level).map(Value::var).collect();
    env[x] = value.clone();
    let unchanged = Unchanged::new(g, x, |l| (l < level).then_some(Apart::NONE));
    let mut rebuild = Rebuild::new(g, &env, Readback::AsWrittenOrFolded, Some(unchanged));
    values.iter().map(|v| rebuild.substitute(v)).collect()
}

/// Each of `values` read back ([`quote`]) and evaluated again in the
/// identity environment of `level` variables: what's left once every
/// solved metavariable in them is replaced by its solution, as the index
/// unifier, which doesn't look inside them, needs. Computed as
/// [`Rebuild`] does, so parts the values share are done once.
pub fn reread(g: &Ev, level: usize, values: &[Value]) -> budget::Result<Vec<Value>> {
    let identity: Vec<Value> = (0..level).map(Value::var).collect();
    let mut rebuild = Rebuild::new(g, &identity, Readback::Unfolded, None::<Unchanged<NoKnown>>);
    values.iter().map(|v| rebuild.value(v)).collect()
}

/// Each of `values` read back as written ([`quote_as_written`]) and
/// evaluated again in `env`, computed as [`Rebuild`] does: a case's goal,
/// made again for each branch. As substitution does, it keeps every glued
/// call as the call, so a call that steps at once in the goal is not
/// computed here (SW-7437), unless it is too large or too costly to write
/// out: then it is read back folded.
pub fn reread_in(g: &Ev, env: &[Value], values: &[Value]) -> budget::Result<Vec<Value>> {
    let readback = Readback::AsWrittenOrFolded;
    let mut rebuild = Rebuild::new(g, env, readback, None::<Unchanged<NoKnown>>);
    values.iter().map(|v| rebuild.value(v)).collect()
}

/// [`reread`], but with every glued call kept as the call where that isn't
/// too large or too costly to write out: for values the index unifier only substitutes
/// into, so that a call in them isn't computed (SW-7440).
pub fn reread_kept(g: &Ev, level: usize, values: &[Value]) -> budget::Result<Vec<Value>> {
    let identity: Vec<Value> = (0..level).map(Value::var).collect();
    let readback = Readback::AsWrittenOrUnfolded;
    let mut rebuild = Rebuild::new(g, &identity, readback, None::<Unchanged<NoKnown>>);
    values.iter().map(|v| rebuild.value(v)).collect()
}

/// The type of a [`Rebuild`] that doesn't track [`Unchanged`].
type NoKnown = fn(usize) -> Option<Apart>;

/// Which read-back a [`Rebuild`] stands for.
#[derive(Clone, Copy)]
pub(crate) enum Readback {
    /// [`quote_as_written`], as substitution reads back: every glued call
    /// as the call, so nothing is computed (SW-7434). A part too large or
    /// too costly to write out that way is read back by [`quote_folded`], which drops what
    /// a call that steps at once discards
    /// ([`quote_as_written_or`], SW-7455).
    AsWrittenOrFolded,
    /// The same, with [`quote`] for a part too large or too costly.
    AsWrittenOrUnfolded,
    /// [`quote`].
    Unfolded,
}

/// A part of a value as [`Rebuild`] made it: the new part, whether that
/// differs from the old one (if not, it is the old one, still shared), and
/// whether [`Unchanged::check`] would accept the old one.
#[derive(Clone)]
struct Rebuilt<T> {
    new: T,
    changed: bool,
    clean: bool,
}

/// `eval(ρ, quote(v))` for values `v` with `ρ.len()` variables in scope
/// (`quote_as_written` or `quote`, by [`Readback`]), as
/// [`substitute`], [`reread_in`] and [`reread`] compute it, built node by node where evaluating the readback
/// would rebuild the node from its parts (SW-2481).
///
/// A deep match refines the context at every step, and the values in it
/// share parts: matching `FSucc` on a `Fin` k times leaves the first
/// variable as `FSucc` around `FSucc` … k deep, the next variable as the
/// same chain one shorter, and so on, all sharing their tails. Reading
/// each back and evaluating it again would write every chain out in full,
/// so each step would cost the square of the depth, and a k-armed `Fin`
/// table about k³ (k⁴ with the equation generator's probe of each arm).
/// So a constructor's fields, by address, are rebuilt once per
/// substitution, however many values share them, and a part that comes out
/// the same is kept as it is, still shared.
///
/// The result is the same value, node for node, as `eval(ρ, quote(v))`,
/// since only these nodes are built
/// directly, each as the readback and evaluation would build it:
///
/// - a variable with no eliminations: readback gives `Var`, evaluation
///   looks it up, so it's `ρ`'s entry;
/// - a variable applied to arguments, where `ρ`'s entry for it is a
///   variable: evaluation applies that to the arguments, each evaluated
///   alone, which adds each to its spine (`value::apply_step`);
/// - an unsolved metavariable applied to arguments (or to none): readback
///   gives `Term::Meta`, which evaluates to the same metavariable while it
///   has no solution, and evaluation applies that to the arguments as for
///   a variable. An unfinished `match`'s call is one, applied to every
///   `let` before it (SW-7364);
/// - `Sort`, a number and `Refl` are read back and evaluated as themselves;
/// - a type former `Data`, an equation type `Eq`, and a constructor:
///   readback and evaluation are structural there (`QuoteTask::Data`/
///   `Ctor`/`Eq`, and `value::fields` and `Frame::EqParts`), each part read
///   back and evaluated alone in the same `ρ`, and nothing is forced (a
///   node that's none of these needs forcing to be one). A constructor is
///   made as `native::ctor` makes it from the rebuilt fields: a number if
///   it's `Zero` or `Succ` of a number, else `Value::Ctor`. The exceptions
///   are left to the readback: with erasure active, evaluation puts the
///   placeholder for erased fields, so nothing is built directly then; and
///   read back unfolded, `Succ` around a glued call is read back through
///   the call's unfolding (`value::succ_unglued`).
///
/// Every other node (a sum `k + x`, read back as a call of `add`; a spine
/// other than a variable's or unsolved metavariable's applications; a
/// closure, a call, a solved metavariable, a compact list) is read back and evaluated as before, as
/// a part on its own; for substitution, only if [`Unchanged::check`] turns
/// it down, else it's kept as it is: what reading it back as written and
/// evaluating that would make again, the call with its arguments.
///
/// "Read back as written" is throughout "unless that is too large or too
/// costly to write out": such a part is read back computing its calls instead
/// ([`quote_as_written_or`]), and is a convertible value.
///
/// Substitution reads back as written ([`quote_as_written`]): every glued
/// call stays the call, so nothing is computed that the context didn't
/// already compute. Read back folded, a call that steps at once is forced,
/// and inside a closure (a hypothesis's type, a goal under a binder) every
/// such call is forced each time the context is refined, though nothing
/// may ever look at it: `if k == 1000 then f (tower 6 3 % 7) else …`
/// multiplied out 3^(16^6) at each branch (SW-7434). The call means its
/// unfolding, so the result is convertible with the folded readback's;
/// it differs only where a call that steps at once is kept. Read back
/// folded ([`quote_folded`]) that is the same term, but whatever in the
/// elaborator reads a refined value as written ([`quote_as_written`]) sees
/// the call where it saw the unfolding: `.read` on `Int.leq (NegSucc m)
/// (NegSucc (Succ n)) = False` reads the `Int` test, not the `Nat` one it
/// computes to. So an elaborated term can come out different, though
/// convertible.
///
/// For substitution, it also works out, in the same pass, whether
/// [`Unchanged::check`] would accept each value: [`Unchanged`] looks
/// through the same nodes, accepting one when it accepts its parts (and,
/// at a variable, when the variable isn't `x` and its [`Apart`] facts are
/// the context's), so the answer for a node built directly comes from its
/// parts', remembered with them, and only the other nodes are handed to
/// [`Unchanged::check`]. Asked of each whole value, it would look through
/// the shared chains again for every value that changes (it forgets what
/// it saw in a value it turns down).
///
/// A variable's or metavariable's applications are remembered by their
/// spine's address too, as [`Unchanged`] does: `let`s whose values apply a
/// function to the one before twice share spines, as do `let`s bound to
/// `match`es, each an unknown applied to every `let` before it, and
/// walked as a tree they'd be exponential.
/// Each node visited is a step of the budget, as reading it back was.
pub(crate) struct Rebuild<'g, 'r, K> {
    g: &'g Ev<'g>,
    rho: &'r [Value],
    /// `rho` as the environment the read-backs are evaluated in, built at
    /// the first one: every closure they make shares it, where a copy for
    /// each is a context's worth of values per closure.
    shared: Option<Env>,
    readback: Readback,
    /// For substitution: which values may be kept as they are.
    unchanged: Option<Unchanged<'g, K>>,
    /// Each constructor's fields seen so far that other values share, by
    /// address, as rebuilt. The values being rebuilt outlive the
    /// substitution, so an address isn't reused while it's a key.
    fields: crate::collections::HashMap<*const (), Rebuilt<Values>>,
    /// The same for a variable's or unsolved metavariable's applications:
    /// their arguments rebuilt,
    /// by the address of the spine.
    spines: crate::collections::HashMap<*const (), Rebuilt<Spine>>,
    /// [`Rebuild::start`]'s parts done, empty between values.
    done: Vec<Rebuilt<Value>>,
}

impl<'g, 'r, K: Fn(usize) -> Option<Apart>> Rebuild<'g, 'r, K> {
    pub(crate) fn new(
        g: &'g Ev<'g>,
        rho: &'r [Value],
        readback: Readback,
        unchanged: Option<Unchanged<'g, K>>,
    ) -> Self {
        Rebuild {
            g,
            rho,
            shared: None,
            readback,
            unchanged,
            fields: Default::default(),
            spines: Default::default(),
            done: Vec::new(),
        }
    }

    /// `eval(ρ, quote(v))`.
    pub(crate) fn value(&mut self, v: &Value) -> budget::Result<Value> {
        Ok(self.start(v)?.new)
    }

    /// What substitution makes of `v`: `v` itself if [`Unchanged::check`]
    /// accepts it, else `eval(ρ, quote_as_written(v))`.
    fn substitute(&mut self, v: &Value) -> budget::Result<Value> {
        Ok(self.substitute_same(v)?.0)
    }

    /// [`Rebuild::substitute`], and whether it gave `v` back as it is.
    fn substitute_same(&mut self, v: &Value) -> budget::Result<(Value, bool)> {
        let done = self.start(v)?;
        Ok(if done.clean {
            (v.clone(), true)
        } else {
            (done.new, false)
        })
    }

    /// `v` rebuilt. A work list, not recursion: a list of a million
    /// elements is a million nested constructors. Each part is visited
    /// (`RebuildTask::Visit`), and a node built from its parts is put
    /// together once they're done, from the top of `done`.
    fn start(&mut self, v: &Value) -> budget::Result<Rebuilt<Value>> {
        // With erasure active, evaluation puts the placeholder for erased
        // fields, so nothing is built directly.
        if self.g.machine.erasure.active() {
            return self.read_back(v);
        }
        let mut tasks = Vec::new();
        // Kept between values, so a context's variables, each done at
        // once, cost no allocation.
        let mut done = std::mem::take(&mut self.done);
        done.clear();
        // Most values in a context are variables, done at once.
        self.visit(v, &mut tasks, &mut done)?;
        while let Some(task) = tasks.pop() {
            match task {
                RebuildTask::Visit(v) => self.visit(v, &mut tasks, &mut done)?,
                RebuildTask::Build(v, n) => {
                    let at = done.len() - n;
                    let changed = done[at..].iter().any(|p| p.changed);
                    let clean = self.unchanged.is_some() && done[at..].iter().all(|p| p.clean);
                    let parts: Vec<Value> = done.drain(at..).map(|p| p.new).collect();
                    let built = self.build(v, parts, changed, clean);
                    done.push(built);
                }
            }
        }
        let out = done.pop().expect("one value");
        self.done = done;
        Ok(out)
    }

    /// Whether [`Unchanged`] accepts variable `l` with facts `known`.
    fn clean_var(&self, l: usize, known: Apart) -> bool {
        self.unchanged
            .as_ref()
            .is_some_and(|u| l != u.x && Some(known) == (u.known)(l))
    }

    /// Rebuilds `v` if it's done at once, or else schedules its parts and
    /// putting it together.
    fn visit<'v>(
        &mut self,
        v: &'v Value,
        tasks: &mut Vec<RebuildTask<'v>>,
        done: &mut Vec<Rebuilt<Value>>,
    ) -> budget::Result<()> {
        self.g.machine.budget.step()?;
        // Put together last, from its parts visited first-first.
        let parts = |tasks: &mut Vec<RebuildTask<'v>>,
                     values: &mut dyn DoubleEndedIterator<Item = &'v Value>| {
            let at = tasks.len();
            tasks.push(RebuildTask::Build(v, 0));
            tasks.extend(values.rev().map(RebuildTask::Visit));
            tasks[at] = RebuildTask::Build(v, tasks.len() - at - 1);
        };
        match v {
            Value::Sort(_) | Value::Nat(_) | Value::Refl => done.push(Rebuilt {
                new: v.clone(),
                changed: false,
                clean: self.unchanged.is_some(),
            }),
            Value::Neutral(Head::Var(l, known, _), spine)
                if spine.is_empty() && *l < self.rho.len() =>
            {
                let clean = self.clean_var(*l, *known);
                let new = &self.rho[*l];
                let same = matches!(new, Value::Neutral(Head::Var(l2, k2, _), s)
                    if l2 == l && k2 == known && s.is_empty());
                done.push(Rebuilt {
                    new: if same { v.clone() } else { new.clone() },
                    changed: !same,
                    clean,
                });
            }
            Value::Neutral(head, spine) if self.head_applied(head, spine) => {
                let memo = spine
                    .shared_key()
                    .and_then(|key| self.spines.get(&key).cloned());
                match memo {
                    Some(memo) => done.push(self.applied(v, memo)),
                    None => {
                        let args = spine.iter().map(|e| match e {
                            Elim::App(arg, _) => arg,
                            _ => unreachable!("only applications"),
                        });
                        parts(tasks, &mut { args });
                    }
                }
            }
            Value::Ctor(d, _, fields) if !self.succ_of_call(*d, fields) => {
                let memo = (fields.is_shared())
                    .then(|| self.fields.get(&fields_key(fields)).cloned())
                    .flatten();
                match memo {
                    Some(memo) => done.push(self.ctor(v, memo)),
                    None => parts(tasks, &mut fields.iter()),
                }
            }
            Value::Data(_, args) => parts(tasks, &mut args.iter()),
            Value::Eq(ty, a, b) => parts(tasks, &mut [&**ty, &**a, &**b].into_iter()),
            _ => done.push(self.read_back(v)?),
        }
        Ok(())
    }

    /// Whether `l` applied to `spine` is built directly: only
    /// applications, of a variable `ρ` keeps a variable.
    fn var_applied(&self, l: usize, spine: &Spine) -> bool {
        l < self.rho.len()
            && spine.iter().all(|e| matches!(e, Elim::App(..)))
            && matches!(&self.rho[l], Value::Neutral(Head::Var(l2, _, _), s)
                if s.is_empty() && *l2 < self.rho.len())
    }

    /// Whether `head` applied to `spine` is built directly: a variable as
    /// [`Rebuild::var_applied`] says, or an unsolved metavariable applied
    /// to arguments only.
    fn head_applied(&self, head: &Head, spine: &Spine) -> bool {
        match *head {
            Head::Var(l, _, _) => self.var_applied(l, spine),
            Head::Meta(m) => {
                self.g.meta_solution(m).is_none()
                    && spine.iter().all(|e| matches!(e, Elim::App(..)))
            }
            Head::Def(_) | Head::Quot(..) => false,
        }
    }

    /// Node `v` put together from its rebuilt `parts`, of which any
    /// `changed`, and all are `clean`.
    fn build(
        &mut self,
        v: &Value,
        parts: Vec<Value>,
        changed: bool,
        clean: bool,
    ) -> Rebuilt<Value> {
        let new = |parts: Vec<Value>| parts.into_iter();
        match v {
            Value::Neutral(_, spine) => {
                let memo = Rebuilt {
                    new: if changed {
                        let elims = spine.iter().zip(new(parts)).map(|(e, arg)| match e {
                            Elim::App(_, icit) => Elim::App(arg, *icit),
                            _ => unreachable!("only applications"),
                        });
                        elims.collect()
                    } else {
                        spine.clone()
                    },
                    changed,
                    clean,
                };
                if let Some(key) = spine.shared_key() {
                    self.spines.insert(key, memo.clone());
                }
                self.applied(v, memo)
            }
            Value::Ctor(_, _, fields) => {
                let memo = Rebuilt {
                    new: if changed {
                        Values::from(parts)
                    } else {
                        fields.clone()
                    },
                    changed,
                    clean,
                };
                // Fields held once are reached once (unless what holds
                // them is shared another way), so aren't worth remembering.
                if fields.is_shared() {
                    self.fields.insert(fields_key(fields), memo.clone());
                }
                self.ctor(v, memo)
            }
            Value::Data(d, _) => Rebuilt {
                new: if changed {
                    Value::Data(*d, new(parts).collect())
                } else {
                    v.clone()
                },
                changed,
                clean,
            },
            Value::Eq(..) => Rebuilt {
                new: if changed {
                    let mut parts = new(parts).map(Shared::new);
                    let mut part = || parts.next().expect("three parts");
                    Value::Eq(part(), part(), part())
                } else {
                    v.clone()
                },
                changed,
                clean,
            },
            _ => unreachable!("only these are put together"),
        }
    }

    /// Variable `v` applied to arguments, with its spine rebuilt as `spine`:
    /// `ρ`'s variable for it applied to them. Or an unsolved metavariable
    /// applied to them, which evaluation makes of `Term::Meta` (as itself)
    /// applied to them.
    fn applied(&self, v: &Value, spine: Rebuilt<Spine>) -> Rebuilt<Value> {
        let (l, known) = match v {
            Value::Neutral(Head::Var(l, known, _), _) => (l, known),
            Value::Neutral(Head::Meta(m), _) => {
                return Rebuilt {
                    new: if spine.changed {
                        Value::Neutral(Head::Meta(*m), spine.new)
                    } else {
                        v.clone()
                    },
                    changed: spine.changed,
                    clean: spine.clean,
                };
            }
            _ => unreachable!("a variable or metavariable applied"),
        };
        let Value::Neutral(Head::Var(l2, k2, m2), _) = &self.rho[*l] else {
            unreachable!("checked by `var_applied`")
        };
        let changed = spine.changed || l2 != l || k2 != known;
        Rebuilt {
            new: if changed {
                Value::Neutral(Head::Var(*l2, *k2, *m2), spine.new)
            } else {
                v.clone()
            },
            changed,
            clean: spine.clean && self.clean_var(*l, *known),
        }
    }

    /// Constructor `v` with its fields rebuilt as `fields`: made as
    /// `native::ctor` would make it.
    fn ctor(&self, v: &Value, fields: Rebuilt<Values>) -> Rebuilt<Value> {
        let g = self.g;
        let Value::Ctor(d, c, old) = v else {
            unreachable!("a constructor")
        };
        // `Zero`, or `Succ` of a number, is a number, which `Unchanged`
        // turns down for that reason.
        let number = |fields: &[Value]| {
            Some(*d) == g.env.builtins().nat
                && (*c == 0 || matches!(fields.first(), Some(Value::Nat(_) | Value::NatAdd(..))))
        };
        let clean = fields.clean && !number(old);
        if number(&fields.new) {
            Rebuilt {
                new: crate::native::ctor(g, *d, *c, fields.new.to_vec()),
                changed: true,
                clean,
            }
        } else if fields.changed {
            Rebuilt {
                new: Value::Ctor(*d, *c, fields.new),
                changed: true,
                clean,
            }
        } else {
            Rebuilt {
                new: v.clone(),
                changed: false,
                clean,
            }
        }
    }

    /// `v` read back and evaluated again, as a whole; or for substitution,
    /// kept if [`Unchanged`] accepts it.
    fn read_back(&mut self, v: &Value) -> budget::Result<Rebuilt<Value>> {
        let clean = match &mut self.unchanged {
            Some(unchanged) => unchanged.check(v),
            None => false,
        };
        if clean {
            return Ok(Rebuilt {
                new: v.clone(),
                changed: false,
                clean,
            });
        }
        let level = self.rho.len();
        let term = match self.readback {
            Readback::AsWrittenOrFolded => quote_as_written_or(self.g, level, v, || {
                quote_folded(self.g, level, v).map(Some)
            })?,
            Readback::AsWrittenOrUnfolded => {
                quote_as_written_or(self.g, level, v, || quote(self.g, level, v).map(Some))?
            }
            Readback::Unfolded => quote(self.g, level, v)?,
        };
        let env = self
            .shared
            .get_or_insert_with(|| Env::from(self.rho))
            .clone();
        Ok(Rebuilt {
            new: eval_shared(self.g, env, &term)?,
            changed: true,
            clean,
        })
    }

    /// Whether constructor `d` with `fields` is `Succ` around `Succ` …
    /// around a glued call, which the unfolded readback builds another way
    /// (`value::succ_unglued`).
    fn succ_of_call(&self, d: DataId, fields: &[Value]) -> bool {
        let nat = self.g.env.builtins().nat;
        if !matches!(self.readback, Readback::Unfolded) || Some(d) != nat {
            return false;
        }
        let mut field = fields.first();
        loop {
            match field {
                Some(Value::Call(..)) => return true,
                Some(Value::Ctor(d2, 1, inner)) if Some(*d2) == nat => field = inner.first(),
                _ => return false,
            }
        }
    }
}

/// [`Rebuild`]'s work still to do.
enum RebuildTask<'v> {
    Visit(&'v Value),
    /// Put this node together from the last this many parts done.
    Build(&'v Value, usize),
}

/// The key a constructor's fields are remembered by: their address.
fn fields_key(fields: &Values) -> *const () {
    fields.as_ptr().cast()
}

/// Which values [`substitute`] and [`substitute_in`] can return as they
/// are, rather than reading them back and evaluating them again (SW-1106).
///
/// Refining a branch's context substitutes into every value in it, and most
/// of them, often all but a few, don't mention the matched variable: a list
/// bound by a `let`, the types of unrelated hypotheses. Reading those back
/// and evaluating them again cost time and memory in proportion to the
/// whole context at every branch.
///
/// Substitution evaluates `quote_as_written(v)` in an environment `ρ` that maps
/// `x` to the constructor value and every other variable `l` to itself, as
/// `Var(l, known(l))`. A value `v` is returned as it is when
/// [`Unchanged::check`] finds, looking through its constructors,
/// eliminations and glued calls' arguments, that:
///
/// - no variable in it is `x`;
/// - every variable `Var(l, k)` in it is in scope and has `k == known(l)`,
///   which is what `ρ` would give back, so no [`Apart`] fact is gained or
///   lost;
/// - its heads are variables or unsolved metavariables only: no solved
///   metavariable (whose solution, read back, would be substituted in;
///   an unsolved one reads back as `Term::Meta(m)`, which evaluates to
///   the same head, and its spine is looked through as a variable's is),
///   no folded definition (which,
///   evaluated again under a different transparency set or once its body
///   is admitted, could unfold) and no quotient form (whose evaluation
///   forces its quotient argument);
/// - if it has a glued call, gluing is on, so evaluation makes the call
///   again rather than unfolding it;
/// - it has no closure ([`Value::Pi`], [`Value::Lam`]): reading one back
///   evaluates its body, and evaluating that readback makes it the new
///   body, in place of the term and environment it had;
/// - it has no `Zero` or `Succ` of a number as a [`Value::Ctor`], which
///   evaluation would make a [`Value::Nat`] or [`Value::NatAdd`]
///   ([`crate::native::ctor`]): a case on a `Nat` puts one in the
///   environment;
/// - it has no [`Value::NatAdd`], read back as `Succ x` (evaluated to a
///   constructor) or `add k x` (which forces `x`);
/// - it has no [`Value::Resumption`] (which never reaches the checker),
///   and no field is erased (no erasure is active).
///
/// Soundness needs only the first: substituting for `x` in a value that
/// doesn't mention it changes nothing, so `v` is convertible with what
/// substitution would make, and the refined context means what it did. (A
/// glued call is judged by its arguments: its unfolding is the definition,
/// which is closed, applied to them.) The other conditions keep the result
/// the same *value*, not just a convertible one, so that nothing the
/// elaborator builds from a refined context (terms, and so hashes, and
/// diagnostics) changes: with them, `ρ` gives back every variable of `v` as
/// it is, and evaluating `v`'s readback rebuilds `v` node by node: a glued
/// call, even one that steps at once ([`crate::value::matches_at_once`]:
/// `List.replicate 160000 'a'`), is read back as written, so evaluated again
/// it's the call. The check is conservative: a value it can't vouch for (a
/// function type, say) is substituted into as before.
///
/// Shared sequences (constructor fields, spines) found clean by a value
/// that is itself clean are looked at once per substitution, however many
/// later values share them. Those found by a value that turns out unclean
/// are looked at again if a later value shares them, as [`Rebuild`] forgets
/// its parts of such a value. So across clean values the check is linear in
/// the size of the values as stored, and it allocates its work list and two
/// sets.
pub(crate) struct Unchanged<'g, K> {
    g: &'g Ev<'g>,
    x: usize,
    known: K,
    /// The shared sequences found clean by the values checked so far, by
    /// address. Nothing is ever removed: removals leave tombstones, whose
    /// growth, and so allocation count, would depend on hashes (and so
    /// addresses).
    seen: crate::collections::HashSet<*const ()>,
    /// Those found while checking the value being checked now.
    current: crate::collections::HashSet<*const ()>,
}

impl<'g, K: Fn(usize) -> Option<Apart>> Unchanged<'g, K> {
    pub(crate) fn new(g: &'g Ev<'g>, x: usize, known: K) -> Self {
        Unchanged {
            g,
            x,
            known,
            seen: Default::default(),
            current: Default::default(),
        }
    }

    /// Whether substitution would give `value` back (see [`Unchanged`]).
    pub(crate) fn check(&mut self, value: &Value) -> bool {
        // Evaluation drops erased fields then (`value::fields`).
        let clean = !self.g.machine.erasure.active() && self.look(value);
        if clean {
            self.seen.extend(self.current.drain());
        } else {
            self.current.clear();
        }
        clean
    }

    /// The work of [`Unchanged::check`], which leaves `current` holding the
    /// sequences it looked at; [`Unchanged::check`] commits them if the
    /// value is clean and drops them otherwise. A work list, not recursion:
    /// a list of a million elements is a million nested constructors.
    fn look(&mut self, value: &Value) -> bool {
        let mut todo: Vec<&Value> = vec![value];
        while let Some(v) = todo.pop() {
            match v {
                Value::Sort(_) | Value::Nat(_) | Value::Chars(_) | Value::Refl => {}
                // Read back, a closure's body is evaluated, and the
                // readback becomes the new closure's body, in place of the
                // term and environment it had.
                Value::Pi(..) | Value::Lam(..) => return false,
                Value::Data(_, args) => todo.extend(args.iter()),
                // `Zero`, or `Succ` of a number, which evaluation makes a
                // number (`native::ctor`), so reads back differently:
                // matching made it, as the matched variable's value.
                Value::Ctor(d, c, fields)
                    if Some(*d) == self.g.env.builtins().nat
                        && (*c == 0
                            || matches!(
                                fields.first(),
                                Some(Value::Nat(_) | Value::NatAdd(..))
                            )) =>
                {
                    return false;
                }
                Value::Ctor(_, _, fields) => {
                    if self.first(fields.as_ptr().cast(), fields.len()) {
                        todo.extend(fields.iter());
                    }
                }
                // Read back as `Succ x` or `add k x`, which evaluates to a
                // `Succ` constructor or forces `x`.
                Value::NatAdd(..) => return false,
                Value::Eq(ty, a, b) => todo.extend([&**ty, &**a, &**b]),
                Value::Neutral(head, spine) => {
                    match *head {
                        Head::Var(l, known, _) => {
                            if l == self.x || Some(known) != (self.known)(l) {
                                return false;
                            }
                        }
                        // Read back as itself and evaluated to the same
                        // neutral while it has no solution.
                        Head::Meta(m) if self.g.meta_solution(m).is_none() => {}
                        Head::Def(_) | Head::Meta(_) | Head::Quot(_, _) => return false,
                    }
                    self.push_spine(spine, &mut todo);
                }
                // Evaluated again to the call only while gluing.
                Value::Call(_, spine, _) => {
                    if !self.g.machine.glue.get() {
                        return false;
                    }
                    self.push_spine(spine, &mut todo);
                }
                Value::Resumption(_) => return false,
            }
        }
        true
    }

    /// Adds `spine`'s values to `todo`, unless it's been looked at.
    fn push_spine<'a>(&mut self, spine: &'a Spine, todo: &mut Vec<&'a Value>) {
        if self.first(spine.as_ptr().cast(), spine.len()) {
            for elim in spine.iter() {
                match elim {
                    Elim::App(arg, _) => todo.push(arg),
                    // A cast's ends are read back with it, on its proof.
                    Elim::J {
                        motive, base, ends, ..
                    } => {
                        todo.extend([&**motive, &**base]);
                        if let Some(ends) = ends {
                            todo.extend([&ends.ty, &ends.x, &ends.y]);
                        }
                    }
                    Elim::Proj(..) => {}
                }
            }
        }
    }

    /// Whether the shared sequence at `ptr`, of `len` elements, is new: not
    /// clean from an earlier value, and not looked at in this one.
    fn first(&mut self, ptr: *const (), len: usize) -> bool {
        len > 0 && !self.seen.contains(&ptr) && self.current.insert(ptr)
    }
}

// Read-backs that keep calls (D1293, extending D483's arguments-first
// comparison; docs/proposals/goal-readback.md §6).
//
// Four read-backs keep glued calls as calls, with `quote_as_written`: a
// case's goal (`check_case`, `check_num_case`), a type whose universe is
// wanted (`sort_of`), and every value refined on entering a branch
// (`substitute`).
//
// While a definition's body is checked the kernel evaluates with gluing on
// (`admit_group`), so `f a` is a `Value::Call` until something looks
// inside. Read back unfolded, it would be written out in full, untaken
// branches and all, only to be evaluated again (or, in `sort_of`, checked).
// Read back as the call `f a`, its arguments read back the same way, it is
// convertible to the unfolded term: evaluated again, it is the same
// definition applied to the same arguments, so it unfolds to the same value
// whenever something looks inside, and `conv` compares it by its unfolding
// whenever comparing the arguments doesn't already find two calls equal.
// So which of these terms is used changes no verdict but running out of
// resources. Each keeps even a call that steps at once, since forcing it can
// cost without bound while nothing may look at it: a closure's body is read
// back at every branch (SW-7434), and a goal `Big (tower 6 3 % 7)` multiplied
// out 3^(16^6) once on reading back and once more for each arm it was
// compared with (SW-7450). The price is that a call kept through nested cases
// is unfolded afresh, from the top, wherever a leaf looks at it.
//
// Neither is always the smaller. The unfolding can be huge (`grow 40 Leaf`),
// and so can the call: `ignore True t` with `t` a tree of 2^40 nodes sharing
// its parts is written with `t`, which its unfolding drops. Nor is either
// always the cheaper: writing a lambda out evaluates its body, so `ignore
// True (u => f30 Leaf)` can take 2^30 steps to write as a small term. So all
// four read back as written, and folded (`quote_folded`, which computes a
// call that steps at once) only where that passes the limit on a term's size
// or costs less: the two take turns with growing allowances of steps and
// big-number work (`quote_as_written_or`, SW-7455, SW-7450). Choosing by
// size and cost is sound for the reason above:
// both terms evaluate to values convertible with the one read back, so the
// goal, the type or the refined context means the same either way.
//
// Only read-backs whose term is used up here: never one put in a checked
// term (`Term::Eq`'s type, in `infer`), so checked terms and their hashes
// don't change; and not `unify_index`'s searches for free variables, since
// `konst x y` mentions `y` where its unfolding doesn't. Outside a body and a
// definition's signature (`declare_def`, SW-1779) there are no calls, and
// these read back as `quote`.

/// Whether the types of the binders after binder `i` in a telescope (data
/// parameters, or constructor fields) mention it. If not, checking doesn't
/// need its value. In binder `j`'s type, binder `i` is variable `j - 1 - i`.
pub fn later_types_mention(binders: &[(Name, Term)], i: usize) -> bool {
    binders
        .iter()
        .enumerate()
        .skip(i + 1)
        .any(|(j, (_, ty))| ty.mentions(j - 1 - i))
}

/// Infers the type of a closed term checked on its own: an expression to
/// check, evaluate or run, which enters no definition.
///
/// A `case` anywhere in it is `E-MALFORMED`. Only a definition has a case
/// tree: a `case` whose scrutinee is unknown stays stuck as its
/// definition's folded call, and one in a bare term has no call to be
/// (`value::stuck_tree`). So `n => case n …` could be checked but not read
/// back.
pub fn infer_closed(g: &Ev, term: &Term, span: Span) -> Result<(Term, Value)> {
    let mut cx = Ctx::new(g, span);
    if !case_only_in_tree(term, false) {
        return Err(malformed(
            &cx,
            "`case` may only appear in a definition's case tree, and this term isn't a definition",
        ));
    }
    infer(&mut cx, term)
}

/// Definition `def`'s type as a value under the current transparency set.
/// [`Def::ty_value`] was evaluated glued, with every opaque definition
/// hidden, so a call of one is neutral there for good; under a set that
/// holds it, the type is evaluated again, in the caller's gluing mode, so
/// that call computes (a type `Code`, with `Code` unfolded, is `Nat`).
/// Either way a call at the top of the type may be glued: a caller that
/// looks at its shape forces it first.
pub fn def_type(g: &Ev, def: &Def) -> budget::Result<Value> {
    if g.machine.transparent.is_empty() {
        Ok(def.ty_value.clone())
    } else {
        eval(g, &[], &def.ty)
    }
}

// Declarations

/// Checks the body of a definition added by [`declare_def`], which makes it
/// final, or failed if it's refused: a group of one ([`define_group`]).
/// Until then the definition has no body, so it never unfolds: recursive
/// references inside its own body stay opaque while it's being checked.
pub fn define_def(g: &mut Kernel, id: DefId, body: &Term) -> Result<()> {
    in_kernel_modes(g, |g| define_group(g, &[(id, body.clone())]))
}

/// Checks the bodies of a group of definitions, each added by
/// [`declare_def`], which may call each other
/// (docs/proposals/mutual-recursion.md §5.3). Either every member becomes
/// final, or (on any error, including running out of resources) every one
/// becomes failed and no body is installed.
///
/// - Every member must be pending, and listed once.
/// - Every member's entry arity is fixed (from its submitted body) before
///   any body is checked.
/// - A body may refer to final declarations and to members of this group,
///   and to nothing else that's pending; a signature (checked by
///   `declare_def`) only to final declarations.
/// - Every body is checked with every member opaque: none has a body until
///   all are accepted, so checking can't unfold an unchecked definition.
/// - Termination is decided for the whole group at once, from every call
///   between any two members.
pub fn define_group(g: &mut Kernel, members: &[(DefId, Term)]) -> Result<()> {
    in_kernel_modes(g, |g| install_group(g, members, false, false, admit_group))
}

/// [`define_group`], except that a refusal leaves every member as it was,
/// pending, so that the caller can give it another body. What is accepted is
/// the same.
pub fn define_group_or_leave(g: &mut Kernel, members: &[(DefId, Term)]) -> Result<()> {
    in_kernel_modes(g, |g| install_group(g, members, false, true, admit_group))
}

/// [`define_group`] with `bodies` deciding the bodies to install (`trusted`
/// when they come from a cache replay): the
/// checked ones ([`admit_group`]), or for the check cache the trusted ones
/// ([`admit_trusted_group`]). A refusal with `leave`, as of every trusted
/// group, leaves the members as they were. Everything else a final definition
/// records (its arity, group, transparency set, `lift_leaf`, `recursive`) is worked
/// out here, the same either way.
fn install_group(
    g: &mut Kernel,
    members: &[(DefId, Term)],
    trusted: bool,
    leave: bool,
    bodies: impl FnOnce(&Ev, &[(DefId, Term)]) -> Result<Vec<Term>>,
) -> Result<()> {
    let leave = leave || trusted;
    // Refused before anything changes: an empty group, or an id that isn't
    // a definition at all.
    if members.is_empty() {
        return Err(Diagnostic::error(
            "E-MALFORMED",
            "malformed core term: an empty group of definitions",
        ));
    }
    if members.iter().any(|(id, _)| id.0 >= g.env.def_count()) {
        return Err(Diagnostic::error(
            "E-MALFORMED",
            "malformed core term: reference to an unknown definition",
        ));
    }
    let ids: Rc<[DefId]> = members.iter().map(|(id, _)| *id).collect();
    // What a refusal that leaves the group puts back. Taken before anything
    // changes, so a member listed twice gets the same record twice.
    let before: Vec<_> = match leave {
        true => ids.iter().map(|id| g.env.def(*id).clone()).collect(),
        false => Vec::new(),
    };
    let put_back = |g: &mut Kernel| {
        for (id, before) in ids.iter().zip(&before) {
            let def = &mut g.env.defs_mut()[id.0];
            // The recording of what was read goes on.
            let read = def.read.get();
            *def = before.clone();
            def.read.set(read);
            // Nothing was derived from the refused body either.
            #[cfg(feature = "reference")]
            if before.state == State::Pending {
                let (key, caches) = (crate::globals::HashKey::Def(*id), &g.caches);
                assert!(
                    !caches.hashes.borrow().contains_key(&key)
                        && !caches.proofless.borrow().contains_key(&key)
                        && !(caches.reliance.borrow())
                            .contains_key(&crate::assumption::Decl::Def(*id)),
                    "internal error: something is kept of `{}`, which is pending",
                    before.name
                );
            }
        }
    };
    // From here on, a refusal leaves every member that was pending failed,
    // unless it is to leave every member as it was: a trusted group's (a
    // cache replay) caller then elaborates and checks the members itself, on
    // a kernel where the replay changed nothing.
    let fail = |g: &mut Kernel, e: Diagnostic| {
        if leave {
            put_back(g);
        } else {
            for id in ids.iter() {
                let def = &mut g.env.defs_mut()[id.0];
                if def.state == State::Pending {
                    def.state = State::Failed;
                }
            }
        }
        Err(e)
    };
    for (k, (id, _)) in members.iter().enumerate() {
        let def = g.def(*id);
        let problem = if ids[..k].contains(id) {
            Some("is listed twice in one group")
        } else if def.state != State::Pending {
            Some("has already been defined")
        } else {
            None
        };
        if let Some(problem) = problem {
            let e = malformed(
                &Ctx::new(&g.ev(), def.span),
                format!("`{}` {problem}", def.name),
            );
            return fail(g, e);
        }
    }
    // The definition-entry arities and the group, fixed before anything is
    // checked: every consumer (the termination checker's saturation rule,
    // graph dimensions and parameters, the evaluator's unfolding,
    // extraction) reads these.
    for (id, body) in members {
        let def = &mut g.env.defs_mut()[id.0];
        def.arity = body.count_lams();
        def.group = Some(ids.clone());
    }
    // Each member's transparency set, also fixed before anything is checked.
    for (id, _) in members {
        match transparency(&g.ev(), *id, &ids) {
            Ok(set) => g.env.defs_mut()[id.0].transparent = set,
            Err(e) => return fail(g, e),
        }
    }
    match bodies(&g.ev(), members) {
        Ok(bodies) => {
            for ((id, _), body) in members.iter().zip(bodies) {
                let arity = g.env.def(*id).arity;
                let tree = body.peel_lams(arity);
                let lift_leaf = arity > 0 && crate::value::has_lift_leaf(&g.ev(), tree);
                let bare_lift_leaf = arity > 0 && crate::value::has_bare_lift_leaf(tree);
                let def = &mut g.env.defs_mut()[id.0];
                def.lift_leaf = lift_leaf;
                def.bare_lift_leaf = bare_lift_leaf;
                def.recursive = def.group.as_ref().is_none_or(|group| group.len() > 1)
                    || body
                        .subterms()
                        .any(|(t, _)| matches!(t, Term::Def(d) if d == id));
                def.body = Some(Rc::new(body));
                def.state = State::Final;
            }
            // A cache replay is not re-validated: its marks were validated when
            // the entry was written (docs/proposals/check-cache-trust.md,
            // "Assertions": a replay skips the dev-only checks; SW-4811).
            #[cfg(feature = "reference")]
            if !trusted
                && let Err(e) = g
                    .machine
                    .budget
                    .uncounted(|| crate::reference::validate_marks(&g.ev(), &ids))
            {
                // Refused whole, as if admission had failed: no member
                // stays installed with marks the validator couldn't check.
                if leave {
                    put_back(g);
                    return Err(e);
                }
                for id in ids.iter() {
                    let def = &mut g.env.defs_mut()[id.0];
                    def.state = State::Failed;
                    def.body = None;
                }
                return Err(e);
            }
            #[cfg(not(feature = "reference"))]
            let _ = trusted;
            Ok(())
        }
        Err(e) => fail(g, e),
    }
}

/// Everything [`define_group`] checks once the members are known to be
/// pending: the checked bodies, in order.
fn admit_group(g: &Ev, members: &[(DefId, Term)]) -> Result<Vec<Term>> {
    let ids: Vec<DefId> = members.iter().map(|(id, _)| *id).collect();
    // Every reference in every member is checked first, so a malformed one
    // is refused before any body is type-checked.
    let mut failed = None;
    for (id, body) in members {
        let def = g.def(*id);
        let cx = Ctx::new(g, def.span);
        failed = failed.or(admissible(&cx, [&def.ty], None)?);
        failed = failed.or(admissible(&cx, [body], Some(Itself::Group(&ids)))?);
        if !case_only_in_tree(body.peel_lams(def.arity), true) {
            return Err(malformed(
                &cx,
                "`case` may only appear at the top of a definition",
            ));
        }
    }
    let mut checked = Vec::new();
    for (id, body) in members {
        let def = g.def(*id);
        let mut cx = Ctx::new(g, def.span);
        // Its body sees the opaque definitions it unfolds (`transparency`).
        let _set = g.machine.transparent.set(def.transparent.clone());
        // Checking keeps every location and lambda, so the checked body has
        // the same parameters; the termination checker refuses it if not.
        // With gluing on, so that two calls of the same definition are
        // compared by their arguments first (`value.rs`, `CallMemo`; D483):
        // a closed statement proved by a general lemma (`xs.all p = True`)
        // is then never computed. The type is glued too: `Def::ty_value`
        // was made glued (`kept_type`), and `def_type` evaluates it again,
        // glued, under a non-empty transparency set.
        //
        // Except for a body that is `Refl` alone (`byComputing`), which
        // forces both sides of the equation whatever the mode: its type is
        // evaluated again, unglued, which computes them faster than forcing
        // the glued calls would (each glued call it forces keeps a call
        // and its unfolding, about 1.5x the kernel's time on a closed
        // statement proved by computing, SW-3930). The kept value was never
        // forced, so nothing is computed twice.
        //
        // Invariant: the unglued route never decides differently from the
        // glued one: both evaluate the one checked term, so where both
        // finish they agree. Only their resources differ: computing a side
        // strictly keeps a pending frame per level of a non-tail recursion
        // (`count n` keeps one per `Succ`), where forcing it glued keeps
        // none; so where the unglued evaluation runs out of frames, the
        // type is evaluated glued instead (SW-4896), as for any other body.
        // The attempt's steps are the check's, so the fallback never raises
        // its step limit; running out of anything else is the check's
        // error, as before.
        let refl = matches!(body.strip_loc(), Term::Refl);
        let was = g.machine.glue.replace(!refl);
        let ty = if refl {
            match g
                .machine
                .budget
                .unless_out_of_frames(|| eval(g, &[], &def.ty))
            {
                Ok(Some(ty)) => Ok(ty),
                Ok(None) => {
                    g.machine.glue.set(true);
                    def_type(g, def)
                }
                Err(e) => Err(e),
            }
        } else {
            def_type(g, def)
        };
        g.machine.glue.set(true);
        let result = ty
            .map_err(Diagnostic::from)
            .and_then(|ty| check(&mut cx, body, &ty));
        g.machine.glue.set(was);
        checked.push(result?);
    }
    let group: Vec<termination::Member> = ids
        .iter()
        .zip(&checked)
        .map(|(id, body)| termination::Member { id: *id, body })
        .collect();
    termination::check_group(g, &group, crate::sct::MAX_GRAPHS)?;
    match failed {
        Some(dep) => {
            let first = g.def(ids[0]);
            Err(failed_dependency(
                &Ctx::new(g, first.span),
                &first.name,
                &dep,
            ))
        }
        None => Ok(checked),
    }
}

/// Checks a definition's type and adds it without a body.
pub fn declare_def(
    g: &mut Kernel,
    name: &Name,
    path: &Name,
    ty: &Term,
    theorem: bool,
    export: bool,
    span: Span,
) -> Result<DefId> {
    in_kernel_modes(g, |g| {
        // A type is checked with every opaque definition hidden.
        let _set = g.machine.transparent.set(Rc::default());
        let ev = g.ev();
        let mut cx = Ctx::new(&ev, span);
        if !case_only_in_tree(ty, false) {
            return Err(malformed(
                &cx,
                "`case` may only appear at the top of a definition",
            ));
        }
        // A failed reference is let through: `define_def` finds it again.
        admissible(&cx, [ty], None)?;
        // Glued, as a body is (`admit_group`, D483): binding `h: P n` then
        // keeps `P n` a call instead of unfolding it all, which for a
        // proposition that doubles at each level is exponential (SW-1779).
        // The values made here are dropped with `cx`; the type's kept
        // value is made again, glued too, by `push_def`. The checked term is rebuilt
        // from `ty`, or read back with `quote`, which unfolds calls, so it
        // is the same term either way.
        let was = g.machine.glue.replace(true);
        let checked = check_type(&mut cx, ty);
        g.machine.glue.set(was);
        let (ty, sort) = checked?;
        if theorem && sort != Sort::Prop {
            return Err(not_a_prop(&mut cx, name, &ty, span)?);
        }
        push_def(g, name, path, ty, theorem, export, span)
    })
}

/// `E-NOT-A-PROP`: `name` is a theorem whose checked type `ty` isn't a
/// proposition. Every way a theorem enters the kernel ([`declare_def`],
/// [`retype_def`], [`assume`]) refuses this, so a theorem's type is always
/// a proposition.
fn not_a_prop(cx: &mut Ctx, name: &Name, ty: &Term, span: Span) -> Result<Diagnostic> {
    let ty_value = cx.eval(ty)?;
    Ok(Diagnostic::error(
        "E-NOT-A-PROP",
        format!("`{name}` is declared as a theorem, but its type isn't a proposition"),
    )
    .with_label(
        span,
        format!(
            "`{}` is a type of data, not a proposition",
            cx.show(&ty_value)
        ),
    )
    .with_note("remove `theorem` to make it an ordinary definition"))
}

/// Settles pending theorem `id` as a **stated theorem** whose proof hasn't
/// been checked ([`Def::stated`], [`Def::unproved`]; docs/core.md "Stated
/// theorems"): final at once, with the name, path, type and proof mark
/// [`declare_def`] gave it, and no body, group or assumption label, arity 0,
/// as [`admit_trusted_stated`] makes one. For the interface pass of
/// `check --jobs` (docs/proposals/parallel-checking-stage-3.md §3, D3735),
/// which checks a theorem's statement and leaves its proof to a proof job
/// in a session that doesn't hold this one; nothing else may call it.
///
/// Refused, with nothing changed (the theorem stays pending, so the caller
/// can still check its proof):
///
/// - `E-MALFORMED` unless `id` is a definition declared as a theorem, still
///   pending (not defined, failed, an assumption or already stated), whose
///   type [`declare_def`] or [`retype_def`] checked in this session (not
///   one [`admit_trusted_def`] took from the cache), whose type is a
///   proposition by the kernel's own mark, which isn't an export, and which
///   carries none of the marks a stated theorem can't carry (an instance, a
///   `fold`, `opaque`, `tailrec` or parameter default's mark, an `unfolding`
///   list).
/// - `E-FAILED-DEPENDENCY` if its statement refers to a failed declaration,
///   which [`declare_def`] lets through for [`define_group`] to find.
///
/// To everything checked against it, it is a proved theorem: a premise
/// that relies on nothing. That holds only for the run, until its proof
/// job has passed; so a session holding one is marked
/// ([`crate::globals::Kernel::holds_unproved_theorems`]), and nothing it
/// does may be reported or saved as checked. Its full hash is an internal
/// error to ask for, since its proof isn't known; its interface hash and
/// hash without proofs are its statement's, as a proved theorem's are.
pub fn leave_stated(g: &mut Kernel, id: DefId) -> Result<()> {
    in_kernel_modes(g, |g| {
        let _set = g.machine.transparent.set(Rc::default());
        let Some(def) = g.env.get_def(DefId(id.0)) else {
            return Err(Diagnostic::error(
                "E-MALFORMED",
                "malformed core term: reference to an unknown definition",
            ));
        };
        let ev = g.ev();
        let cx = Ctx::new(&ev, def.span);
        let problem = if !def.theorem {
            Some("isn't a theorem")
        } else if def.state != State::Pending {
            Some("has already been defined")
        } else if def.trusted_type {
            Some("has a statement that wasn't checked in this session")
        } else if !def.proof {
            Some("has a type that isn't a proposition")
        } else if def.export {
            Some("is an export")
        } else if def.instance
            || def.fold
            || def.opaque
            || def.tailrec
            || def.param_default
            || !def.unfolding.is_empty()
        {
            Some("has a mark a stated theorem can't carry")
        } else {
            None
        };
        if let Some(problem) = problem {
            return Err(malformed(
                &cx,
                format!("`{}` can't be left stated: it {problem}", def.name),
            ));
        }
        if let Some(dep) = admissible(&cx, [&def.ty], None)? {
            return Err(failed_dependency(&cx, &def.name, &dep));
        }
        g.env.set_unproved(id, true);
        let def = &mut g.env.defs_mut()[id.0];
        def.stated = true;
        def.recursive = false;
        def.state = State::Final;
        Ok(())
    })
}

/// Adds a pending definition with the checked type `ty`, for
/// [`declare_def`], [`assume`] and [`admit_trusted_def`]. Its type's value
/// ([`kept_type`]) is evaluated with every opaque definition hidden (the
/// caller's transparency set) and with gluing on.
///
/// A theorem is not marked opaque: its proof is sealed by rule F, since its
/// type is a proposition ([`Def::proof`], [`crate::value::frozen`];
/// docs/core.md, "Proof irrelevance"), and none can unfold it
/// ([`transparency`] refuses one in an `unfolding` list).
fn push_def(
    g: &mut Kernel,
    name: &Name,
    path: &Name,
    ty: Term,
    theorem: bool,
    export: bool,
    span: Span,
) -> Result<DefId> {
    let ty_value = kept_type(&g.ev(), &ty)?;
    let proof = def_mark(&g.ev(), &ty_value, span)?;
    Ok(push_marked_def(
        g, name, path, ty, ty_value, proof, theorem, export, span,
    ))
}

/// [`push_def`], given the type's kept value and its proof mark.
#[allow(clippy::too_many_arguments)]
fn push_marked_def(
    g: &mut Kernel,
    name: &Name,
    path: &Name,
    ty: Term,
    ty_value: Value,
    proof: bool,
    theorem: bool,
    export: bool,
    span: Span,
) -> DefId {
    g.env.defs_mut().push(Def {
        name: name.clone(),
        path: path.clone(),
        ty,
        ty_value,
        proof,
        body: None,
        state: State::Pending,
        arity: 0,
        group: None,
        theorem,
        instance: false,
        fold: false,
        opaque: false,
        unfolding: Rc::default(),
        transparent: Rc::default(),
        lift_leaf: false,
        bare_lift_leaf: false,
        recursive: true,
        export,
        validators: Vec::new(),
        run_body: None,
        param_default: false,
        std: path.starts_with("Std."),
        tailrec: false,
        assumption: None,
        stated: false,
        unproved: false,
        trusted_type: false,
        span,
        read: Default::default(),
    });
    DefId(g.env.def_count() - 1)
}

/// Whether a definition with the checked type `ty_value` is a proof: its
/// type a proposition ([`Def::proof`]). Worked out on the checked and the
/// trusted paths alike, from the type, as the kernel computes sorts.
fn def_mark(g: &Ev, ty_value: &Value, span: Span) -> Result<bool> {
    let mut cx = Ctx::new(g, span);
    // Glued, as in [`kept_type`]: going under the parameters must not
    // compute a call in the statement, which can be long
    // (`pick True Zero = (List.replicate 160000 0).length`).
    let was = g.machine.glue.replace(true);
    let mark = prop_mark(&mut cx, ty_value);
    g.machine.glue.set(was);
    Ok(mark?.is_proof())
}

/// The value a definition keeps of its checked type `ty`
/// ([`Def::ty_value`]), evaluated with gluing on (D3680): a call in a
/// closed type, or in a first parameter's type, stays a call and is
/// computed only when something takes it apart. So a closed statement
/// proved by a general lemma is never computed, and one proved by
/// computing is computed once, by the body's check (docs/core.md, "Glued
/// calls").
fn kept_type(g: &Ev, ty: &Term) -> budget::Result<Value> {
    let was = g.machine.glue.replace(true);
    let value = eval(g, &[], ty);
    g.machine.glue.set(was);
    value
}

/// Adds an **assumption** (docs/core.md "Assumptions (open goals)";
/// docs/proposals/using-unfinished-proofs.md, option A): a constant of type
/// `ty` with no body, final at once, standing for the gap `label` names: an
/// open goal `?`, or a declaration whose statement checked but whose body
/// didn't (its stand-in, docs/proposals/tests-with-errors.md §3.3). `span`
/// is where the gap is.
///
/// It is a theorem if `theorem` (the stand-in of a theorem: it is a proof,
/// which nothing computes with, as any theorem), else a definition. A
/// theorem's type must be a proposition, as [`declare_def`] asks:
/// `E-NOT-A-PROP` otherwise.
///
/// `ty` is checked to be a type (in any universe) that refers only to final
/// declarations: a pending one is `E-MALFORMED` (so the goal of a `?` that
/// mentions its own group can't be assumed), and a failed one is
/// `E-FAILED-DEPENDENCY` here, since there's no later step to find it. A
/// `label` some assumption already has is `E-MALFORMED`. On any refusal
/// nothing is added.
///
/// The constant never unfolds, so it's a neutral head wherever it's used:
/// a premise, like `Quot.sound`, not a rule. Nothing can give it a body
/// afterwards (it isn't pending), a run body ([`set_run_body`]) or a
/// native. Which declarations rely on assumptions is read off their checked
/// terms ([`crate::assumption::relied_on`]); the kernel itself keeps no
/// record of it.
pub fn assume(
    g: &mut Kernel,
    name: &Name,
    path: &Name,
    ty: &Term,
    label: crate::globals::Assumption,
    theorem: bool,
    span: Span,
) -> Result<DefId> {
    in_kernel_modes(g, |g| {
        // A type is checked with every opaque definition hidden.
        let _set = g.machine.transparent.set(Rc::default());
        let ev = g.ev();
        let mut cx = Ctx::new(&ev, span);
        if !case_only_in_tree(ty, false) {
            return Err(malformed(
                &cx,
                "`case` may only appear at the top of a definition",
            ));
        }
        // The label and type are the assumption's identity in hashes, so
        // two with one label and type would be two constants conversion
        // tells apart with one hash. The label alone is refused: it names
        // one `?`, so a second use is a numbering slip whatever the type.
        if g.env
            .defs()
            .iter()
            .any(|d| d.assumption.as_deref() == Some(&label))
        {
            let what = match label.kind {
                crate::globals::AssumptionKind::Goal(hole) => format!("open goal {hole}"),
                crate::globals::AssumptionKind::Error => "the error".to_string(),
            };
            return Err(malformed(
                &cx,
                format!("a second assumption for {what} of `{}`", label.owner),
            ));
        }
        if let Some(dep) = admissible(&cx, [ty], None)? {
            return Err(failed_dependency(&cx, name, &dep));
        }
        // Glued, as `declare_def` checks a signature; the kept value is
        // made by `push_def`, glued too.
        let was = g.machine.glue.replace(true);
        let checked = check_type(&mut cx, ty);
        g.machine.glue.set(was);
        let (ty, sort) = checked?;
        if theorem && sort != Sort::Prop {
            return Err(not_a_prop(&mut cx, name, &ty, span)?);
        }
        let id = push_def(g, name, path, ty, theorem, false, span)?;
        let def = &mut g.env.defs_mut()[id.0];
        def.assumption = Some(Rc::new(label));
        def.recursive = false;
        def.state = State::Final;
        Ok(id)
    })
}

/// Gives pending definition `id` the type `ty` instead of the one it was
/// declared with, checking it as [`declare_def`] does. The elaborator does
/// this when a body needs its signature read another way (a bare row
/// variable total, docs/proposals/partial-stage-3.md §2.2) before anything
/// has been admitted against the old type; the body is then checked
/// against this one, as always.
pub fn retype_def(g: &mut Kernel, id: DefId, ty: &Term) -> Result<()> {
    in_kernel_modes(g, |g| {
        let _set = g.machine.transparent.set(Rc::default());
        let span = g.env.def(id).span;
        let ev = g.ev();
        let mut cx = Ctx::new(&ev, span);
        if g.env.def(id).state != State::Pending {
            return Err(malformed(
                &cx,
                "only a pending definition can be given another type",
            ));
        }
        if !case_only_in_tree(ty, false) {
            return Err(malformed(
                &cx,
                "`case` may only appear at the top of a definition",
            ));
        }
        admissible(&cx, [ty], None)?;
        // Glued, as `declare_def` checks a signature (SW-1779).
        let was = g.machine.glue.replace(true);
        let checked = check_type(&mut cx, ty);
        g.machine.glue.set(was);
        let (ty, sort) = checked?;
        let def = &g.env.def(id);
        if def.theorem && sort != Sort::Prop {
            return Err(not_a_prop(&mut cx, &def.name, &ty, span)?);
        }
        let ty_value = kept_type(&g.ev(), &ty)?;
        let proof = def_mark(&g.ev(), &ty_value, span)?;
        let def = &mut g.env.defs_mut()[id.0];
        def.ty = ty;
        def.ty_value = ty_value;
        def.proof = proof;
        Ok(())
    })
}

/// Marks pending definition `id` as an instance
/// (docs/proposals/interfaces.md §9.3): part of its hash, and nothing else.
pub fn mark_instance(g: &mut Kernel, id: DefId) {
    in_kernel_modes(g, |g| {
        let def = &mut g.env.defs_mut()[id.0];
        if def.state == State::Pending {
            def.instance = true;
        }
    })
}

/// Gives final definition `id` a body for the runtimes to run instead of its
/// own ([`Def::run_body`]): `body` must have `id`'s type and as many leading
/// lambdas as its arity, refer only to final declarations (`id` included)
/// and have `case` only in a case tree after those lambdas. It isn't
/// checked for termination, never unfolds in
/// the kernel and isn't hashed: the runtimes are untrusted (docs/core.md),
/// and a proof never depends on what they compute.
pub fn set_run_body(g: &mut Kernel, id: DefId, body: &Term) -> Result<()> {
    in_kernel_modes(g, |g| {
        run_body_shape(&g.ev(), id, body)?;
        let def = g.def(id);
        let ev = g.ev();
        let mut cx = Ctx::new(&ev, def.span);
        let _set = g.machine.transparent.set(def.transparent.clone());
        // Glued, as `admit_group` checks a body (D483): a run body is
        // checked against the same type the same way. Gluing changes when
        // something is computed, not what's accepted.
        let was = g.machine.glue.replace(true);
        let checked = def_type(&g.ev(), def)
            .map_err(Diagnostic::from)
            .and_then(|ty| check(&mut cx, body, &ty));
        g.machine.glue.set(was);
        let checked = checked?;
        g.env.defs_mut()[id.0].run_body = Some(Rc::new(checked));
        Ok(())
    })
}

/// Takes `id`'s run body away, so [`set_run_body`] can give it another: for
/// a replay that admitted an entry's without checking it and finds it isn't
/// the one the elaborator gives (SW-4841). A run body is in no hash, so
/// nothing that was proved depends on it.
pub fn clear_run_body(g: &mut Kernel, id: DefId) {
    g.env.defs_mut()[id.0].run_body = None;
}

/// What [`set_run_body`] asks of a run body before checking its type: the
/// definition is final with no run body yet, and `body` has its arity, a
/// `case` only in its case tree, and refers only to final declarations.
fn run_body_shape(g: &Ev, id: DefId, body: &Term) -> Result<()> {
    let def = g.def(id);
    let cx = Ctx::new(g, def.span);
    if def.state != State::Final {
        return Err(malformed(
            &cx,
            "a run body for a definition that isn't final",
        ));
    }
    // An assumption has nothing to run: a run body would be an unhashed
    // filling of its goal.
    if def.assumption.is_some() {
        return Err(malformed(&cx, "a run body for an open goal's assumption"));
    }
    // A stated theorem's proof isn't here, so there is nothing it could
    // stand for.
    if def.stated {
        return Err(malformed(&cx, "a run body for a stated theorem"));
    }
    if def.run_body.is_some() || body.count_lams() != def.arity {
        return Err(malformed(
            &cx,
            "a run body of the wrong arity, or a second one",
        ));
    }
    if !case_only_in_tree(body.peel_lams(def.arity), true) {
        return Err(malformed(
            &cx,
            "a run body with a `case` outside its case tree",
        ));
    }
    admissible(&cx, [body], None)?;
    Ok(())
}

/// Marks pending definition `id` as a dictionary, which stays folded until
/// it's taken apart ([`Def::fold`]): how it computes, not what it means.
pub fn mark_folded(g: &mut Kernel, id: DefId) {
    in_kernel_modes(g, |g| {
        let def = &mut g.env.defs_mut()[id.0];
        if def.state == State::Pending {
            def.fold = true;
        }
    })
}

/// Marks pending definition `id` `@[tailrec]` ([`Def::tailrec`]): the
/// elaborator checks its recursive calls, and the JavaScript backend makes a
/// loop of it. Not hashed.
pub fn mark_tailrec(g: &mut Kernel, id: DefId) {
    in_kernel_modes(g, |g| {
        let def = &mut g.env.defs_mut()[id.0];
        if def.state == State::Pending {
            def.tailrec = true;
        }
    })
}

/// Marks pending definition `id` as the helper of a parameter's default
/// value ([`Def::param_default`]): a constant one stays folded while
/// gluing, so a call that left the default out reads back as written. How
/// calls are shown, not what they mean; not hashed.
pub fn mark_param_default(g: &mut Kernel, id: DefId) {
    in_kernel_modes(g, |g| {
        let def = &mut g.env.defs_mut()[id.0];
        if def.state == State::Pending {
            def.param_default = true;
        }
    })
}

/// Marks pending definition `id` opaque to the checker ([`Def::opaque`],
/// docs/proposals/opaque-definitions.md §6.4): once final, it has a type and
/// no body while checking any declaration that doesn't unfold it. Hashed.
pub fn mark_opaque(g: &mut Kernel, id: DefId) {
    in_kernel_modes(g, |g| {
        let def = &mut g.env.defs_mut()[id.0];
        if def.state == State::Pending {
            def.opaque = true;
        }
    })
}

/// Gives pending definition `id` its `unfolding` list ([`Def::unfolding`]),
/// as written: the opaque definitions its body may unfold. Checked when its
/// group is submitted ([`define_group`]). The hash covers the members of
/// its closure the definition can reach (`hash::reachable_unfolding`).
pub fn set_unfolding(g: &mut Kernel, id: DefId, unfolding: &[DefId]) {
    in_kernel_modes(g, |g| {
        let def = &mut g.env.defs_mut()[id.0];
        if def.state == State::Pending {
            def.unfolding = unfolding.into();
        }
    })
}

/// The transparency set member `id` of group `ids` is checked under, with its
/// `unfolding` list checked first, as [`define_group`] will: for the
/// elaborator, which elaborates the body under the same set
/// (docs/proposals/opaque-definitions.md §6.4).
pub fn transparency_set(g: &Ev, id: DefId, ids: &[DefId]) -> Result<Rc<[DefId]>> {
    transparency(g, id, ids)
}

/// The transparency set member `id` of group `ids` is checked under, from its
/// `unfolding` list (docs/proposals/opaque-definitions.md §6.4, §6.11), with
/// the list checked first:
///
/// - a definition that unfolds any must itself be opaque, so it never
///   unfolds where what it unfolds is hidden (`E-UNFOLDING-TRANSPARENT`);
/// - each must be final (a member of its own group has no body yet,
///   `E-UNFOLDING-GROUP`), not a theorem, whose proof is sealed
///   (`E-UNFOLDING-THEOREM`), and opaque (`E-NOT-OPAQUE`).
///
/// The set is the least one that holds the list and, with each opaque
/// definition in it, that one's own set and its opaque group-mates that
/// aren't theorems (D1267). So no theorem is ever in a set.
/// Each definition's set is closed already, so this only follows them; it
/// ends, as it only grows within the final definitions. Sorted.
fn transparency(g: &Ev, id: DefId, ids: &[DefId]) -> Result<Rc<[DefId]>> {
    let def = g.def(id);
    let cx = Ctx::new(g, def.span);
    if !def.unfolding.is_empty() && !def.opaque && !def.theorem {
        return Err(cx
            .error(
                "E-UNFOLDING-TRANSPARENT",
                format!("`{}` unfolds other definitions, but isn't opaque", def.name),
                "a definition that always unfolds can't unfold opaque ones",
            )
            .with_note("make it opaque, or use the opaque definition's `unfold` equation"));
    }
    for &other in def.unfolding.iter() {
        let Some(unfolded) = g.env.get_def(DefId(other.0)) else {
            return Err(malformed(&cx, "reference to an unknown definition"));
        };
        if ids.contains(&other) {
            return Err(cx
                .error(
                    "E-UNFOLDING-GROUP",
                    format!(
                        "`{}` can't unfold `{}`: they are checked together, so neither has a body yet",
                        def.name, unfolded.name
                    ),
                    format!("`{}` is in the same group", unfolded.name),
                )
                .with_note("prove what needs the body in a theorem after both"));
        }
        match unfolded.state {
            State::Final => {}
            State::Failed => return Err(failed_dependency(&cx, &def.name, &unfolded.name)),
            State::Pending => {
                return Err(malformed(
                    &cx,
                    format!(
                        "`{}` unfolds `{}`, which isn't final",
                        def.name, unfolded.name
                    ),
                ));
            }
        }
        if unfolded.theorem {
            return Err(cx
                .error(
                    "E-UNFOLDING-THEOREM",
                    format!("`{}` is a theorem, so its proof can't be unfolded", unfolded.name),
                    format!("`{}` is unfolded here", unfolded.name),
                )
                .with_note(format!(
                    "a theorem's proof is sealed: use its statement, and remove `{}` from `unfolding`",
                    unfolded.name
                )));
        }
        if !unfolded.opaque {
            return Err(cx
                .error(
                    "E-NOT-OPAQUE",
                    format!("`{}` isn't opaque, so it always unfolds", unfolded.name),
                    format!("`{}` is unfolded here", unfolded.name),
                )
                .with_note(format!("remove `{}` from `unfolding`", unfolded.name)));
        }
    }
    let mut set = std::collections::BTreeSet::new();
    let mut pending: Vec<DefId> = def.unfolding.to_vec();
    while let Some(other) = pending.pop() {
        if set.insert(other) {
            let unfolded = g.def(other);
            pending.extend(unfolded.transparent.iter().copied());
            if let Some(group) = &unfolded.group {
                // A theorem group-mate stays sealed (rule F): only a call
                // of it can appear in the unfolded bodies, never its proof.
                pending.extend(
                    group
                        .iter()
                        .copied()
                        .filter(|m| g.def(*m).opaque && !g.def(*m).theorem),
                );
            }
        }
    }
    Ok(set.into_iter().collect())
}

/// Marks which parameters of pending data type `id` are `auto`
/// (docs/proposals/interfaces.md §7.5): part of its hash when any is, and
/// how its applications are printed; nothing else.
pub fn mark_auto_params(g: &mut Kernel, id: DataId, auto: Vec<bool>) {
    in_kernel_modes(g, |g| {
        let data = &mut g.env.datas_mut()[id.0];
        if data.state == State::Pending && auto.contains(&true) {
            data.auto_params = auto;
        }
    })
}

/// Marks pending data type `id` as having no record eta (D2502: interface
/// dictionaries). Hashed when set. Turning eta off only removes
/// equalities, so the kernel needn't trust why it's set.
pub fn mark_no_eta(g: &mut Kernel, id: DataId) {
    in_kernel_modes(g, |g| {
        let data = &mut g.env.datas_mut()[id.0];
        if data.state == State::Pending {
            data.no_eta = true;
        }
    })
}

// Which types have record eta (docs/proposals/record-eta.md §6.1, §7;
// D2498, D2499, D1981).
//
// Eta adds two rules (`value.rs`): a constructor is convertible with an
// unknown value `n` when each field converts with `n`'s projection (rule 1),
// and a `case` on an unknown value takes its only branch with the fields
// bound to `n`'s projections (rule 2). Both are true in the model where a
// type is the set of tuples of its fields, so they can't prove anything
// false, provided that:
//
// 1. It has one constructor and no indices: every value *is* that
//    constructor applied to its fields (with indices, an unknown value's
//    indices needn't be the ones the constructor's result has).
// 2. It's in `Type`, not `Prop`: a proof can't be taken apart into data
//    (`E-PROP-ELIM`), and proofs are irrelevant anyway.
// 3. It isn't recursive: its group is itself alone and no field's type
//    mentions it. Following projections of an unknown then ends after as
//    many steps as the type's nesting (rule 2 creates no `case`, rule 1
//    compares strictly smaller parts), so conversion still terminates; a
//    recursive type would make `n ≡ C n.1 …` unfold without end.
// 4. At least one field isn't a proof (D1981). Conversion is untyped and
//    skips proofs by position, so for a type whose fields are all proofs,
//    eta and proof irrelevance together would make any two unknowns `x`,
//    `y` equal through `x ≡ C x.1 ≡ C y.1 ≡ y` while `x ≡ y` directly says
//    "different": not transitive, the bug Lean had and Rocq rules out by
//    requiring a relevant field. With a non-proof field the chain needs
//    `x.f ≡ y.f` for two unknowns, which holds only when `x ≡ y` does. The
//    test is the one the proof masks use (`field_sorts`, `proof_field`),
//    and universes are exact, so a field in `Type` never holds a proof.
// 5. It isn't marked `no_eta` (interface dictionaries; that only removes
//    equalities).
//
// Whether it was declared as a record doesn't matter: eta is by shape
// (D2499, stage 3), so `Pair`, `Char`, `Text` and one-constructor types
// written with `|` have it too. All of it is read from the declaration, so
// the elaborator is trusted with nothing but the mark in 5. Rule 1 doesn't
// check that `n` is a value of the type: it relies on conversion's
// same-type contract (both sides of every comparison have one type;
// docs/proposals/proof-irrelevance.md §7.4), which proof irrelevance
// already needs.

/// Whether final data type `data` has record eta (see above).
pub(crate) fn qualifies_for_eta(data: &Data) -> bool {
    let [ctor] = &data.ctors[..] else {
        return false;
    };
    let me = data.group[0];
    data.state == State::Final
        && !data.no_eta
        && data.indices.is_empty()
        && data.sort != Sort::Prop
        && data.group.len() == 1
        && ctor.field_sorts.iter().any(|s| *s != Sort::Prop)
        && !ctor.fields.iter().any(|(_, ty)| {
            ty.subterms().any(|(t, _)| {
                matches!(t, Term::Data(d, _) | Term::Ctor(d, ..) | Term::Proj(d, ..) if *d == me)
            })
        })
}

/// Checks a data type's parameters and adds it with no constructors yet, so
/// its constructors can refer to it: a data group of one
/// ([`declare_data_group`]).
pub fn declare_data(
    g: &mut Kernel,
    name: Name,
    path: Name,
    params: Vec<(Name, Term)>,
    sort: Sort,
    span: Span,
) -> Result<DataId> {
    in_kernel_modes(g, |g| {
        let ids = declare_data_group(g, params, sort, vec![(name, path, span)])?;
        Ok(ids[0])
    })
}

/// Declares a group of data types whose constructors may mention each other
/// (docs/proposals/mutual-recursion.md §5.4, §7): one shared parameter
/// telescope, checked once, in one context, and one universe. The members
/// are added in order, with no constructors yet, each recording the group
/// (the immutable metadata of §7.3). The parameters may refer only to final
/// declarations: a reference to a declaration that doesn't exist yet,
/// including one a member is about to become, is refused before anything is
/// added.
pub fn declare_data_group(
    g: &mut Kernel,
    params: Vec<(Name, Term)>,
    sort: Sort,
    members: Vec<(Name, Name, Span)>,
) -> Result<Vec<DataId>> {
    in_kernel_modes(g, |g| {
        let members = members
            .into_iter()
            .map(|(name, path, span)| (name, path, span, false))
            .collect();
        declare_data_group_as(g, params, sort, members)
    })
}

/// [`declare_data_group`], saying for each member whether it's a record
/// (docs/proposals/records.md): a type with exactly one constructor, which
/// `define_data_group` checks, and which extracted JS represents without a
/// tag. The flag is fixed here and hashed; nothing in checking depends on it.
pub fn declare_data_group_as(
    g: &mut Kernel,
    params: Vec<(Name, Term)>,
    sort: Sort,
    members: Vec<(Name, Name, Span, bool)>,
) -> Result<Vec<DataId>> {
    in_kernel_modes(g, |g| {
        let members = members
            .into_iter()
            .map(|(name, path, span, record)| DataDecl {
                name,
                path,
                span,
                record,
                indices: Vec::new(),
            })
            .collect();
        declare_indexed_data_group(g, params, sort, members)
    })
}

/// A member of a data group, for [`declare_indexed_data_group`].
pub struct DataDecl {
    pub name: Name,
    /// Its full logical name (`Std.List`): hashed, since types are nominal.
    pub path: Name,
    pub span: Span,
    /// Whether it's a record (see [`declare_data_group_as`]). A record can't
    /// have indices.
    pub record: bool,
    /// Its index telescope, in the context of the group's parameters: each
    /// index's type may mention the earlier ones
    /// (docs/proposals/indexed-families.md §6.1).
    pub indices: Vec<(Name, Term)>,
}

/// [`declare_data_group_as`], with an index telescope for each member, so
/// that a member's type is `(params) -> (indices) -> sort`. Each index's
/// type is checked in the context of the parameters and the earlier
/// indices, and must fit in the group's universe, exactly as a
/// constructor's field must (§6.2, §6.6): `Ty: Type -> Type` is refused
/// (`E-UNIVERSE`), `Ty: Type -> Type 1` accepted.
pub fn declare_indexed_data_group(
    g: &mut Kernel,
    params: Vec<(Name, Term)>,
    sort: Sort,
    members: Vec<DataDecl>,
) -> Result<Vec<DataId>> {
    in_kernel_modes(g, |g| {
        let _set = g.machine.transparent.set(Rc::default());
        let Some(span) = members.first().map(|m| m.span) else {
            return Err(Diagnostic::error(
                "E-MALFORMED",
                "malformed core term: an empty group of data types",
            ));
        };
        let ev = g.ev();
        let mut cx = Ctx::new(&ev, span);
        // The members' type ends in `sort`, which must itself have a type.
        universe_above(&cx, sort)?;
        // A failed reference is let through: `define_data_group` finds it again.
        admissible(&cx, params.iter().map(|(_, ty)| ty), None)?;
        let mut checked = Vec::new();
        for (x, ty) in params {
            // As for every telescope: a `case` only at the top of a
            // definition (docs/core.md, "Terms").
            if !case_only_in_tree(&ty, false) {
                return Err(malformed(
                    &cx,
                    "`case` may only appear at the top of a definition",
                ));
            }
            let (ty, sort) = check_type(&mut cx, &ty)?;
            let value = cx.eval(&ty)?;
            cx.bind(x.clone(), value, ProofMark::of_sort(sort));
            checked.push((x, ty));
        }
        let mut member_indices = Vec::new();
        for member in &members {
            cx.span = member.span;
            if member.record && !member.indices.is_empty() {
                return Err(malformed(
                    &cx,
                    format!("`{}` is a record, so it can't have indices", member.name),
                ));
            }
            admissible(&cx, member.indices.iter().map(|(_, ty)| ty), None)?;
            let mut indices = Vec::new();
            for (x, ty) in &member.indices {
                if !case_only_in_tree(ty, false) {
                    return Err(malformed(
                        &cx,
                        "`case` may only appear at the top of a definition",
                    ));
                }
                let (ty, index_sort) = check_type(&mut cx, ty)?;
                if !index_sort.fits_in(sort) {
                    return Err(cx
                        .error(
                            "E-UNIVERSE",
                            format!("index `{x}` is too large for `{}`", member.name),
                            format!(
                                "its type is in `{}`, but `{}` is in `{}`",
                                pretty::term(&g.ev(), &[], &Term::Sort(index_sort)),
                                member.name,
                                pretty::term(&g.ev(), &[], &Term::Sort(sort))
                            ),
                        )
                        .with_note(
                            "an index's type must fit in the data type's universe, as a field's \
                         must: a type indexed by types lives one universe up",
                        ));
                }
                let value = cx.eval(&ty)?;
                let mark = prop_mark(&mut cx, &value)?;
                cx.bind(x.clone(), value, mark);
                indices.push((x.clone(), ty));
            }
            cx.unbind(indices.len());
            member_indices.push(indices);
        }
        let members = members
            .into_iter()
            .zip(member_indices)
            .map(|(member, indices)| DataDecl { indices, ..member })
            .collect();
        push_data_group(g, checked, sort, members)
    })
}

/// Adds a data group with checked parameters `params` and members with
/// checked indices, pending and with no constructors yet, for
/// [`declare_indexed_data_group`] and [`admit_trusted_data_decls`].
fn push_data_group(
    g: &mut Kernel,
    checked: Vec<(Name, Term)>,
    sort: Sort,
    members: Vec<DataDecl>,
) -> Result<Vec<DataId>> {
    // Both callers refuse an empty group first.
    let proof_params = proof_params(&g.ev(), &checked, members[0].span)?;
    let (defs_before, datas_before) = (g.env.def_count(), g.env.data_count());
    let group: Rc<[DataId]> = (0..members.len())
        .map(|i| DataId(datas_before + i))
        .collect();
    for DataDecl {
        name,
        path,
        span,
        record,
        indices,
    } in members
    {
        g.env.datas_mut().push(Data {
            name,
            path,
            params: checked.clone(),
            auto_params: Vec::new(),
            indices,
            sort,
            ctors: Vec::new(),
            record,
            validators: Vec::new(),
            group: group.clone(),
            nestable: Rc::from([]),
            proof_params: proof_params.clone(),
            no_eta: false,
            eta: false,
            defs_before,
            datas_before,
            state: State::Pending,
            span,
            read: Default::default(),
        });
    }
    Ok(group.to_vec())
}

/// Which of a data group's checked parameters are proofs (their types are
/// propositions). Running out of budget while working it out is an error:
/// guessing "none" would make the group's proof parameters differ with the
/// limit.
fn proof_params(g: &Ev, params: &[(Name, Term)], span: Span) -> Result<Rc<[bool]>> {
    let mut cx = Ctx::new(g, span);
    let mut out = Vec::with_capacity(params.len());
    for (x, ty) in params {
        let value = cx.eval(ty)?;
        let sort = sort_of(&mut cx, &value)?;
        out.push(sort == Sort::Prop);
        cx.bind(x.clone(), value, ProofMark::of_sort(sort));
    }
    Ok(out.into())
}

pub struct CtorDecl {
    pub name: Name,
    pub fields: Vec<(Name, Term, Span)>,
    /// The result's indices, in the context of the parameters and the
    /// fields: one per index of the data type (none for a type without
    /// indices).
    pub result: Vec<Term>,
    /// Which fields are implicit (`[n: T]`), for the elaborator: the kernel
    /// checks them like any other. Empty means none is.
    pub implicit: Vec<bool>,
    /// Whether the explicit fields are declared in braces (`Ctor::braced`).
    pub braced: bool,
}

/// Checks and adds the constructors of a data type added by
/// [`declare_data`], which makes it final, or failed if they're refused: a
/// data group of one ([`define_data_group`]).
pub fn define_ctors(g: &mut Kernel, d: DataId, ctors: Vec<CtorDecl>) -> Result<()> {
    in_kernel_modes(g, |g| define_data_group(g, vec![(d, ctors)]))
}

/// Checks and adds the constructors of every member of a data group added
/// by [`declare_data_group`]. Either every member becomes final, or (on any
/// error) every one becomes failed and none has constructors.
///
/// - Every member of the group must be listed, once, and be pending; nothing
///   else may be.
/// - A field may refer to final declarations and to the group's members *as
///   types*: not to their constructors, and no `case` on one (none has
///   constructors until all are accepted).
/// - Strict positivity is checked for every member in every field of every
///   member's constructors: a member can't occur to the left of an arrow,
///   even in a sibling's constructor.
pub fn define_data_group(g: &mut Kernel, members: Vec<(DataId, Vec<CtorDecl>)>) -> Result<()> {
    in_kernel_modes(g, |g| install_data_group(g, members, admit_data_group))
}

/// [`define_data_group`] with `admit` deciding the constructors to install:
/// the checked ones ([`admit_data_group`]), or for the check cache the
/// trusted ones ([`admit_trusted_data_group`]).
fn install_data_group<C>(
    g: &mut Kernel,
    members: Vec<(DataId, Vec<C>)>,
    admit: impl FnOnce(&Ev, &[DataId], Vec<(DataId, Vec<C>)>) -> Result<Vec<(DataId, Vec<Ctor>)>>,
) -> Result<()> {
    let _set = g.machine.transparent.set(Rc::default());
    // Refused before anything changes: an empty group, or an id that isn't
    // a data type at all.
    if members.is_empty() {
        return Err(Diagnostic::error(
            "E-MALFORMED",
            "malformed core term: an empty group of data types",
        ));
    }
    if members.iter().any(|(d, _)| d.0 >= g.env.data_count()) {
        return Err(Diagnostic::error(
            "E-MALFORMED",
            "malformed core term: reference to an unknown data type",
        ));
    }
    let listed: Vec<DataId> = members.iter().map(|(d, _)| *d).collect();
    // From here on, a refusal leaves failed every pending member of every
    // group a listed type belongs to.
    let fail = |g: &mut Kernel, e: Diagnostic| {
        let groups: Vec<Rc<[DataId]>> = listed.iter().map(|d| g.data(*d).group.clone()).collect();
        for d in groups.iter().flat_map(|group| group.iter()) {
            let data = &mut g.env.datas_mut()[d.0];
            if data.state == State::Pending {
                data.state = State::Failed;
            }
        }
        Err(e)
    };
    let group = g.data(listed[0]).group.clone();
    for (k, d) in listed.iter().enumerate() {
        let data = g.data(*d);
        let problem = if listed[..k].contains(d) {
            Some(format!("`{}` is listed twice in one group", data.name))
        } else if data.state != State::Pending {
            Some(format!(
                "`{}`'s constructors are already defined",
                data.name
            ))
        } else if !group.contains(d) {
            Some(format!(
                "`{}` wasn't declared in the same group as `{}`",
                data.name,
                g.data(listed[0]).name
            ))
        } else if data.record && members[k].1.len() != 1 {
            Some(format!(
                "`{}` is a record, so it has exactly one constructor",
                data.name
            ))
        } else {
            None
        };
        if let Some(problem) = problem {
            let e = malformed(&Ctx::new(&g.ev(), data.span), problem);
            return fail(g, e);
        }
    }
    if let Some(missing) = group.iter().find(|d| !listed.contains(d)) {
        let data = g.data(*missing);
        let e = malformed(
            &Ctx::new(&g.ev(), data.span),
            format!(
                "`{}` was declared in this group, but its constructors aren't given",
                data.name
            ),
        );
        return fail(g, e);
    }
    match admit(&g.ev(), &group, members) {
        Ok(ctors) => {
            // Every member at once: until now none had constructors, could
            // be matched on, or had a hash.
            for (d, ctors) in ctors {
                g.env.datas_mut()[d.0].ctors = ctors;
                g.env.datas_mut()[d.0].state = State::Final;
            }
            for d in group.iter() {
                let eta = qualifies_for_eta(g.data(*d));
                g.env.datas_mut()[d.0].eta = eta;
            }
            // Which parameters later groups may nest in, now that the
            // constructors are final.
            let nestable: Rc<[_]> = nestable_params(&g.ev(), &group).into();
            for d in group.iter() {
                g.env.datas_mut()[d.0].nestable = nestable.clone();
            }
            Ok(())
        }
        Err(e) => fail(g, e),
    }
}

/// Everything [`define_data_group`] checks once the members are known to be
/// the group's, and pending: each member's checked constructors.
fn admit_data_group(
    g: &Ev,
    group: &[DataId],
    members: Vec<(DataId, Vec<CtorDecl>)>,
) -> Result<Vec<(DataId, Vec<Ctor>)>> {
    // The members' parameters are one telescope, shared by construction.
    // `declare_indexed_data_group` let a failed reference through in it and
    // in every member's index types: nothing built on a failed declaration
    // is accepted (docs/core.md, "Admission").
    let first = g.data(group[0]);
    let mut cx = Ctx::new(g, first.span);
    let telescopes = first.params.iter().map(|(_, ty)| ty).chain(
        group
            .iter()
            .flat_map(|d| g.data(*d).indices.iter().map(|(_, ty)| ty)),
    );
    let mut failed = admissible(&cx, telescopes, None)?;
    for (x, ty) in &first.params {
        let value = cx.eval(ty)?;
        let mark = prop_mark(&mut cx, &value)?;
        cx.bind(x.clone(), value, mark);
    }
    let mut out = Vec::new();
    for (d, ctors) in members {
        let data = g.data(d);
        let mut checked = Vec::new();
        for ctor in ctors {
            let mut fields = Vec::new();
            let mut field_sorts = Vec::new();
            let mut field_erased = Vec::new();
            // Whether each field so far holds a member, directly or inside
            // another type.
            let mut holds = Vec::new();
            for (x, ty, span) in ctor.fields {
                cx.span = span;
                if !case_only_in_tree(&ty, false) {
                    return Err(malformed(
                        &cx,
                        "`case` may only appear at the top of a definition",
                    ));
                }
                // The group's types may appear in a field, but not their
                // constructors.
                let field_failed = admissible(&cx, [&ty], Some(Itself::DataGroup(group)))?;
                failed = failed.or(field_failed);
                if let Some(later) = declared_later(g, &ty, d) {
                    return Err(cx
                        .error(
                            "E-POSITIVITY",
                            format!(
                                "field `{x}` uses {later}, which was declared after `{}`",
                                data.name
                            ),
                            "declared later",
                        )
                        .with_note(
                            "something declared after a data type could mention it, hiding a \
                             negative occurrence from the positivity check",
                        ));
                }
                let (ty, sort) = check_type(&mut cx, &ty)?;
                if !sort.fits_in(data.sort) {
                    return Err(cx.error(
                        "E-UNIVERSE",
                        format!("field `{x}` is too large for `{}`", data.name),
                        format!(
                            "its type is in `{}`, but `{}` is in `{}`",
                            pretty::term(g, &[], &Term::Sort(sort)),
                            data.name,
                            pretty::term(g, &[], &Term::Sort(data.sort))
                        ),
                    ));
                }
                // No field may mention an earlier one that holds a member
                // (docs/proposals/nested-data-types.md §5.3).
                let f = fields.len();
                if let Some(e) = (0..f).find(|&e| holds[e] && ty.mentions(f - 1 - e)) {
                    let (earlier, earlier_ty): &(Name, Term) = &fields[e];
                    let found = occurs(earlier_ty, group).unwrap_or(d);
                    return Err(depends_on_recursive_error(&cx, &x, earlier, found));
                }
                if let Some((found, how)) =
                    not_positive(g, &ty, group, first.params.len(), cx.level())
                {
                    return Err(not_positive_error(&cx, &x, found, how, group));
                }
                holds.push(occurs(&ty, group).is_some());
                let value = cx.eval(&ty)?;
                field_erased.push(sort == Sort::Prop || is_type_former(g, cx.level(), &value)?);
                cx.bind(x.clone(), value, ProofMark::of_sort(sort));
                fields.push((x, ty));
                field_sorts.push(sort);
            }
            let result = check_result_indices(&mut cx, d, group, &ctor.name, ctor.result)?;
            failed = failed.or(result.1);
            let implicit = match ctor.implicit {
                flags if flags.is_empty() => vec![false; fields.len()],
                flags if flags.len() == fields.len() => flags,
                _ => {
                    return Err(malformed(
                        &cx,
                        format!(
                            "`{}` says which of its fields are implicit wrongly",
                            ctor.name
                        ),
                    ));
                }
            };
            cx.unbind(fields.len());
            checked.push(Ctor {
                name: ctor.name,
                fields,
                field_sorts,
                field_erased,
                result: result.0,
                implicit,
                braced: ctor.braced,
            });
        }
        out.push((d, checked));
    }
    match failed {
        Some(dep) => Err(failed_dependency(&cx, &first.name, &dep)),
        None => Ok(out),
    }
}

/// Checks constructor `name`'s result indices `result` against data type
/// `d`'s index telescope, in a context of the parameters and the fields
/// (docs/proposals/indexed-families.md §6.1, §6.2): one per index, each
/// against its index's type with the parameters and the earlier result
/// indices substituted. No member of the group may occur in them. Also a
/// failed declaration they refer to, if any.
fn check_result_indices(
    cx: &mut Ctx,
    d: DataId,
    group: &[DataId],
    name: &Name,
    result: Vec<Term>,
) -> Result<(Vec<Term>, Option<Name>)> {
    let g = cx.g;
    let data = g.data(d);
    if result.len() != data.indices.len() {
        return Err(malformed(
            cx,
            format!(
                "`{name}`'s result has {} index(es), but `{}` has {}",
                result.len(),
                data.name,
                data.indices.len()
            ),
        ));
    }
    let failed = admissible(cx, &result, Some(Itself::DataGroup(group)))?;
    // The parameters are the first variables in scope.
    let mut env: Vec<Value> = (0..data.params.len()).map(Value::var).collect();
    let mut out = Vec::new();
    for ((x, index_ty), r) in data.indices.iter().zip(result) {
        if !case_only_in_tree(&r, false) {
            return Err(malformed(
                cx,
                "`case` may only appear at the top of a definition",
            ));
        }
        if let Some(later) = declared_later(&g, &r, d) {
            return Err(cx.error(
                "E-POSITIVITY",
                format!(
                    "`{name}`'s result uses {later}, which was declared after `{}`",
                    data.name
                ),
                "declared later",
            ));
        }
        if let Some(found) = occurs(&r, group) {
            return Err(cx
                .error(
                    "E-POSITIVITY",
                    format!(
                        "`{}` is used in a constructor's result indices",
                        g.data(found).name
                    ),
                    format!("`{name}`'s index `{x}` mentions `{}`", g.data(found).name),
                )
                .with_note(
                    "a constructor's result indices can't mention the type being defined, or \
                     the types defined with it",
                ));
        }
        let ty = eval(&g, &env, index_ty)?;
        let r = check(cx, &r, &ty)?;
        env.push(cx.eval(&r)?);
        out.push(r);
    }
    Ok((out, failed))
}

// Trusted admission: the check cache's trust boundary.
//
// The `admit_trusted_*` functions add declarations this kernel accepted in
// an earlier run without checking them again. They are for the check cache
// only (docs/proposals/check-cache.md, "As built (stage 3)", D1660, which
// reverses D277): a cache hit hands them the terms `define_group` and
// friends gave back the first time, and the environment ends up exactly as
// if they had been checked: the same terms, flags, groups, arities,
// transparency sets and runtime metadata. Type checking, termination,
// positivity and universe checks are skipped. So whatever reaches these
// functions is trusted: the cache files, the code that reads them, and the
// completeness of the cache's key are part of the trusted base whenever a
// cached entry is loaded. `--no-cache` never calls them.
//
// What is still checked is cheap and structural: each group's members are
// pending and listed once, every reference is to a final declaration (or a
// member of the group), `case` only in a case tree, and the shapes match
// (arities, one sort and erasure flag per field, one result index per
// index). The marks (`mark_folded`, `mark_instance`, `mark_opaque`,
// `set_unfolding`, `mark_auto_params`, `mark_no_eta`) check nothing
// anyway, and are the same for both paths. Any refusal is an error the caller treats as a cache
// miss.

/// Adds a definition with type `ty` and no body, as [`declare_def`] does,
/// without checking the type: `ty` must be the type `declare_def` gave back
/// when it was checked. Never an export. The trust boundary (above).
pub fn admit_trusted_def(
    g: &mut Kernel,
    name: &Name,
    path: &Name,
    ty: &Term,
    theorem: bool,
    span: Span,
) -> Result<DefId> {
    in_kernel_modes(g, |g| {
        let _set = g.machine.transparent.set(Rc::default());
        let ev = g.ev();
        let cx = Ctx::new(&ev, span);
        if !case_only_in_tree(ty, false) {
            return Err(malformed(
                &cx,
                "`case` may only appear at the top of a definition",
            ));
        }
        if let Some(dep) = admissible(&cx, [ty], None)? {
            return Err(failed_dependency(&cx, name, &dep));
        }
        let id = push_def(g, name, path, ty.clone(), theorem, false, span)?;
        g.env.defs_mut()[id.0].trusted_type = true;
        Ok(id)
    })
}

/// Adds a **stated theorem** ([`Def::stated`], docs/core.md "Stated
/// theorems"): theorem `name` with statement `ty`, final at once, whose
/// proof isn't loaded. `ty` must be the type [`declare_def`] gave back for
/// a theorem this build's kernel then proved, in the session that wrote
/// the cache entry it comes from; nothing else may call this. The trust
/// boundary (above): it trusts no more than replaying the whole entry
/// would, and reads less of it.
///
/// The structural checks of [`admit_trusted_def`] apply, and one more: the
/// type must be a proposition by the kernel's own mark ([`def_mark`],
/// worked out from `ty` here), so nothing that computes can be stated, and
/// a wrong split of an entry can only leave out a proof. `E-MALFORMED`
/// otherwise. It gets no body, group or label, arity 0, and is never
/// pending, so nothing gives it a body, a run body, a validator or a
/// native afterwards. A session that needs the proof loads the entry whole
/// instead.
pub fn admit_trusted_stated(
    g: &mut Kernel,
    name: &Name,
    path: &Name,
    ty: &Term,
    span: Span,
) -> Result<DefId> {
    admit_stated_marked(g, name, path, ty, span, false)
}

/// Adds a **stated theorem whose proof hasn't been checked** ([`Def::stated`],
/// [`Def::unproved`]; docs/core.md "Stated theorems"), as
/// [`admit_trusted_stated`] does, and marks it as [`leave_stated`] does.
/// For `check --jobs`'s workers (docs/proposals/parallel-checking-stage-3.md
/// §3, D3735): `ty` must be the statement [`leave_stated`] settled in the
/// session that wrote the interface entry it comes from, whose proof is
/// still to be checked by a proof job elsewhere in the run. Its one caller
/// is the replay of such an entry (`Elaborator::admit_stated` in
/// `crates/elab/src/cache/mod.rs`); nothing else may call it. The trust
/// boundary (above), with the same checks as [`admit_trusted_stated`]; the
/// mark keeps the promise visible in the session that loads it
/// ([`crate::globals::Kernel::holds_unproved_theorems`]), so nothing it does
/// may be reported or saved as checked, and its full hash is an internal
/// error to ask for.
pub fn admit_trusted_unproved(
    g: &mut Kernel,
    name: &Name,
    path: &Name,
    ty: &Term,
    span: Span,
) -> Result<DefId> {
    admit_stated_marked(g, name, path, ty, span, true)
}

/// [`admit_trusted_stated`], or with `unproved` [`admit_trusted_unproved`].
fn admit_stated_marked(
    g: &mut Kernel,
    name: &Name,
    path: &Name,
    ty: &Term,
    span: Span,
    unproved: bool,
) -> Result<DefId> {
    in_kernel_modes(g, |g| {
        let _set = g.machine.transparent.set(Rc::default());
        let ev = g.ev();
        let cx = Ctx::new(&ev, span);
        if !case_only_in_tree(ty, false) {
            return Err(malformed(
                &cx,
                "`case` may only appear at the top of a definition",
            ));
        }
        if let Some(dep) = admissible(&cx, [ty], None)? {
            return Err(failed_dependency(&cx, name, &dep));
        }
        let ty_value = kept_type(&ev, ty)?;
        if !def_mark(&ev, &ty_value, span)? {
            return Err(malformed(
                &cx,
                format!("a stated theorem `{name}` whose type isn't a proposition"),
            ));
        }
        let id = push_marked_def(g, name, path, ty.clone(), ty_value, true, true, false, span);
        g.env.set_unproved(id, unproved);
        let def = &mut g.env.defs_mut()[id.0];
        def.stated = true;
        def.recursive = false;
        def.state = State::Final;
        Ok(id)
    })
}

/// Makes a group of definitions added by [`admit_trusted_def`] (or
/// [`declare_def`]) final with the given bodies, as [`define_group`] does,
/// without checking them or their termination: each body must be the one
/// `define_group` installed. The trust boundary (above). A group of more
/// than one member is recorded as recursive, which the case-tree comparison
/// skips, so a test that means to exercise that comparison must admit each
/// definition in a group of its own. A refusal leaves every member as it
/// was, a pending one pending, so the replay that tried it can have the
/// members elaborated and checked instead (SW-6416).
pub fn admit_trusted_group(g: &mut Kernel, members: &[(DefId, Term)]) -> Result<()> {
    in_kernel_modes(g, |g| {
        install_group(g, members, true, true, |g, members| {
            let ids: Vec<DefId> = members.iter().map(|(id, _)| *id).collect();
            let mut bodies = Vec::with_capacity(members.len());
            for (id, body) in members {
                let def = g.def(*id);
                let cx = Ctx::new(g, def.span);
                if let Some(dep) = admissible(&cx, [body], Some(Itself::Group(&ids)))? {
                    return Err(failed_dependency(&cx, &def.name, &dep));
                }
                if !case_only_in_tree(body.peel_lams(def.arity), true) {
                    return Err(malformed(
                        &cx,
                        "`case` may only appear at the top of a definition",
                    ));
                }
                bodies.push(body.clone());
            }
            Ok(bodies)
        })
    })
}

/// Gives final definition `id` the run body `body`, as [`set_run_body`]
/// does, without checking its type: it must be the run body `set_run_body`
/// installed. The trust boundary (above).
pub fn admit_trusted_run_body(g: &mut Kernel, id: DefId, body: &Term) -> Result<()> {
    in_kernel_modes(g, |g| {
        run_body_shape(&g.ev(), id, body)?;
        g.env.defs_mut()[id.0].run_body = Some(Rc::new(body.clone()));
        Ok(())
    })
}

/// Declares a data group, as [`declare_indexed_data_group`] does, without
/// checking its parameters' and indices' types: they must be the ones that
/// function stored. The trust boundary (above).
pub fn admit_trusted_data_decls(
    g: &mut Kernel,
    params: Vec<(Name, Term)>,
    sort: Sort,
    members: Vec<DataDecl>,
) -> Result<Vec<DataId>> {
    in_kernel_modes(g, |g| {
        let _set = g.machine.transparent.set(Rc::default());
        let Some(span) = members.first().map(|m| m.span) else {
            return Err(Diagnostic::error(
                "E-MALFORMED",
                "malformed core term: an empty group of data types",
            ));
        };
        let ev = g.ev();
        let cx = Ctx::new(&ev, span);
        universe_above(&cx, sort)?;
        let first = members[0].name.clone();
        let types = params.iter().map(|(_, ty)| ty).chain(
            members
                .iter()
                .flat_map(|m| m.indices.iter().map(|(_, ty)| ty)),
        );
        if let Some(dep) = admissible(&cx, types, None)? {
            return Err(failed_dependency(&cx, &first, &dep));
        }
        // Structural, so checked even here (docs/core.md, "Terms": `Case`).
        if !params.iter().all(|(_, ty)| case_only_in_tree(ty, false)) {
            return Err(malformed(
                &cx,
                "`case` may only appear at the top of a definition",
            ));
        }
        for member in &members {
            if member.record && !member.indices.is_empty() {
                return Err(malformed(
                    &cx,
                    format!("`{}` is a record, so it can't have indices", member.name),
                ));
            }
            if !member
                .indices
                .iter()
                .all(|(_, ty)| case_only_in_tree(ty, false))
            {
                return Err(malformed(
                    &cx,
                    "`case` may only appear at the top of a definition",
                ));
            }
        }
        push_data_group(g, params, sort, members)
    })
}

/// Gives every member of a data group added by [`admit_trusted_data_decls`]
/// (or [`declare_indexed_data_group`]) its constructors, as
/// [`define_data_group`] does, without checking them (types, universes,
/// positivity): they must be the constructors `define_data_group`
/// installed, with their field sorts and erasure. The trust boundary
/// (above). With `recompute_sorts` (an entry another build carried over)
/// each field's sort and erasure is also worked out again, one `check_type`
/// per field, and a constructor recording others is refused: those two
/// aren't hashed, so a kernel that computes them differently would
/// otherwise keep the recorded ones.
pub fn admit_trusted_data_group(
    g: &mut Kernel,
    members: Vec<(DataId, Vec<Ctor>)>,
    recompute_sorts: bool,
) -> Result<()> {
    in_kernel_modes(g, |g| {
        install_data_group(g, members, |g, group, members| {
            for (d, ctors) in &members {
                let data = g.data(*d);
                let cx = Ctx::new(g, data.span);
                for ctor in ctors {
                    let n = ctor.fields.len();
                    if ctor.field_sorts.len() != n
                        || ctor.field_erased.len() != n
                        || ctor.implicit.len() != n
                        || ctor.result.len() != data.indices.len()
                    {
                        return Err(malformed(
                            &cx,
                            format!("`{}` has the wrong shape", ctor.name),
                        ));
                    }
                    let terms = ctor.fields.iter().map(|(_, ty)| ty).chain(&ctor.result);
                    if let Some(dep) = admissible(&cx, terms, Some(Itself::DataGroup(group)))? {
                        return Err(failed_dependency(&cx, &data.name, &dep));
                    }
                    let terms = ctor.fields.iter().map(|(_, ty)| ty).chain(&ctor.result);
                    if !terms.into_iter().all(|t| case_only_in_tree(t, false)) {
                        return Err(malformed(
                            &cx,
                            "`case` may only appear at the top of a definition",
                        ));
                    }
                }
            }
            if recompute_sorts {
                recompute_field_sorts(g, group, &members)?;
            }
            Ok(members)
        })
    })
}

/// Refuses the trusted constructors `members` of the pending group `group`
/// if a field's sort or erasure isn't what [`admit_data_group`] works out
/// for it (the same `check_type` and `is_type_former` calls, in the same
/// context), without its positivity and universe checks.
fn recompute_field_sorts(g: &Ev, group: &[DataId], members: &[(DataId, Vec<Ctor>)]) -> Result<()> {
    let first = g.data(group[0]);
    let mut cx = Ctx::new(g, first.span);
    for (x, ty) in &first.params {
        let value = cx.eval(ty)?;
        let mark = prop_mark(&mut cx, &value)?;
        cx.bind(x.clone(), value, mark);
    }
    for (d, ctors) in members {
        let data = g.data(*d);
        for ctor in ctors {
            for (i, (x, ty)) in ctor.fields.iter().enumerate() {
                cx.span = data.span;
                let (ty, sort) = check_type(&mut cx, ty)?;
                let value = cx.eval(&ty)?;
                let erased = sort == Sort::Prop || is_type_former(g, cx.level(), &value)?;
                if sort != ctor.field_sorts[i] || erased != ctor.field_erased[i] {
                    return Err(malformed(
                        &cx,
                        format!(
                            "field `{x}` of `{}` has another sort or erasure than recorded",
                            ctor.name
                        ),
                    ));
                }
                cx.bind(x.clone(), value, ProofMark::of_sort(sort));
            }
            cx.unbind(ctor.fields.len());
        }
    }
    Ok(())
}

/// Marks a declaration the elaborator admitted but then found it must
/// refuse (a companion it generates for it was rejected) as failed, with no
/// body, as if admission had failed: what uses it then fails too, rather
/// than running a definition whose checking didn't finish. The hashes made of
/// it, and of what may mention it, are forgotten. Does nothing to a
/// declaration that isn't final.
///
/// The caller promises that no definition declared before `id`, outside its
/// group, was given a body that mentions it: the hash of one would stay. `id`
/// isn't a stated theorem, whose hash is recorded and not made of it.
pub fn fail_admitted(g: &mut Kernel, id: DefId) {
    let def = &mut g.env.defs_mut()[id.0];
    assert!(!def.stated, "a stated theorem was failed");
    if def.state == State::Final {
        def.state = State::Failed;
        def.body = None;
        // Of the older definitions only its group's mention it, as promised.
        let group = def.group.iter().flat_map(|members| members.iter());
        let first = group.fold(id, |first, m| if m.0 < first.0 { *m } else { first });
        let stated = |id: DefId| g.env.def(id).stated();
        g.caches.forget_hashes_from(first, stated);
        g.caches.forget_proof_positions(id);
    }
}

/// Marks every pending declaration failed. For an elaborator that gives up
/// on a declaration before submitting its body or constructors, or after a
/// refusal that left it pending ([`define_group_or_leave`]): failing is
/// always safe, and it stops later declarations tripping over a pending one.
pub fn abandon_pending(g: &mut Kernel) {
    in_kernel_modes(g, |g| {
        for def in g.env.defs_mut().iter_mut() {
            if def.state == State::Pending {
                def.state = State::Failed;
            }
        }
        for data in g.env.datas_mut().iter_mut() {
            if data.state == State::Pending {
                data.state = State::Failed;
            }
        }
    })
}

/// The declarations being admitted, which may refer to each other.
#[derive(Clone, Copy, PartialEq)]
enum Itself<'a> {
    /// The definitions of a function group, in their bodies.
    Group(&'a [DefId]),
    /// The data types of a data group, as types (not their constructors or
    /// a `case`) in their fields.
    DataGroup(&'a [DataId]),
}

/// The admission rule (docs/proposals/kernel-admission.md): everything
/// `terms` refer to must be final, apart from `itself`. A pending reference
/// is refused at once. A failed one is returned, so that the caller can
/// still check the rest (and report its own errors) before failing.
///
/// Every final declaration was admitted under this rule, so everything it
/// reaches is final too: there's no need to follow references.
fn admissible<'t>(
    cx: &Ctx,
    terms: impl IntoIterator<Item = &'t Term>,
    itself: Option<Itself>,
) -> Result<Option<Name>> {
    let g = cx.g;
    let in_group =
        |id: &DefId| matches!(itself, Some(Itself::Group(members)) if members.contains(id));
    let in_data_group =
        |d: &DataId| matches!(itself, Some(Itself::DataGroup(members)) if members.contains(d));
    let mut failed = None;
    for term in terms {
        for (t, _) in term.subterms() {
            let (state, name) = match t {
                Term::Def(id) if !in_group(id) => match g.env.get_def(DefId(id.0)) {
                    Some(def) => (def.state, &def.name),
                    None => return Err(malformed(cx, "reference to an unknown definition")),
                },
                Term::Data(d, _) if in_data_group(d) => continue,
                Term::Data(d, _) | Term::Ctor(d, _, _) | Term::Case(_, d, _) => {
                    match g.env.get_data(DataId(d.0)) {
                        Some(data) => (data.state, &data.name),
                        None => return Err(malformed(cx, "reference to an unknown data type")),
                    }
                }
                // A number case uses `Nat`. Its arms and default are walked
                // like any other subterms.
                Term::NumCase(..) => {
                    match g
                        .env
                        .builtins()
                        .nat
                        .and_then(|d| g.env.get_data(DataId(d.0)))
                    {
                        Some(data) => (data.state, &data.name),
                        None => return Err(malformed(cx, "a number case without `Nat`")),
                    }
                }
                // A compact list uses `List` and `Char`, as its expansion
                // would. (Registering them requires both to be final, so
                // this always passes; it's checked as any reference is.)
                Term::Chars(_) => match &g.env.builtins().text {
                    Some(text) => {
                        let (list, char) = (g.data(text.list), g.data(text.char));
                        if list.state != State::Final {
                            (list.state, &list.name)
                        } else {
                            (char.state, &char.name)
                        }
                    }
                    None => {
                        return Err(malformed(
                            cx,
                            "a compact list of characters, but `List` and `Char` aren't \
                             registered for it",
                        ));
                    }
                },
                _ => continue,
            };
            match state {
                State::Final => {}
                State::Pending => {
                    let message = match itself {
                        Some(Itself::Group(members)) if members.len() > 1 => format!(
                            "this refers to `{name}`, which isn't finished and isn't in this group"
                        ),
                        // A constructor of, or a match on, one of the
                        // group's own types.
                        Some(Itself::DataGroup(_))
                            if matches!(t, Term::Ctor(..) | Term::Case(..)) =>
                        {
                            format!(
                                "this uses `{name}`'s constructors, which aren't finished: a \
                                 field may use the group's types, but not their constructors"
                            )
                        }
                        _ => format!("this refers to `{name}`, which isn't finished"),
                    };
                    return Err(malformed(cx, message));
                }
                State::Failed => {
                    failed.get_or_insert_with(|| name.clone());
                }
            }
        }
    }
    Ok(failed)
}

/// `what` checked, but uses `dep`, which failed, so it fails too.
fn failed_dependency(cx: &Ctx, what: &Name, dep: &Name) -> Diagnostic {
    cx.error(
        "E-FAILED-DEPENDENCY",
        format!("`{what}` uses `{dep}`, which has errors"),
        format!("`{dep}` has errors"),
    )
    .with_note(format!(
        "`{what}` can't be accepted until the errors in `{dep}` are fixed"
    ))
}

/// A definition or data type in `term` declared after data type `d`'s group
/// (and not in it), if any: the first one, reading left to right.
fn declared_later(g: &Ev, term: &Term, d: DataId) -> Option<String> {
    let data = g.data(d);
    let later_data = |d2: DataId| {
        (d2.0 >= data.datas_before && !data.group.contains(&d2)).then(|| {
            let name = g
                .env
                .datas()
                .get(d2.0)
                .map_or("?".into(), |x| x.name.to_string());
            format!("the data type `{name}`")
        })
    };
    term.subterms().find_map(|(t, _)| match t {
        Term::Def(id) => (id.0 >= data.defs_before).then(|| {
            let name = g
                .env
                .get_def(DefId(id.0))
                .map_or("?".into(), |x| x.name.to_string());
            format!("`{name}`")
        }),
        Term::Data(d2, _) | Term::Ctor(d2, _, _) | Term::Case(_, d2, _) => later_data(*d2),
        // A compact list refers to `List` and `Char`, as its expansion would.
        Term::Chars(_) => g
            .env
            .builtins()
            .text
            .as_ref()
            .and_then(|text| later_data(text.list).or_else(|| later_data(text.char))),
        _ => None,
    })
}

/// "`a`, `b` and `c`".
fn listed(names: &[String]) -> String {
    match names.split_last() {
        Some((last, rest)) if !rest.is_empty() => format!("{} and {last}", rest.join(", ")),
        _ => names.join(""),
    }
}

/// The universe `s` lives in, or `E-UNIVERSE` if it has none: `Type
/// MAX_LEVEL` is the top universe (SW-902). Never saturates, since `Type n :
/// Type n` is as unsound as `Type : Type`.
fn universe_above(cx: &Ctx, s: Sort) -> Result<Sort> {
    s.succ().ok_or_else(|| {
        cx.error(
            "E-UNIVERSE",
            "a universe with no universe above it",
            format!(
                "`{}` has no type: the largest universe is `Type {MAX_LEVEL}`",
                pretty::term(&cx.g, &[], &Term::Sort(s))
            ),
        )
        .with_note("so `Type n` is a term only for `n` below the largest level")
    })
}

/// An error for a term no correct elaborator would produce.
#[cold]
#[inline(never)]
fn malformed(cx: &Ctx, message: impl Into<String>) -> Diagnostic {
    cx.error("E-MALFORMED", "malformed core term", message)
        .with_note("this is a bug in the compiler, not in your program")
}

/// Whether `case` appears only in case-tree positions: at the top of a
/// definition's body (`in_tree`), and at the top of each branch. Evaluation
/// relies on this.
/// It runs before the term is type-checked, so it uses a work list rather
/// than recursion: the term may nest more deeply than recursion could follow.
fn case_only_in_tree(term: &Term, in_tree: bool) -> bool {
    let mut pending = vec![(term, in_tree)];
    while let Some((term, in_tree)) = pending.pop() {
        match term {
            Term::Case(_, _, branches) => {
                if !in_tree {
                    return false;
                }
                pending.extend(
                    branches
                        .iter()
                        .filter_map(|b| Some((&**b.body.as_ref()?, true))),
                );
            }
            Term::NumCase(_, arms, default) => {
                if !in_tree {
                    return false;
                }
                pending.extend(arms.iter().map(|a| (&*a.body, true)));
                pending.push((default, true));
            }
            Term::Loc(_, t) => pending.push((t, in_tree)),
            _ => term.for_each_child(|t, _| pending.push((t, false))),
        }
    }
    true
}

/// How a member of a data group occurs in a field's type, when that isn't
/// strictly positive.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Occurrence {
    /// In the input of a function.
    Input,
    /// Applied to something other than the group's parameters.
    OtherParameters,
    /// In the indices of a member, or of another data type it's nested in
    /// (docs/proposals/indexed-families.md §6.2).
    InIndex,
    /// Inside another data type, at its parameter `param`, which isn't
    /// nestable (docs/proposals/nested-data-types.md §5.2).
    AtParameter(DataId, usize),
    /// Inside something that isn't a data type.
    Inside(Container),
}

/// What a member was found inside, when that isn't a data type
/// ([`Occurrence::Inside`]).
#[derive(Clone, Copy, PartialEq, Debug)]
enum Container {
    Def(DefId),
    Variable,
    Equality,
    Quotient,
    Other,
}

impl Container {
    fn of(term: &Term) -> Container {
        match term.spine().0.strip_loc() {
            Term::Def(id) => Container::Def(*id),
            Term::Var(_) => Container::Variable,
            Term::Eq(..) => Container::Equality,
            Term::Quot(..) => Container::Quotient,
            _ => Container::Other,
        }
    }

    fn describe(self, g: &Ev) -> String {
        match self {
            Container::Def(id) => match g.env.get_def(DefId(id.0)) {
                Some(def) => format!("`{}`, which is a definition, not a data type", def.name),
                None => "a definition, not a data type".to_string(),
            },
            Container::Variable => "a type that's a variable, not a data type".to_string(),
            Container::Equality => "an equality".to_string(),
            Container::Quotient => "a quotient".to_string(),
            Container::Other => "something that isn't a data type".to_string(),
        }
    }
}

/// Strict positivity across a data group (docs/core.md, "Data types";
/// docs/proposals/nested-data-types.md §5.2). Each member may appear in a
/// field's type only:
///
/// 1. as itself applied to the group's `params` parameters and then to
///    indices that mention no member,
/// 2. as the result of a function whose inputs mention no member, or
/// 3. inside another data type `D` (declared earlier, so final), at
///    nestable parameters of `D` only (not in its indices), where each
///    argument that mentions a member, after any leading lambdas, is allowed
///    by this same rule.
///
/// `depth` is the number of variables in scope. The member that doesn't, if
/// one doesn't (the first found), and how it occurs.
fn not_positive(
    g: &Ev,
    ty: &Term,
    group: &[DataId],
    params: usize,
    depth: usize,
) -> Option<(DataId, Occurrence)> {
    let (mut ty, mut depth) = (ty, depth);
    loop {
        let found = occurs(ty, group)?;
        match ty.strip_loc() {
            Term::Data(d2, args) if group.contains(d2) => {
                let (own, indices) = args.split_at(params.min(args.len()));
                let own_params = own.iter().enumerate().all(
                    |(j, arg)| matches!(arg.strip_loc(), Term::Var(ix) if depth - 1 - ix == j),
                );
                if !own_params {
                    return Some((*d2, Occurrence::OtherParameters));
                }
                return indices
                    .iter()
                    .find_map(|i| occurs(i, group))
                    .map(|d3| (d3, Occurrence::InIndex));
            }
            Term::Pi(_, _, dom, cod, _) => match occurs(dom, group) {
                Some(d2) => return Some((d2, Occurrence::Input)),
                None => (ty, depth) = (cod, depth + 1),
            },
            Term::Data(outer, args) => {
                return not_positive_nested(g, *outer, args, group, params, depth);
            }
            other => return Some((found, Occurrence::Inside(Container::of(other)))),
        }
    }
}

/// [`not_positive`]'s case 3: a member somewhere in `args`, the arguments
/// of `outer`, a data type outside the group.
fn not_positive_nested(
    g: &Ev,
    outer: DataId,
    args: &[Rc<Term>],
    group: &[DataId],
    params: usize,
    depth: usize,
) -> Option<(DataId, Occurrence)> {
    let data = g.data(outer);
    // `outer` was declared before the group (`declared_later`), so it's
    // final or failed. If it failed, so does this group (`admissible` saw
    // it), with that as the reason.
    if data.state != State::Final {
        return None;
    }
    for (j, arg) in args.iter().enumerate() {
        let Some(found) = occurs(arg, group) else {
            continue;
        };
        if j >= data.params.len() {
            return Some((found, Occurrence::InIndex));
        }
        if !matches!(data.nestable.get(j), Some(Ok(()))) {
            return Some((found, Occurrence::AtParameter(outer, j)));
        }
        let (body, depth) = strip_lambdas(arg, depth);
        if let Some(problem) = not_positive(g, body, group, params, depth) {
            return Some(problem);
        }
    }
    None
}

/// `term` without its leading lambdas (`x y => body` is `body`), and the
/// number of variables in scope there, given `depth` outside.
fn strip_lambdas(term: &Term, depth: usize) -> (&Term, usize) {
    let (mut term, mut depth) = (term.strip_loc(), depth);
    while let Term::Lam(_, _, body, _) = term {
        (term, depth) = (body.strip_loc(), depth + 1);
    }
    (term, depth)
}

/// Whether each of `group`'s parameters is nestable, or why not
/// (docs/proposals/nested-data-types.md §5.1): Lamiaux, Forster, Sozeau and
/// Tabareau's strictly positive uniform parameters, with one restriction of
/// ours (condition 2 below). Parameter `p` is nestable when:
///
/// 1. its type is `Type`, `Prop`, or a function type ending in one;
/// 2. no later parameter's type mentions it;
/// 3. no member's index types mention it, and no constructor's result
///    indices do;
/// 4. in every field it occurs only strictly positively ([`stored_only`]);
/// 5. no field mentions an earlier field whose type mentions it.
///
/// The group's constructors must be final. Reads the earlier groups' own
/// flags, so it's computed once per group, in declaration order.
fn nestable_params(g: &Ev, group: &[DataId]) -> Vec<std::result::Result<(), NotNestable>> {
    let n = g.data(group[0]).params.len();
    (0..n).map(|j| param_nestable(g, group, j)).collect()
}

/// [`nestable_params`] for parameter `j`.
fn param_nestable(g: &Ev, group: &[DataId], j: usize) -> std::result::Result<(), NotNestable> {
    let params = &g.data(group[0]).params;
    let n = params.len();
    if !is_arity(&params[j].1) {
        return Err(NotNestable::NotAType);
    }
    // Parameter `k`'s type is in the context of the parameters before it.
    if let Some(k) = (j + 1..n).find(|&k| params[k].1.mentions(k - 1 - j)) {
        return Err(NotNestable::LaterParameter(k));
    }
    for &data in group {
        let member = g.data(data);
        // Index `i`'s type is in the context of the parameters and the
        // indices before it.
        if let Some(index) =
            (0..member.indices.len()).find(|&i| member.indices[i].1.mentions(n + i - 1 - j))
        {
            return Err(NotNestable::IndexType { data, index });
        }
        for (ctor, c) in member.ctors.iter().enumerate() {
            // Whether each earlier field's type mentions the parameter.
            let mut uses = Vec::new();
            for (field, (_, ty)) in c.fields.iter().enumerate() {
                let refuse = |how| NotNestable::Field {
                    data,
                    ctor,
                    field,
                    how,
                };
                if let Some(earlier) = (0..field).find(|&e| uses[e] && ty.mentions(field - 1 - e)) {
                    return Err(refuse(ParamUse::DependsOn(earlier)));
                }
                let depth = n + field;
                stored_only(g, ty, group, n, depth, j).map_err(refuse)?;
                uses.push(ty.mentions(depth - 1 - j));
            }
            let depth = n + c.fields.len();
            if c.result.iter().any(|r| r.mentions(depth - 1 - j)) {
                return Err(NotNestable::ResultIndex { data, ctor });
            }
        }
    }
    Ok(())
}

/// Whether `ty` is `Type`, `Prop`, or a function type ending in one: a type
/// that can be a parameter's that a data type stores values of (or proofs
/// of, `a → Prop`).
fn is_arity(ty: &Term) -> bool {
    let mut ty = ty.strip_loc();
    while let Term::Pi(_, _, _, cod, _) = ty {
        ty = cod.strip_loc();
    }
    matches!(ty, Term::Sort(_))
}

/// Whether parameter `j` of `group` (which has `params` parameters) occurs
/// only strictly positively in the field type `ty`, with `depth` variables
/// in scope, or how it occurs otherwise: `ty`, after leading function inputs
/// that don't mention it, doesn't mention it; or is it applied to arguments
/// that don't; or is a member of the group applied to its own parameters
/// and to indices that don't mention it; or is an earlier data type with
/// it only at nestable parameters, where it occurs only strictly
/// positively (after any leading lambdas).
fn stored_only(
    g: &Ev,
    ty: &Term,
    group: &[DataId],
    params: usize,
    depth: usize,
    j: usize,
) -> std::result::Result<(), ParamUse> {
    let (mut ty, mut depth) = (ty.strip_loc(), depth);
    while ty.mentions(depth - 1 - j) {
        let Term::Pi(_, _, dom, cod, _) = ty else {
            break;
        };
        if dom.mentions(depth - 1 - j) {
            return Err(ParamUse::Input);
        }
        (ty, depth) = (cod.strip_loc(), depth + 1);
    }
    let p = depth - 1 - j;
    if !ty.mentions(p) {
        return Ok(());
    }
    let (head, args) = ty.spine();
    match head.strip_loc() {
        Term::Var(v) if *v == p => match args.iter().any(|a| a.mentions(p)) {
            true => Err(ParamUse::NotStored),
            false => Ok(()),
        },
        Term::Data(d2, dargs) if args.is_empty() && group.contains(d2) => {
            for (k, a) in dargs.iter().enumerate() {
                if k < params {
                    // The group's own positivity check made sure of this.
                    if !matches!(a.strip_loc(), Term::Var(v) if *v == depth - 1 - k) {
                        return Err(ParamUse::NotStored);
                    }
                } else if a.mentions(p) {
                    return Err(ParamUse::InIndex);
                }
            }
            Ok(())
        }
        Term::Data(outer, dargs) if args.is_empty() => {
            let data = g.data(*outer);
            for (k, a) in dargs.iter().enumerate() {
                if !a.mentions(p) {
                    continue;
                }
                if k >= data.params.len() {
                    return Err(ParamUse::InIndex);
                }
                if !matches!(data.nestable.get(k), Some(Ok(()))) {
                    return Err(ParamUse::AtParameter {
                        outer: *outer,
                        param: k,
                    });
                }
                let (body, depth) = strip_lambdas(a, depth);
                stored_only(g, body, group, params, depth, j)?;
            }
            Ok(())
        }
        _ => Err(ParamUse::NotStored),
    }
}

/// Why parameter `param` of data type `outer` isn't nestable, as the end of
/// a sentence: "`Neg`'s field `consume` takes its parameter `a` as a
/// function's input".
fn why_not_nestable(g: &Ev, outer: DataId, param: usize) -> String {
    let data = g.data(outer);
    let name = &data.name;
    let Some((p, _)) = data.params.get(param) else {
        return format!("`{name}` has no such parameter");
    };
    // How to refer to the parameter from `member`'s point of view.
    let its = |member: DataId| match member == outer {
        true => format!("its parameter `{p}`"),
        false => format!("`{name}`'s parameter `{p}`"),
    };
    let field_of = |member: DataId, ctor: usize, field: usize| {
        let m = g.data(member);
        let c = &m.ctors[ctor];
        match m.ctors.len() {
            1 => format!("`{}`'s field `{}`", m.name, c.fields[field].0),
            _ => format!(
                "`{}`'s field `{}` (of `{}`)",
                m.name, c.fields[field].0, c.name
            ),
        }
    };
    match data.nestable.get(param) {
        None | Some(Ok(())) => format!("`{name}` isn't finished"),
        Some(Err(NotNestable::NotAType)) => {
            format!("`{name}`'s parameter `{p}` isn't a type")
        }
        Some(Err(NotNestable::LaterParameter(k))) => format!(
            "the type of `{name}`'s later parameter `{}` mentions its parameter `{p}`",
            data.params[*k].0
        ),
        Some(Err(NotNestable::IndexType { data: m, index })) => format!(
            "the type of `{}`'s index `{}` mentions {}",
            g.data(*m).name,
            g.data(*m).indices[*index].0,
            its(*m)
        ),
        Some(Err(NotNestable::ResultIndex { data: m, ctor })) => format!(
            "`{}`'s constructor `{}` has {} in its result's indices",
            g.data(*m).name,
            g.data(*m).ctors[*ctor].name,
            its(*m)
        ),
        Some(Err(NotNestable::Field {
            data: m,
            ctor,
            field,
            how,
        })) => {
            let (m, ctor, field) = (*m, *ctor, *field);
            let f = field_of(m, ctor, field);
            let its = its(m);
            match how {
                ParamUse::Input => format!("{f} takes {its} as a function's input"),
                ParamUse::NotStored => {
                    format!("{f} has {its} inside something that isn't a data type")
                }
                ParamUse::InIndex => format!("{f} has {its} in a type's indices"),
                ParamUse::DependsOn(e) => format!(
                    "{f} depends on the earlier field `{}`, whose type has {its} in it",
                    g.data(m).ctors[ctor].fields[*e].0
                ),
                ParamUse::AtParameter { outer: o, param: q } => format!(
                    "{f} has {its} inside `{}`, where {}",
                    g.data(*o).name,
                    why_not_nestable(g, *o, *q)
                ),
            }
        }
    }
}

/// The error for field `x`, in which `found`, a member of `group`, occurs
/// `how`.
fn not_positive_error(
    cx: &Ctx,
    x: &Name,
    found: DataId,
    how: Occurrence,
    group: &[DataId],
) -> Diagnostic {
    let g = cx.g;
    let name = &g.data(found).name;
    let together = (group.len() > 1).then(|| {
        let names: Vec<String> = group
            .iter()
            .map(|d| format!("`{}`", g.data(*d).name))
            .collect();
        listed(&names)
    });
    let nesting = format!(
        "{} directly, as a function field's result, or inside another data type at a parameter \
         that the other type only stores, as `List` stores its elements",
        match &together {
            Some(names) => format!("the fields of {names} can hold any of them"),
            None => "a data type's fields can hold the type itself".to_string(),
        }
    );
    match how {
        Occurrence::Input => {
            let note = match &together {
                Some(names) => format!(
                    "{names} are defined together, so their constructors can't contain functions \
                     that take any of them as input; that would make it possible to prove anything"
                ),
                None => "a data type can't contain functions that take that same type as input; \
                         that would make it possible to prove anything"
                    .to_string(),
            };
            cx.error(
                "E-POSITIVITY",
                format!("`{name}` is used in a negative position"),
                format!(
                    "field `{x}` takes {} as input",
                    stitchwort_syntax::a_type(name)
                ),
            )
            .with_note(note)
        }
        Occurrence::OtherParameters => cx
            .error(
                "E-POSITIVITY",
                format!("`{name}` is used with different parameters"),
                format!("field `{x}` uses `{name}` with parameters other than its own"),
            )
            .with_note(match &together {
                Some(names) => format!(
                    "{names} are defined together, so in their fields each can only be applied to \
                     the parameters they're all declared with, as written"
                ),
                None => "in its own fields, a data type can only be applied to the parameters \
                         it's declared with, as written"
                    .to_string(),
            }),
        Occurrence::InIndex => cx
            .error(
                "E-POSITIVITY",
                format!("`{name}` is used in an index"),
                format!("field `{x}` has `{name}` among a type's indices"),
            )
            .with_note(
                "in a constructor's fields, the types being defined can't appear in the indices \
                 of any type",
            ),
        Occurrence::AtParameter(outer, param) => {
            let outer_name = &g.data(outer).name;
            let p = &g.data(outer).params[param].0;
            cx.error(
                "E-POSITIVITY",
                format!(
                    "`{name}` is used inside `{outer_name}`, and {}",
                    why_not_nestable(&g, outer, param)
                ),
                format!("field `{x}` has `{name}` inside `{outer_name}`, as its parameter `{p}`"),
            )
            .with_note(format!(
                "{nesting}: no field takes it as a function's input, has it inside something \
                 that isn't a data type (a definition, an equality) or in an index, or depends \
                 on an earlier field that has it, and no other parameter's type mentions it. \
                 `{outer_name}`'s `{p}` isn't like that, so `{name}` inside it isn't known to be \
                 safe"
            ))
        }
        Occurrence::Inside(container) => cx
            .error(
                "E-POSITIVITY",
                format!("`{name}` is used inside another type"),
                format!("field `{x}` has `{name}` inside {}", container.describe(&g)),
            )
            .with_note(format!(
                "{nesting}. Whether it's safe inside anything else would depend on how that uses \
                 it, which isn't checked"
            )),
    }
}

/// The error for field `x`, which mentions the earlier field `earlier`,
/// whose type contains `found`, a member of the group
/// (docs/proposals/nested-data-types.md §5.3).
fn depends_on_recursive_error(cx: &Ctx, x: &Name, earlier: &Name, found: DataId) -> Diagnostic {
    let name = &cx.g.data(found).name;
    cx.error(
        "E-POSITIVITY",
        format!("field `{x}` depends on `{earlier}`, whose type contains `{name}`"),
        format!("`{x}`'s type mentions `{earlier}`"),
    )
    .with_note(format!(
        "a field's type can't mention an earlier field that holds a `{name}` (or holds one \
         inside another type): `{name}` would then have to be defined together with what that \
         field's type says about it, which isn't supported"
    ))
    .with_note(
        "state it as a separate proposition about the value, or keep what it needs in an index",
    )
}

/// The first field of data type `d` (by constructor and field position) that
/// holds a member of its group inside another data type (a nested
/// occurrence, docs/proposals/nested-data-types.md), if any: `items` in
/// `Packets (items: List Packet)`.
pub fn nested_field(g: &Ev, d: DataId) -> Option<(usize, usize)> {
    let data = g.data(d);
    let group = &data.group;
    data.ctors.iter().enumerate().find_map(|(c, ctor)| {
        ctor.fields
            .iter()
            .position(|(_, ty)| {
                ty.subterms().any(|(t, _)| match t {
                    Term::Data(outer, args) if !group.contains(outer) => {
                        args.iter().any(|a| occurs(a, group).is_some())
                    }
                    _ => false,
                })
            })
            .map(|f| (c, f))
    })
}

/// The first member of `group` that `term` mentions as a type or matches on.
fn occurs(term: &Term, group: &[DataId]) -> Option<DataId> {
    term.subterms().find_map(|(t, _)| match t {
        Term::Data(d2, _) | Term::Case(_, d2, _) if group.contains(d2) => Some(*d2),
        _ => None,
    })
}

/// Checks and adds a validator for proof parameter `param` of an exported
/// definition: `decision` must have type `decidable P`, where `P` is the
/// parameter's type, in the context of the parameters before it. The
/// parameters are read as every runtime reads them
/// ([`crate::erase::def_telescope`]: through the opaque definitions the
/// definition unfolds), so `param` counts the arguments the extracted code
/// is passed, and the decision is checked under the definition's
/// transparency set, as its body is.
///
/// `decidable` must be shaped like the prelude's `Decidable`: a record with
/// one `Prop` parameter `p` whose first field is a `Bool` and whose second
/// says that `True` there proves `p`. That's what lets extracted code treat
/// the first field being `True` as "the precondition holds".
pub fn add_validator(
    g: &mut Kernel,
    id: DefId,
    param: usize,
    decidable: DataId,
    decision: &Term,
) -> Result<()> {
    in_kernel_modes(g, |g| {
        let Some(def) = g.env.get_def(DefId(id.0)) else {
            return Err(Diagnostic::error(
                "E-MALFORMED",
                "malformed core term: reference to an unknown definition",
            ));
        };
        let span = def.span;
        let tel = crate::erase::def_telescope(&g.ev(), id)?;
        let _set = g.machine.transparent.set(def.transparent.clone());
        // Glued, as `set_run_body` checks a run body against the same type
        // (`in_kernel_modes` puts the caller's mode back): gluing changes
        // when something is computed, not what's accepted.
        g.machine.glue.set(true);
        let ev = g.ev();
        let mut cx = Ctx::new(&ev, span);
        if def.state != State::Final {
            return Err(malformed(
                &cx,
                "a validator for a definition that isn't final",
            ));
        }
        // An assumption is exactly its label and type, as `assume` made it
        // and as it's hashed: nothing is added to it afterwards.
        if def.assumption.is_some() {
            return Err(malformed(&cx, "a validator for an open goal's assumption"));
        }
        if def.stated {
            return Err(malformed(&cx, "a validator for a stated theorem"));
        }
        let Some((_, prop, true)) = tel.params.get(param) else {
            return Err(malformed(
                &cx,
                "a validator for a parameter that isn't erased",
            ));
        };
        if !shaped_like_decidable(&g.ev(), decidable) || !case_only_in_tree(decision, false) {
            return Err(malformed(&cx, "a validator that isn't a decision"));
        }
        let failed = admissible(&cx, [decision], None)?;
        for (x, ty, _) in &tel.params[..param] {
            let mark = prop_mark(&mut cx, ty)?;
            cx.bind(x.clone(), ty.clone(), mark);
        }
        let expected = Value::Data(decidable, vec![prop.clone()].into());
        let decision = check(&mut cx, decision, &expected)?;
        if let Some(dep) = failed {
            return Err(failed_dependency(&cx, &def.name, &dep));
        }
        g.env.defs_mut()[id.0]
            .validators
            .push(Validator { param, decision });
        Ok(())
    })
}

/// Adds a decision procedure for proof field `field` of constructor `ctor`
/// of data type `d`, which extracted JS runs on a decoded value to establish
/// the proof the input doesn't carry (docs/proposals/records.md §11.3). It
/// must have type `Decidable P`, where `P` is the field's type, in the
/// context of the type's parameters and the constructor's earlier fields.
pub fn add_field_validator(
    g: &mut Kernel,
    d: DataId,
    ctor: usize,
    field: usize,
    decidable: DataId,
    decision: &Term,
) -> Result<()> {
    in_kernel_modes(g, |g| {
        let _set = g.machine.transparent.set(Rc::default());
        let Some(data) = g.env.get_data(DataId(d.0)) else {
            return Err(Diagnostic::error(
                "E-MALFORMED",
                "malformed core term: reference to an unknown data type",
            ));
        };
        let ev = g.ev();
        let mut cx = Ctx::new(&ev, data.span);
        if data.state != State::Final {
            return Err(malformed(
                &cx,
                "a validator for a data type that isn't final",
            ));
        }
        let Some(c) = data.ctors.get(ctor) else {
            return Err(malformed(
                &cx,
                "a validator for a constructor that doesn't exist",
            ));
        };
        if c.field_sorts.get(field) != Some(&Sort::Prop) {
            return Err(malformed(&cx, "a validator for a field that isn't a proof"));
        }
        if data
            .validators
            .iter()
            .any(|v| v.ctor == ctor && v.field == field)
        {
            return Err(malformed(&cx, "a second validator for one field"));
        }
        if !shaped_like_decidable(&g.ev(), decidable) || !case_only_in_tree(decision, false) {
            return Err(malformed(&cx, "a validator that isn't a decision"));
        }
        let failed = admissible(&cx, [decision], None)?;
        let telescope = data.params.iter().chain(&c.fields[..field]);
        for (x, ty) in telescope {
            let value = cx.eval(ty)?;
            let mark = prop_mark(&mut cx, &value)?;
            cx.bind(x.clone(), value, mark);
        }
        let prop = cx.eval(&c.fields[field].1)?;
        let expected = Value::Data(decidable, vec![prop].into());
        let decision = check(&mut cx, decision, &expected)?;
        if let Some(dep) = failed {
            return Err(failed_dependency(&cx, &data.name, &dep));
        }
        g.env.datas_mut()[d.0].validators.push(FieldValidator {
            ctor,
            field,
            decision,
        });
        Ok(())
    })
}

/// Whether `decidable` is shaped like the prelude's `Decidable`: a record
/// with one `Prop` parameter `p`, whose fields start with `holds: Bool` and
/// `sound: holds = True → p`. Its other fields don't matter here: the kernel
/// checks a validator's type, so a decision it accepts with `holds` `True`
/// has the proof of `p` behind it.
fn shaped_like_decidable(g: &Ev, decidable: DataId) -> bool {
    let Some(bool) = g.env.builtins().bool else {
        return false;
    };
    let is_bool =
        |t: &Term| matches!(t.strip_loc(), Term::Data(b, args) if *b == bool && args.is_empty());
    let is_true =
        |t: &Term| matches!(t.strip_loc(), Term::Ctor(b, 1, fs) if *b == bool && fs.is_empty());
    // `holds = True → p`, under `p` and `holds`.
    let is_sound = |t: &Term| match t.strip_loc() {
        Term::Pi(_, Icit::Explicit, dom, cod, _) => {
            matches!(cod.strip_loc(), Term::Var(2))
                && matches!(dom.strip_loc(), Term::Eq(ty, lhs, rhs)
                    if ty.as_deref().is_none_or(is_bool)
                        && matches!(lhs.strip_loc(), Term::Var(0))
                        && is_true(rhs))
        }
        _ => false,
    };
    g.env.get_data(DataId(decidable.0)).is_some_and(|d| {
        d.state == State::Final
            && d.record
            && d.params.len() == 1
            && matches!(d.params[0].1.strip_loc(), Term::Sort(Sort::Prop))
            && d.ctors.len() == 1
            && d.ctors[0].fields.len() >= 2
            && is_bool(&d.ctors[0].fields[0].1)
            && is_sound(&d.ctors[0].fields[1].1)
    })
}

/// Whether `ty` is `Type`, `Prop`, or a function type ending in one: values of
/// such types are types, which are erased at runtime.
pub fn is_type_former(g: &Ev, level: usize, ty: &Value) -> budget::Result<bool> {
    let (mut level, mut ty) = (level, ty.clone());
    loop {
        match force(g, ty)? {
            Value::Sort(_) => return Ok(true),
            Value::Pi(_, _, _, cod, _) => {
                // These are context variables, which a test evaluation
                // starts takes to be below `RESERVED_LEVELS`.
                let next = level + 1;
                if next > crate::value::RESERVED_LEVELS {
                    return Err(g.machine.budget.too_deep("type former"));
                }
                ty = cod.apply(g, Value::var(level))?;
                level = next;
            }
            _ => return Ok(false),
        }
    }
}

/// A definition's parameters, as seen through its type.
pub struct Telescope {
    /// Name, type, and whether the parameter is erased at runtime.
    pub params: Vec<(Name, Value, bool)>,
    /// The result type, with the parameters as variables.
    pub result: Value,
    /// Whether values of the result type are erased (proofs or types).
    pub result_erased: bool,
}

/// Splits an already-checked type into its parameters and result.
pub fn telescope(g: &Ev, ty: &Value, span: Span) -> Result<Telescope> {
    let mut cx = Ctx::new(g, span);
    let mut params = Vec::new();
    let mut ty = force(g, ty.clone())?;
    while let Value::Pi(x, _, dom, cod, _) = &ty {
        let erased = is_erased(&mut cx, dom)?;
        let mark = prop_mark(&mut cx, dom)?;
        let next = cod.apply(g, Value::var_marked(cx.level(), mark))?;
        cx.bind(x.clone(), (**dom).clone(), mark);
        params.push((x.clone(), (**dom).clone(), erased));
        ty = force(g, next)?;
    }
    let result_erased = is_erased(&mut cx, &ty)?;
    Ok(Telescope {
        params,
        result: ty,
        result_erased,
    })
}

/// Which of an already-checked type's parameters are proofs (their types are
/// propositions), and whether its result is one: [`telescope`]'s erasure
/// without the type formers.
///
/// Reading a checked type can fail only by running out, so the error is the
/// resource that did. Evaluation reports its own kind; a failure inside the
/// sort check (which has no typed error) is what the budget recorded, else
/// steps.
pub fn proof_telescope(g: &Ev, ty: &Value, span: Span) -> budget::Result<(Vec<bool>, bool)> {
    let ran_out = |_: Diagnostic| {
        g.machine
            .budget
            .exhausted()
            .unwrap_or(budget::ResourceError::Work)
    };
    let mut cx = Ctx::new(g, span);
    let mut params = Vec::new();
    let mut ty = force(g, ty.clone())?;
    while let Value::Pi(x, _, dom, cod, _) = &ty {
        let mark = ProofMark::of_sort(sort_of(&mut cx, dom).map_err(ran_out)?);
        params.push(mark.is_proof());
        let next = cod.apply(g, Value::var_marked(cx.level(), mark))?;
        cx.bind(x.clone(), (**dom).clone(), mark);
        ty = force(g, next)?;
    }
    let result = sort_of(&mut cx, &ty).map_err(ran_out)? == Sort::Prop;
    Ok((params, result))
}

fn is_erased(cx: &mut Ctx, ty: &Value) -> Result<bool> {
    Ok(is_type_former(&cx.g, cx.level(), ty)? || sort_of(cx, ty)? == Sort::Prop)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    thread_local! {
        /// Nodes walked to decide `let`s' `skip`s ([`let_term`]): for a
        /// fallback to [`Term::mentions`], all the nodes it could walk (it
        /// stops at the first mention, so this is an upper bound there).
        static WALKED: Cell<usize> = const { Cell::new(0) };
    }

    pub(super) fn walked(n: usize) {
        WALKED.with(|w| w.set(w.get() + n));
    }

    fn rc(t: Term) -> Rc<Term> {
        Rc::new(t)
    }

    /// Whether a function type is a proposition is read without a level of
    /// the Rust stack per function in it, whichever side of the arrow they
    /// nest on (SW-9140): 10,000 on a thread of 1 MiB. Each binder's own mark
    /// is read on the way, and none is left in the context.
    #[test]
    fn a_deep_function_type_s_mark_is_read_in_a_loop() {
        const DEPTH: usize = 10_000;
        fn arrow(dom: Value, cod: Term) -> Value {
            let cod = Closure {
                env: crate::value::Env::empty(),
                body: rc(cod),
            };
            Value::Pi(
                "_".into(),
                Icit::Explicit,
                dom.into(),
                cod,
                ProofMark::Unknown,
            )
        }
        let ran = std::thread::Builder::new()
            .stack_size(1024 * 1024)
            .spawn(|| {
                let g = crate::globals::Kernel::default();
                let ev = g.ev();
                let mut cx = Ctx::new(&ev, Span::NOWHERE);
                let types = || Term::Sort(Sort::Type(0));
                let prop = || rc(Term::Sort(Sort::Prop));
                let equation = || Term::Eq(Some(rc(types())), prop(), prop());
                for (last, mark) in [
                    (equation(), ProofMark::Proof),
                    (types(), ProofMark::NotProof),
                ] {
                    let left =
                        (0..DEPTH).fold(Value::Sort(Sort::Prop), |dom, _| arrow(dom, last.clone()));
                    assert_eq!(prop_mark(&mut cx, &left).unwrap(), mark);
                    let codomain = (0..DEPTH).fold(last.clone(), |cod, _| {
                        Term::Pi(
                            "_".into(),
                            Icit::Explicit,
                            rc(types()),
                            rc(cod),
                            ProofMark::Unknown,
                        )
                    });
                    let right = arrow(Value::Sort(Sort::Prop), codomain);
                    assert_eq!(prop_mark(&mut cx, &right).unwrap(), mark);
                    assert_eq!(cx.level(), 0);
                    std::mem::forget((left, right));
                }
            })
            .unwrap()
            .join();
        assert!(ran.is_ok());
    }

    /// `(A : Type) -> A -> A`, data: a `let` of it isn't erased.
    fn id_ty() -> Term {
        let pi =
            |x: &str, a, b| Term::Pi(x.into(), Icit::Explicit, rc(a), rc(b), ProofMark::Unknown);
        pi(
            "A",
            Term::Sort(Sort::Type(0)),
            pi("a", Term::Var(0), Term::Var(1)),
        )
    }

    fn id() -> Term {
        let lam = |x: &str, b| Term::Lam(x.into(), Icit::Explicit, rc(b), ProofMark::Unknown);
        lam("A", lam("a", Term::Var(0)))
    }

    /// `n` directly nested `let`s, some erased (a type), some whose value
    /// is the `let` before, some under a `Loc`, ending in `last`.
    fn chain(n: usize, last: Term) -> Term {
        let mut body = last;
        for k in (0..n).rev() {
            let (ty, value) = if k % 7 == 3 {
                (Term::Sort(Sort::Type(1)), Term::Sort(Sort::Type(0)))
            } else if k % 3 == 0 && k > 0 && (k - 1) % 7 != 3 {
                (id_ty(), Term::Var(0))
            } else {
                (id_ty(), id())
            };
            body = Term::Let(
                format!("x{k}").into(),
                rc(ty),
                rc(value),
                rc(body),
                false,
                ProofMark::Unknown,
            );
            if k % 5 == 0 {
                body = Term::Loc(Span::NOWHERE, rc(body));
            }
        }
        body
    }

    fn checked(term: &Term) -> Term {
        let g = Kernel::default();
        let _operation = g.machine.budget.start(budget::Limits::default());
        infer_closed(&g.ev(), term, Span::NOWHERE)
            .expect("checks")
            .0
    }

    /// `term` checked against `ty` (so through `check`'s `Let` arm, not
    /// `infer`'s): the checked term under the annotation.
    fn checked_against(term: Term, ty: Term) -> Term {
        match &checked(&Term::Ann(rc(term), rc(ty))) {
            Term::Ann(e, _) => (**e).clone(),
            other => panic!("not an annotation: {other:?}"),
        }
    }

    /// Asserts that each of the run of `let`s at the top of `term` has the
    /// `skip` its body says (erased, or a body that doesn't mention its
    /// variable), and returns how many there were and how many skipped.
    fn assert_skips(term: &Term) -> (usize, usize) {
        let mut at = term;
        let (mut lets, mut skipped) = (0, 0);
        loop {
            match at {
                Term::Loc(_, inner) => at = inner,
                Term::Let(_, ty, _, body, skip, _) => {
                    // A proposition is erased too.
                    let erased = matches!(**ty, Term::Sort(_) | Term::Eq(..));
                    assert_eq!(*skip, erased || !body.mentions(0), "let {lets}");
                    lets += 1;
                    skipped += usize::from(*skip);
                    at = body;
                }
                _ => break,
            }
        }
        (lets, skipped)
    }

    /// Each `let`'s `skip` is what its body says: erased, or a body that
    /// doesn't mention its variable.
    #[test]
    fn let_chain_skips_are_the_bodies_mentions() {
        // The last body mentions the fourth `let` from the end.
        let (lets, skipped) = assert_skips(&checked(&chain(60, Term::Var(3))));
        assert_eq!(lets, 60);
        assert!(
            0 < skipped && skipped < 60,
            "some skipped, some not: {skipped}"
        );
    }

    /// The same, for a run checked against a type (`check_form`'s `Let` arm).
    #[test]
    fn let_chain_skips_are_the_bodies_mentions_when_checked() {
        // The fourth `let` from the end is `id`: its type is the expected one.
        let (lets, skipped) = assert_skips(&checked_against(chain(60, Term::Var(3)), id_ty()));
        assert_eq!(lets, 60);
        assert!(
            0 < skipped && skipped < 60,
            "some skipped, some not: {skipped}"
        );
    }

    /// A run ending in `let f := id; let h : f = f := refl; id`: `f` is
    /// mentioned only by the type of the `let` after it, so its `skip` takes
    /// the types' mentions into account, in both modes.
    #[test]
    fn let_chain_skips_count_mentions_in_types() {
        let tail = |last: Term| {
            let let_ = |x: &str, ty, value, body| {
                Term::Let(
                    x.into(),
                    rc(ty),
                    rc(value),
                    rc(body),
                    false,
                    ProofMark::Unknown,
                )
            };
            let same = Term::Eq(Some(rc(id_ty())), rc(Term::Var(0)), rc(Term::Var(0)));
            let_("f", id_ty(), id(), let_("h", same, Term::Refl, last))
        };
        let last = || Term::Ann(rc(id()), rc(id_ty()));
        let from = |term: Term, lets: usize| {
            let mut at = &term;
            let mut seen = 0;
            loop {
                match at {
                    Term::Loc(_, inner) => at = inner,
                    Term::Let(_, _, _, body, skip, _) => {
                        if seen == lets {
                            return *skip;
                        }
                        seen += 1;
                        at = body;
                    }
                    other => panic!("not a let: {other:?}"),
                }
            }
        };
        for term in [
            checked(&chain(10, tail(last()))),
            checked_against(chain(10, tail(last())), id_ty()),
        ] {
            let (lets, _) = assert_skips(&term);
            assert_eq!(lets, 12);
            assert!(!from(term, 10), "`f` is mentioned by `h`'s type");
        }
    }

    /// A run of `n` nested `let`s, none of whose variables the rest of the
    /// run mentions, is decided in walks linear in `n`: asking each body
    /// whether it mentions its variable walked the rest of the run each
    /// time, about `n²/2` lets' worth (SW-7113).
    #[test]
    fn let_chain_skips_walk_linearly() {
        let n = 400;
        let term = chain(n, Term::Ann(rc(id()), rc(id_ty())));
        WALKED.with(|w| w.set(0));
        checked(&term);
        let walked = WALKED.with(Cell::get);
        // Each `let` is about 10 nodes; quadratic would be about 800,000.
        assert!(walked < 20 * n, "walked {walked} nodes for {n} lets");
    }

    /// The same when the run is checked, where a `let` that fails to hand
    /// its set to the one around it silently goes back to quadratic.
    #[test]
    fn let_chain_skips_walk_linearly_when_checked() {
        let n = 400;
        let ty = id_ty();
        let term = chain(n, Term::Ann(rc(id()), rc(ty.clone())));
        WALKED.with(|w| w.set(0));
        checked_against(term, ty);
        let walked = WALKED.with(Cell::get);
        assert!(walked < 20 * n, "walked {walked} nodes for {n} lets");
    }
}

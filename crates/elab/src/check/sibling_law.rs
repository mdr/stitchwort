//! The note for an argument that doesn't fit the law it is given to, but fits
//! another law of the same family, one in the same namespace that proves the
//! same kind of thing (SW-8749).
//!
//! The library has such families where one fact is needed for programs with
//! different abilities: `Sql.StepsCalling.noCalls` takes a proof about a part
//! that reads the clock, `Sql.StepsCalling.noCallsOrClock` one about a part that
//! doesn't. The abilities aren't printed in the types that differ, so the
//! mismatch alone doesn't say which law to take. The family is read from the
//! laws' statements, and a law is named only once it has been checked in place
//! of the one written.
//!
//! And for a proof of the right kind about another program (`Sql.keeps` of
//! `Sql.outcomeAt`, where one of `Sql.outcomeCalling` is wanted), the law that
//! carries it over, `Sql.keepsAtWithCalls`: one with one argument, in the
//! namespace of what is to be proved (SW-8790).
//!
//! And for a call whose arguments all fit and whose conclusion is about another
//! program (`Sql.keepsThenCalling` for a handler that reads no clock), the law
//! of the family that proves what is wanted from the same arguments,
//! `Sql.keepsThenCallingNoClock` (SW-8794).
//!
//! Each law is tried within steps of its own, so that whether one is named
//! doesn't depend on what the laws before it took, or on what was checked, and
//! is remembered, from earlier in the file. A family may have hundreds of laws
//! (`Nat`'s has), so only a few are tried: those whose conclusion is nearest to
//! what is to be proved ([`far_from`]). A law in a library file that nothing in
//! the program has loaded isn't found: its statement isn't known.
//!
//! None of these where the type expected is one that another branch of the same
//! `match` or `if` gave it ([`super::made_up`]): nobody asked for that type, so
//! a law that proves it may lead away from the mistake.

use std::cell::OnceCell;
use std::cmp::Reverse;

use stitchwort_core::{DefId, Limits};

use super::*;

/// The most evaluation steps that trying one law may take.
const STEPS: u64 = 3_000_000;

/// No further law is tried once the search for one note has taken this many
/// steps.
const STEPS_IN_ALL: u64 = 24_000_000;

/// The most laws tried with one proof, or with the arguments of the law
/// written: the nearest.
const TRIED: usize = 8;

/// `e`, the error of `expr` against `expected`, with a note if `expr` is a
/// law given one argument, `e` is about that argument, and another law of its
/// family proves `expected` from it, or from the one argument it is itself a
/// law of (`steps`, for `Sql.Steps.withClock steps`). Or, where `e` is about the
/// whole of `expr`, if such a law proves `expected` from `expr`, or another law
/// of the family does from the arguments of `expr`.
pub(super) fn with_sibling_law(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    e: Diagnostic,
) -> Diagnostic {
    let (head, args) = spine(expr);
    let Expr::Var(law) = head else {
        return e;
    };
    let argument = match args.as_slice() {
        [Arg::Explicit(argument)] if e.primary_span() == Some(argument.span()) => Some(*argument),
        _ if e.primary_span() == Some(expr.span()) => None,
        _ => return e,
    };
    if e.kind != Kind::Other
        || e.has_method_note()
        || cx.e.only_tested()
        || cx.e.decl.known_arms.failure_undone()
        || super::made_up::is(cx, expected)
    {
        return e;
    }
    let until = cx.e.kernel.machine.budget.steps_so_far() + STEPS_IN_ALL;
    let mut search = Search {
        cx,
        expected,
        wanted: OnceCell::new(),
        until,
    };
    let note = match argument {
        Some(argument) => search.fitting(law, argument),
        None => search.of_the_whole(law, expr),
    };
    match note {
        Some(note) => e.with_checked_method_note(note),
        None => e,
    }
}

/// The search for one note.
struct Search<'c, 'e> {
    cx: &'c mut Ctx<'e>,
    /// What is to be proved.
    expected: &'c Value,
    /// It read back ([`Search::wanted`]).
    wanted: OnceCell<Option<Term>>,
    /// Where [`STEPS_IN_ALL`] ends, by the budget's count of all steps.
    until: u64,
}

impl Search<'_, '_> {
    /// What `f` finds within [`STEPS`] of its own, everything it did undone;
    /// `None` if it fails or runs out, which says nothing of the next.
    fn tried<T>(&mut self, f: impl FnOnce(&mut Ctx) -> Result<T>) -> Option<T> {
        let cx = &mut *self.cx;
        let elaborator = cx.e;
        let budget = &elaborator.kernel.machine.budget;
        if budget.steps_so_far() >= self.until {
            return None;
        }
        let limits = Limits {
            work: STEPS,
            ..crate::assume::side_limits()
        };
        let snapshot = crate::undo::Snapshot::take(cx);
        let left = crate::undo::LeftForRetries::note(cx);
        // Nothing a try prints is shown, so what it mentions blames nothing.
        let mentioned = elaborator.decl.failed_mentioned.get();
        let stuck = elaborator.decl.stuck_on_goal.borrow().clone();
        let found = crate::known_arms::uncounted(cx, |cx| {
            only_tested(cx, |cx| budget.aside(limits, || f(cx)))
        });
        snapshot.restore(cx);
        left.put_back(cx);
        elaborator.decl.failed_mentioned.set(mentioned);
        elaborator.decl.stuck_on_goal.replace(stuck);
        crate::undo::recovered(cx);
        found.ok()
    }

    /// Whether `call` proves what is to be proved.
    fn proves(&mut self, call: &Expr) -> bool {
        let expected = self.expected;
        self.tried(|cx| check(cx, call, expected)).is_some()
    }

    /// Whether `law given` proves what is to be proved.
    fn fits(&mut self, law: &str, given: &Expr) -> bool {
        let name = AstName {
            text: law.to_string(),
            span: given.span(),
        };
        self.proves(&Expr::App(
            Box::new(Expr::Var(name)),
            Box::new(given.clone()),
        ))
    }

    /// What the proof `given` proves a call of.
    fn proof_of(&mut self, given: &Expr) -> Option<DefId> {
        self.tried(|cx| {
            let (term, ty) = infer(cx, given)?;
            let (_, ty) = insert(cx, term, ty)?;
            Ok(called(&ty))
        })
        .flatten()
    }

    /// The note for a law that proves what is to be proved, from the arguments of
    /// `law`, the head of `expr`, or from `expr` itself. The nearest are tried
    /// first, whichever they are, since one that doesn't fit may take all of
    /// [`STEPS`] to say so.
    fn of_the_whole(&mut self, law: &AstName, expr: &Expr) -> Option<String> {
        let mut laws = self.same_shape(law);
        laws.extend(self.carrying(expr));
        for (how, sibling) in self.nearest(laws) {
            match how {
                Use::Instead => {
                    let mut call = expr.clone();
                    rename_head(&mut call, &sibling);
                    if self.proves(&call) {
                        return Some(format!(
                            "`{sibling}` is the law that fits here: write it in place of `{}`, \
                             with the same arguments",
                            law.text
                        ));
                    }
                }
                Use::Carrying => {
                    if self.fits(&sibling, expr) {
                        return Some(format!(
                            "this proves it of another program, and `{sibling}` carries it over: \
                             write `{sibling} {}`",
                            shown(expr)
                        ));
                    }
                }
            }
        }
        None
    }

    /// The laws that take a proof of what `given` proves, in the namespace of the
    /// proposition that is to be proved.
    fn carrying(&mut self, given: &Expr) -> Vec<Law> {
        let Some(proves) = called(self.expected) else {
            return Vec::new();
        };
        let key = self.cx.e.def_key(proves);
        let Some((family, _)) = key.rsplit_once('.') else {
            return Vec::new();
        };
        let laws = self.siblings(family, None, proves);
        if laws.is_empty() {
            return Vec::new();
        }
        match self.proof_of(given) {
            Some(says) => taking(&laws, says),
            None => Vec::new(),
        }
    }

    /// The note for another law of `law`'s family that takes the one argument of
    /// `law`, `argument`, or the one argument that itself is a law of.
    fn fitting(&mut self, law: &AstName, argument: &Expr) -> Option<String> {
        let (id, key) = theorem_named(self.cx, law)?;
        let (family, _) = key.rsplit_once('.')?;
        let (_, proves) = one_argument(self.cx.g().def(id).ty())?;
        let siblings = self.siblings(family, Some(id), proves);
        if siblings.is_empty() {
            return None;
        }
        let (outer, inner) = spine(argument);
        let within = match inner.as_slice() {
            [Arg::Explicit(inner)] => Some(*inner),
            _ => None,
        };
        for given in [Some(argument), within].into_iter().flatten() {
            let Some(says) = self.proof_of(given) else {
                continue;
            };
            for (_, sibling) in self.nearest(taking(&siblings, says)) {
                if !self.fits(&sibling, given) {
                    continue;
                }
                let instead = match (std::ptr::eq(given, argument), outer) {
                    (false, Expr::Var(outer)) => format!(", without `{}`", outer.text),
                    _ => String::new(),
                };
                return Some(format!(
                    "`{sibling}` is the law that fits here: write `{sibling} {}`{instead}",
                    shown(given)
                ));
            }
        }
        None
    }

    /// The laws beside `law` that take arguments of the same kinds and prove
    /// the same kind of thing, if that is what is to be proved.
    fn same_shape(&self, law: &AstName) -> Vec<Law> {
        let Some((id, key)) = theorem_named(self.cx, law) else {
            return Vec::new();
        };
        let (Some((family, _)), Some(shape)) =
            (key.rsplit_once('.'), shape(self.cx.g().def(id).ty()))
        else {
            return Vec::new();
        };
        if shape.0.is_empty() || called(self.expected) != Some(shape.1) {
            return Vec::new();
        }
        let same = |statement: &Term| (self::shape(statement)? == shape).then_some(());
        let laws = self.laws_in(family, Some(id), Use::Instead, same);
        (self.not_ruled_out(laws).into_iter())
            .map(|(law, ())| law)
            .collect()
    }

    /// The laws other than `law` directly in the namespace `family` with one
    /// explicit argument, whose type is a call of some definition, that prove a
    /// call of `proves`; each with that definition. Asked before what a proof
    /// says ([`Self::proof_of`]), which elaborates it again: most families have
    /// no such law.
    fn siblings(&self, family: &str, law: Option<DefId>, proves: DefId) -> Vec<(Law, DefId)> {
        let takes = |statement: &Term| {
            one_argument(statement).and_then(|(takes, says)| (says == proves).then_some(takes))
        };
        self.not_ruled_out(self.laws_in(family, law, Use::Carrying, takes))
    }

    /// The laws other than `law` directly in the namespace `family` whose
    /// statement `wanted` finds something in, each with that and to be used as
    /// `how`.
    fn laws_in<T>(
        &self,
        family: &str,
        law: Option<DefId>,
        how: Use,
        wanted: impl Fn(&Term) -> Option<T>,
    ) -> Vec<(Law, T)> {
        let cx = &*self.cx;
        crate::reads::for_diagnostic(|| {
            let prefix = format!("{family}.");
            (cx.e.scope.keys())
                .filter_map(|key| {
                    let member = key.strip_prefix(&prefix)?;
                    if member.contains(['.', '%']) {
                        return None;
                    }
                    let Some((Global::Def(id), _)) = cx.e.scope.get(key) else {
                        return None;
                    };
                    let paused = cx.e.kernel.env.pause_reads();
                    let found = (Some(id) != law && cx.g().def(id).theorem())
                        .then(|| wanted(cx.g().def(id).ty()))
                        .flatten()
                        .filter(|_| crate::auto::visible(cx.e, id));
                    cx.e.kernel.env.resume_reads(paused);
                    found.map(|found| ((how, key.to_string(), id), found))
                })
                .collect()
        })
    }

    /// What is to be proved, read back.
    fn wanted(&self) -> Option<&Term> {
        let cx = &*self.cx;
        // Aside, or its steps come off those of a `cases` around it, and which of
        // the declaration's errors is reported hangs on them.
        let read = || {
            let budget = &cx.e.kernel.machine.budget;
            crate::known_arms::uncounted_note(cx.e, || {
                budget.aside(crate::assume::side_limits(), || {
                    cx.quote_shown_for_note(self.expected)
                })
            })
        };
        self.wanted.get_or_init(read).as_ref()
    }

    /// `laws` without those whose conclusion can't be what is to be proved
    /// ([`ruled_out`]): trying one may take all of [`STEPS`] to say so.
    fn not_ruled_out<T>(&self, mut laws: Vec<(Law, T)>) -> Vec<(Law, T)> {
        if laws.is_empty() {
            return laws;
        }
        let Some(wanted) = self.wanted() else {
            return laws;
        };
        let cx = &*self.cx;
        crate::reads::for_diagnostic(|| {
            let paused = cx.e.kernel.env.pause_reads();
            let g = cx.g();
            laws.retain(|((_, _, id), _)| !ruled_out(&g, g.def(*id).ty(), wanted));
            cx.e.kernel.env.resume_reads(paused);
        });
        laws
    }

    /// The [`TRIED`] of `laws` whose conclusions are nearest to what is to be
    /// proved, nearest first and then by name, as they are written here.
    fn nearest(&self, laws: Vec<Law>) -> Vec<(Use, String)> {
        let cx = &*self.cx;
        // Read back only where there is an order to find.
        let wanted = match laws.len() {
            0 | 1 => None,
            _ => self.wanted(),
        };
        crate::reads::for_diagnostic(|| {
            let mut laws: Vec<(Far, Use, String)> = (laws.into_iter())
                .map(|(how, key, id)| {
                    let paused = cx.e.kernel.env.pause_reads();
                    let far = wanted
                        .map(|wanted| far_from(cx.g().def(id).ty(), wanted))
                        .unwrap_or_default();
                    cx.e.kernel.env.resume_reads(paused);
                    (far, how, key)
                })
                .collect();
            laws.sort();
            (laws.into_iter().take(TRIED))
                .map(|(_, how, key)| (how, cx.e.shortest_written(&key)))
                .collect()
        })
    }
}

/// A law to try: how it is used, its key and its definition.
type Law = (Use, String, DefId);

/// Those of `laws` that take a proof of a call of `says`.
fn taking(laws: &[(Law, DefId)], says: DefId) -> Vec<Law> {
    (laws.iter())
        .filter(|(_, takes)| *takes == says)
        .map(|(law, _)| law.clone())
        .collect()
}

/// How a law is used in place of an expression that doesn't fit.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Use {
    /// In place of the expression's own law, with the same arguments.
    Instead,
    /// With the whole expression as its argument.
    Carrying,
}

/// Whether what the law of `statement` proves can't be `wanted`, whatever its
/// parameters are: both are calls of one definition, and where its body has a
/// parameter as a type that stands in every case ([`fixed_parameters`]), one
/// gives a data type and the other a different one. `Parse.Follows` of a
/// `List` isn't `Parse.Follows` of a `Pair`, since it says something of every
/// `value: a`. The two calls alone wouldn't show it: a definition needn't use
/// its parameters.
fn ruled_out(g: &Ev, statement: &Term, wanted: &Term) -> bool {
    let mut proves = statement.strip_loc();
    while let Term::Pi(_, _, _, cod, _) = proves {
        proves = cod.strip_loc();
    }
    let ((head, args), (wanted_head, wanted_args)) = (proves.spine(), wanted.spine());
    let (Term::Def(id), Term::Def(wanted_id)) = (head, wanted_head) else {
        return false;
    };
    let arity = g.def(*id).arity();
    if id != wanted_id || args.len() < arity || wanted_args.len() < arity {
        return false;
    }
    let Some(body) = stitchwort_core::value::body_seen(g, *id) else {
        return false;
    };
    (fixed_parameters(body.peel_lams(arity), arity).into_iter())
        .any(|p| other_data(args[p], wanted_args[p]))
}

/// The parameters, of `arity`, that are parts of `body` whatever they are and
/// whatever its variables stand for: reached through functions' types, data
/// types' arguments and equations alone, which are equal only if their parts
/// are.
fn fixed_parameters(body: &Term, arity: usize) -> Vec<usize> {
    let mut fixed = Vec::new();
    // Each with how many binders of the body it is under.
    let mut parts = vec![(body, 0)];
    while let Some((part, under)) = parts.pop() {
        match part.strip_loc() {
            Term::Var(i) if (under..under + arity).contains(i) => {
                fixed.push(arity - 1 - (i - under));
            }
            Term::Pi(_, _, dom, cod, _) => parts.extend([(&**dom, under), (&**cod, under + 1)]),
            Term::Data(_, of) => parts.extend(of.iter().map(|part| (&**part, under))),
            Term::Eq(of, a, b) => {
                parts.extend((of.iter().chain([a, b])).map(|part| (&**part, under)));
            }
            _ => {}
        }
    }
    fixed
}

/// Whether `a` and `b` are different data types, or one with such arguments.
/// Nothing is said of constructors: those of a proof are all equal.
fn other_data(a: &Term, b: &Term) -> bool {
    let mut pairs = vec![(a, b)];
    while let Some((a, b)) = pairs.pop() {
        if let (Term::Data(a, of), Term::Data(b, other_of)) = (a.strip_loc(), b.strip_loc()) {
            if a != b {
                return true;
            }
            pairs.extend(of.iter().zip(other_of).map(|(a, b)| (&**a, &**b)));
        }
    }
    false
}

/// How far a law is from what is to be proved ([`far_from`]).
type Far = (usize, Reverse<usize>);

/// How far what the law of `statement` proves is from `wanted`, the nearest
/// least: in how many places the two differ, and then in how many they agree.
/// The law's own parameters stand for anything, so they are neither.
fn far_from(statement: &Term, wanted: &Term) -> Far {
    let mut proves = statement.strip_loc();
    while let Term::Pi(_, _, _, cod, _) = proves {
        proves = cod.strip_loc();
    }
    let (mut differ, mut agree) = (0, 0);
    // With how many binders inside the conclusion each pair is under.
    let mut pairs = vec![(proves, wanted, 0)];
    while let Some((law, wanted, under)) = pairs.pop() {
        let ((head, args), (wanted_head, wanted_args)) = (law.spine(), wanted.spine());
        let same = match (head, wanted_head) {
            (Term::Var(i), _) if *i >= under => continue,
            (_, Term::Meta(_)) => continue,
            (Term::Var(i), Term::Var(j)) => i == j,
            (Term::Def(a), Term::Def(b)) => a == b,
            (Term::Nat(a), Term::Nat(b)) => a == b,
            (Term::Data(a, of), Term::Data(b, wanted_of)) if a == b => {
                pairs.extend(of.iter().zip(wanted_of).map(|(a, b)| (&**a, &**b, under)));
                true
            }
            (Term::Ctor(a, i, of), Term::Ctor(b, j, wanted_of)) if (a, i) == (b, j) => {
                pairs.extend(of.iter().zip(wanted_of).map(|(a, b)| (&**a, &**b, under)));
                true
            }
            (Term::Lam(_, _, body, _), Term::Lam(_, _, wanted_body, _)) => {
                pairs.push((body, wanted_body, under + 1));
                true
            }
            (Term::Pi(_, _, dom, cod, _), Term::Pi(_, _, wanted_dom, wanted_cod, _)) => {
                pairs.push((dom, wanted_dom, under));
                pairs.push((cod, wanted_cod, under + 1));
                true
            }
            (Term::Eq(_, a, b), Term::Eq(_, wanted_a, wanted_b)) => {
                pairs.push((a, wanted_a, under));
                pairs.push((b, wanted_b, under));
                true
            }
            (Term::Sort(_), Term::Sort(_)) => true,
            _ => false,
        };
        if same && args.len() == wanted_args.len() {
            agree += 1;
            pairs.extend((args.into_iter().zip(wanted_args)).map(|(a, b)| (a, b, under)));
        } else {
            differ += 1;
        }
    }
    (differ, Reverse(agree))
}

/// Puts `name` in place of the name that `call` applies.
fn rename_head(call: &mut Expr, name: &str) {
    let mut head = call;
    loop {
        match head {
            Expr::App(f, _) => head = f,
            Expr::Bracketed(inner, _) => head = inner,
            Expr::Var(law) => {
                law.text = name.to_string();
                return;
            }
            _ => return,
        }
    }
}

/// The theorem that `law` names, and its key, unless a local name hides it.
fn theorem_named(cx: &Ctx, law: &AstName) -> Option<(DefId, String)> {
    if cx.lookup(&law.text).is_some() {
        return None;
    }
    match cx.e.resolve(&law.text) {
        scope::Resolved::Found {
            global: Global::Def(id),
            key,
            rest,
            ..
        } if rest.is_empty() && cx.g().def(id).theorem() => Some((id, key.to_string())),
        _ => None,
    }
}

/// For the statement of a law with one explicit argument: what that
/// argument's type and what the law proves are calls of.
fn one_argument(statement: &Term) -> Option<(DefId, DefId)> {
    let mut argument = None;
    let mut rest = statement.strip_loc();
    while let Term::Pi(_, icit, dom, cod, _) = rest {
        if *icit == Icit::Explicit && argument.replace(dom).is_some() {
            return None;
        }
        rest = cod.strip_loc();
    }
    Some((called_by(argument?)?, called_by(rest)?))
}

/// For the statement of a law: what each explicit argument's type is a call of,
/// where it is one, and what the law proves a call of.
fn shape(statement: &Term) -> Option<(Vec<Option<DefId>>, DefId)> {
    let mut arguments = Vec::new();
    let mut rest = statement.strip_loc();
    while let Term::Pi(_, icit, dom, cod, _) = rest {
        if *icit == Icit::Explicit {
            arguments.push(called_by(dom));
        }
        rest = cod.strip_loc();
    }
    Some((arguments, called_by(rest)?))
}

/// The definition `term` is a call of.
fn called_by(term: &Term) -> Option<DefId> {
    let mut head = term.strip_loc();
    while let Term::App(f, ..) = head {
        head = f.strip_loc();
    }
    match head {
        Term::Def(id) => Some(*id),
        _ => None,
    }
}

/// The definition the type `ty` is a call of, as written.
fn called(ty: &Value) -> Option<DefId> {
    match ty {
        Value::Call(id, ..) | Value::Neutral(Head::Def(id), _) => Some(*id),
        _ => None,
    }
}

/// A proof given to a law, for a message: its name, or its first name and `…`.
fn shown(given: &Expr) -> String {
    match spine(given) {
        (Expr::Var(name), args) if args.is_empty() => name.text.clone(),
        (Expr::Var(name), _) => format!("({} …)", name.text),
        _ => "(…)".to_string(),
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use stitchwort_core::{ProofMark, Sort};
    use stitchwort_syntax::SourceMap;

    use super::*;

    /// What is to be proved is read back at no cost to the attempt that failed:
    /// the steps it has left decide what else it tries (SW-8881).
    #[test]
    fn reading_what_is_to_be_proved_takes_no_steps_from_the_attempt() {
        let e = crate::Elaborator::test_elaborator();
        let span = Span::point(SourceMap::new().add("test", ""), 0);
        let mut cx = Ctx::new(&e, span);
        // `(x => x) ((x => x) (… Type))`, under a binder that keeps it unevaluated.
        let id = Term::Lam(
            "x".into(),
            Icit::Explicit,
            Rc::new(Term::Var(0)),
            ProofMark::Unknown,
        );
        let deep = (0..100).fold(Term::Sort(Sort::Type(0)), |a, _| Term::app(id.clone(), a));
        let goal = Term::Pi(
            "x".into(),
            Icit::Explicit,
            Rc::new(Term::Sort(Sort::Type(0))),
            Rc::new(deep),
            ProofMark::Unknown,
        );
        let expected = cx.eval(&goal).unwrap();
        let budget = &e.kernel.machine.budget;
        let (left, taken) = (budget.work_left(), budget.steps_so_far());
        let search = Search {
            cx: &mut cx,
            expected: &expected,
            wanted: OnceCell::new(),
            until: u64::MAX,
        };
        assert!(search.wanted().is_some());
        assert!(budget.steps_so_far() >= taken + 100);
        assert_eq!(budget.work_left(), left);
    }
}

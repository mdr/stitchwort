//! Which part of a `Bool` that computed to `False` is the false one: for a
//! proof that can't exist (`E-AUTO-FALSE`) and for a test that failed (the
//! driver's `Session::failure`). It only words a message.

use std::rc::Rc;

use stitchwort_core::partial::Primitive;
use stitchwort_core::registry::Builtin;
use stitchwort_core::step::{Machine, Obs};
use stitchwort_core::term::Icit;
use stitchwort_core::value::{Head, apply, eval, force};
use stitchwort_core::{DefId, Ev, Name, Term, Value};
use stitchwort_syntax::Span;

use crate::{Elaborator, Global, Result};

/// The most characters of a part's text shown.
const PART_SHOWN: usize = 240;

/// The most ticks a partial computation is run for to find its result. The
/// run that failed finished every one that is run here, so this only bounds
/// how long explaining can take.
const TICKS: usize = 1_000_000;

/// Why a `Bool` is false, from the outside in.
#[derive(Default)]
pub struct FalsePart {
    pub steps: Vec<Step>,
    /// The comparison it ends at, if it ends at one.
    pub comparison: Option<Compared>,
}

pub enum Step {
    /// The false operand of an `&&`.
    Part(Part),
    /// The first item an `all` is false for, and its place in the list; a
    /// set's item and a map's entry have none.
    Item { item: Value, index: Option<usize> },
    /// An `any` with no item it is true for: the list or map, or a set's
    /// items as a list, and how many it has.
    NoItem { list: Value, count: usize },
    /// An `x ∈ xs` or `xs.contains x`, or an `x ∉ xs`: whether the item is
    /// there, which is what makes it false.
    Member {
        item: Value,
        within: Value,
        is_there: bool,
        inside: Option<String>,
    },
    /// What a check written with `Throw` threw.
    Threw(Value),
    /// The operands of an `||`, each of them false.
    Neither(Vec<Operand>),
    /// What a `!` is of, which is true.
    Denied(Operand),
    /// The `if` whose branch is the constant `False`: its condition, and
    /// whether that holds.
    If { cond: Part, holds: bool },
    /// The `match` whose arm is the constant `False`: the values it is on,
    /// and the definition it is in, unless that is the `Bool` itself.
    Match {
        values: Vec<Value>,
        inside: Option<String>,
    },
}

/// An operand of an `||` or a `!`.
pub struct Operand {
    pub part: Part,
    pub comparison: Option<Compared>,
}

/// A part of the `Bool`.
pub struct Part {
    /// It as elaborated, with its parameters' names.
    pub shown: String,
    /// The definition it is in, unless that is the `Bool` itself.
    pub inside: Option<String>,
    /// Where it is written, if the term says.
    pub at: Option<Span>,
}

/// A false comparison.
pub struct Compared {
    /// `==`, `!=`, `<` or `<=`: `a > b` is `b < a`.
    pub op: &'static str,
    pub part: Part,
    env: Vec<Value>,
    left: Term,
    right: Term,
}

impl Compared {
    /// The values of its two sides. Computed here and not as it is found, so
    /// that a caller that doesn't show them doesn't spend on them.
    pub fn sides(&self, g: &Ev) -> Option<(Value, Value)> {
        let side = |term: &Term| eval(g, &self.env, term).ok();
        Some((side(&self.left)?, side(&self.right)?))
    }

    /// Whether each side is a numeral, not something that computes to one.
    pub fn numerals(&self) -> (bool, bool) {
        let numeral = |term: &Term| matches!(term.strip_loc(), Term::Nat(_));
        (numeral(&self.left), numeral(&self.right))
    }
}

impl Part {
    pub fn note(&self) -> String {
        let shown = &self.shown;
        match &self.inside {
            Some(definition) => {
                format!("the part of it that is false is `{shown}`, in `{definition}`")
            }
            None => format!("the part of it that is false is `{shown}`"),
        }
    }
}

impl Elaborator {
    /// [`follow`], for a closed test that computed to `False`. Called inside
    /// an operation; `None` where it runs out of that.
    pub fn false_part(&self, test: &Term) -> Option<FalsePart> {
        follow(self, &self.ev(), Vec::new(), Vec::new(), test.clone()).ok()
    }
}

/// What a variable stands for as written: a term over the variables before
/// it.
#[derive(Clone)]
enum Written {
    /// The variable's value is the term's.
    Value(Term),
    /// The variable is what the computation finished with.
    Performed(Term),
}

/// The variables the term followed is under. A definition's parameters go
/// on top of the caller's variables, so that what was given for one can still
/// be followed as the caller wrote it.
struct Scope {
    env: Vec<Value>,
    names: Vec<Name>,
    /// What a variable stands for, if that is known.
    written: Vec<Option<Written>>,
}

impl Scope {
    fn push(&mut self, name: Name, value: Value, written: Option<Written>) {
        self.env.push(value);
        self.names.push(name);
        self.written.push(written);
    }

    fn pop(&mut self) {
        self.env.pop();
        self.names.pop();
        self.written.pop();
    }

    /// `term`, or if it is a variable, what that stands for: with
    /// `performed`, also the computation whose result it is.
    fn resolve(&self, g: &Ev, term: &Term, performed: bool) -> Result<Term> {
        let mut term = term.clone();
        while let Term::Var(ix) = term.strip_loc() {
            let up = *ix + 1;
            let written = (self.written.len().checked_sub(up)).map(|i| &self.written[i]);
            term = match written {
                Some(Some(Written::Value(written))) => written.shift(g, up, 0)?,
                Some(Some(Written::Performed(written))) if performed => written.shift(g, up, 0)?,
                _ => break,
            };
        }
        Ok(term)
    }
}

/// The result of `value`, if it is a computation: `None` if it performs
/// something on the way. One that performs nothing has the same result
/// wherever it is run, so what is found here is what the test's own run
/// found, whatever handles its abilities there. A value that is no
/// computation is its own result.
fn finished(g: &Ev, value: Value) -> Result<Option<Value>> {
    let value = force(g, value)?;
    match &value {
        Value::Ctor(d, c, fields) if g.env.registry().is_data(Builtin::Comp, *d) => {
            match (c, fields.first()) {
                (0, Some(result)) => Ok(Some(force(g, result.clone())?)),
                _ => Ok(None),
            }
        }
        Value::Neutral(Head::Def(id), spine)
            if (g.env.builtins().primitive(*id))
                .is_some_and(|p| p != Primitive::Delay && spine.iter().count() == p.arity()) =>
        {
            let mut machine = Machine::start(g, value);
            for _ in 0..TICKS {
                match machine.step(g)? {
                    Obs::Now(result) => return Ok(Some(force(g, result)?)),
                    Obs::Later(rest) => machine = rest,
                    Obs::Call(..) => return Ok(None),
                }
            }
            Ok(None)
        }
        _ => Ok(Some(value)),
    }
}

/// What `term` finishes as, if it is a computation made of another by
/// changing only the abilities it is in, or one that is finished.
fn same_result(g: &Ev, term: &Term) -> Option<Rc<Term>> {
    use Builtin as B;
    let registry = g.env.registry();
    match term.strip_loc() {
        Term::Ann(term, _) => return Some(term.clone()),
        Term::Ctor(d, 0, fields) if registry.is_data(B::Comp, *d) => {
            return fields.first().cloned();
        }
        _ => {}
    }
    let (Term::Def(id), args) = term.spine() else {
        return None;
    };
    const MOVES: [Builtin; 10] = [
        B::DoneIn,
        B::DoneD,
        B::Now,
        B::Translate,
        B::MapSig,
        B::WidenIn,
        B::LiftIn,
        B::LowerIn,
        B::Lift,
        B::LiftD,
    ];
    let moves = MOVES.iter().any(|&b| registry.is_def(b, *id));
    args.last().filter(|_| moves).map(|t| Rc::new((*t).clone()))
}

/// The item and the collection of `term`, if it is the test whether one is in
/// the other: `x ∈ xs` as a `Bool`, or a `contains`. The decision of an
/// `x ∈ [1, 2]` is unfolded to one for each item, so it is read off what is
/// decided.
fn membership<'t>(g: &Ev, term: &'t Term) -> Option<(&'t Term, &'t Term)> {
    let (Term::Def(id), args) = term.spine() else {
        return None;
    };
    if let (
        "Std.List.contains"
        | "List.contains"
        | "Std.NonEmptyList.contains"
        | "NonEmptyList.contains"
        | "Std.Set.contains"
        | "Set.contains"
        | "Std.Map.contains"
        | "Map.contains",
        [.., within, item],
    ) = (&**g.def(*id).path(), &args[..])
    {
        return Some((*item, *within));
    }
    if !g.env.registry().is_def(Builtin::Holds, *id) {
        return None;
    }
    let (Term::Def(asked), args) = args.first()?.spine() else {
        return None;
    };
    let is_member = g.env.registry().is_def(Builtin::ListMem, *asked)
        || matches!(
            &**g.def(*asked).path(),
            "Std.NonEmptyList.Mem" | "NonEmptyList.Mem"
        );
    match args[..] {
        [.., item, within] if is_member => Some((item, within)),
        _ => None,
    }
}

/// The computation, and what goes on with its result, of `term`, one that
/// runs another first; and whether a proof about the result is passed on
/// after it.
fn sequenced(g: &Ev, term: &Term) -> Option<(Term, Term, bool)> {
    use Builtin as B;
    let (Term::Def(id), args) = term.spine() else {
        return None;
    };
    let is = |names: &[Builtin]| names.iter().any(|&b| g.env.registry().is_def(b, *id));
    match args[..] {
        [.., first, next] if is(&[B::Bind, B::BindIn, B::BindD, B::BindDv]) => {
            Some((first.clone(), next.clone(), false))
        }
        [.., first, _, next]
            if is(&[
                B::BindAlways,
                B::BindAlwaysIn,
                B::BindAlwaysD,
                B::BindAlwaysDv,
            ]) =>
        {
            Some((first.clone(), next.clone(), true))
        }
        _ => None,
    }
}

/// `head` applied to `args`, moved under `by` more variables.
fn applied(g: &Ev, head: Term, args: &[(&Term, Icit)], by: usize) -> Result<Term> {
    let mut term = head;
    for (arg, icit) in args {
        term = Term::app_icit(term, arg.shift(g, by, 0)?, *icit);
    }
    Ok(term)
}

/// The constructor and fields of a value a `case` is on, as it binds them.
fn constructed(g: &Ev, value: &Value) -> Option<(usize, Vec<Value>)> {
    match (value, g.env.builtins().text.as_ref()) {
        (Value::Chars(chars), Some(text)) => Some(stitchwort_core::chars::split(text, chars)),
        (Value::Ctor(_, c, fields), _) => Some((*c, fields.iter().cloned().collect())),
        (Value::Nat(n), _) if n.bits() == 0 => Some((0, Vec::new())),
        (Value::Nat(n), _) => Some((1, vec![Value::Nat(Rc::new(&**n - 1u8))])),
        _ => None,
    }
}

/// The body of a lambda and its parameter's name.
type Under = (Name, Rc<Term>);

/// Where `term` is written, if it says.
fn located(term: &Term) -> Option<Span> {
    match term {
        Term::Loc(span, _) => Some(*span),
        _ => None,
    }
}

/// Follows `term`, a `Bool` that computes to `False`, or a computation that
/// finishes with one, as written, through the definitions it calls, the
/// branches its `if`s and `match`es take and the computations it runs first,
/// for as long as each step is one of: the first false operand of an `&&`
/// chain, the first item an `all` is false for, and, which end it, an `any`,
/// an `∈` or a `contains`, an `||`, a `!`, what a check written with `Throw`
/// threw, the constant `False` and a comparison. `env` and `names` are its
/// variables' values and names. It stops at a computation that performs
/// something ([`finished`]).
pub(crate) fn follow(
    e: &Elaborator,
    g: &Ev,
    env: Vec<Value>,
    names: Vec<Name>,
    term: Term,
) -> Result<FalsePart> {
    /// The most steps followed: operands taken, definitions unfolded.
    const STEPS: usize = 256;
    let mut why = FalsePart::default();
    let registry = g.env.registry();
    let (Some((bool, true_)), Some(if_then_else)) = (
        registry.loaded_ctor(Builtin::True),
        registry.loaded_def(Builtin::IfThenElse),
    ) else {
        return Ok(why);
    };
    let truth = |value: Value| -> Result<Option<bool>> {
        Ok(match finished(g, value)? {
            Some(Value::Ctor(d, c, _)) if d == bool => Some(c == true_),
            _ => None,
        })
    };
    let holds = |env: &[Value], term: &Term| truth(eval(g, env, term)?);
    let lambda = |term: &Term| match term.strip_loc() {
        Term::Lam(name, _, body, _) => Some((name.clone(), body.clone())),
        _ => None,
    };
    let constant = |term: &Term| {
        let mut term = Rc::new(term.clone());
        while let Some(inner) = same_result(g, &term) {
            term = inner;
        }
        match term.strip_loc() {
            Term::Ctor(d, c, fields) if *d == bool && fields.is_empty() => Some(*c == true_),
            _ => None,
        }
    };
    // The next item of a list and the rest of it.
    let next = |list: &Value| -> Option<(Value, Value)> {
        let (_, fields) = constructed(g, list)?;
        let [item, tail] = &fields[..] else {
            return None;
        };
        Some((item.clone(), tail.clone()))
    };
    let mut scope = Scope {
        written: vec![None; env.len()],
        env,
        names,
    };
    let mut term = Rc::new(term);
    // Where `term` is written.
    let mut at: Option<Span> = None;
    // Whether the map an `all` or `any` is over next is a set's.
    let mut of_set = false;
    // The definition whose body `term` is part of, once one is unfolded.
    let mut inside: Option<String> = None;
    // A result of a computation is shown as that: its variable may be one
    // the elaborator named.
    let part_of = |scope: &Scope, term: &Term, inside: &Option<String>, at: Option<Span>| {
        let at = located(term).or(at);
        let term = match scope.resolve(g, term, false)?.strip_loc() {
            Term::Var(_) => scope.resolve(g, term, true)?,
            _ => term.clone(),
        };
        let shown = stitchwort_core::pretty::term_for_message_in(g, e, &scope.names, &term);
        Ok::<_, crate::Diagnostic>(Part {
            shown: crate::shown::cut_to(&shown, PART_SHOWN),
            inside: inside.clone(),
            at: at.or(located(&term)),
        })
    };
    let compared = |scope: &Scope, term: &Term, part: Part| {
        let (op, left, right) = stitchwort_core::pretty::bool_comparison(g, term)?;
        Some(Compared {
            op,
            part,
            left: left.clone(),
            right: right.clone(),
            env: scope.env.clone(),
        })
    };
    // `term` as written, without the lambda round a comparison or an `∈` whose
    // decision was found after its sides.
    let as_written = |scope: &Scope, term: &Term| {
        let mut written = scope.resolve(g, term, true)?;
        while let Term::App(function, arg, _) = written.strip_loc()
            && let Some((_, body)) = lambda(match function.strip_loc() {
                Term::Ann(function, _) => function,
                function => function,
            })
        {
            written = body.instantiate(g, arg)?;
        }
        Ok::<_, crate::Diagnostic>(written)
    };
    let operand = |scope: &Scope, term: &Term, inside: &Option<String>| {
        let written = as_written(scope, term)?;
        Ok::<_, crate::Diagnostic>(Operand {
            part: part_of(scope, &written, inside, located(term))?,
            comparison: compared(scope, &written, part_of(scope, &written, inside, None)?),
        })
    };
    // A set is shown as the list of its items: `Set.toList` takes what
    // `Set.contains` does but for the item, in the same order.
    let member = |scope: &Scope,
                  (item, within): (&Term, &Term),
                  test: &Term,
                  is_there: bool,
                  inside: &Option<String>| {
        let (called, args) = test.spine_icit();
        let of_set = matches!(called, Term::Def(id)
            if matches!(&**g.def(*id).path(), "Std.Set.contains" | "Set.contains"));
        let to_list = (library_def(e, "%key:Std.Set.toList"))
            .filter(|id| of_set && parameters(g, *id).len() + 1 == args.len());
        let items = match to_list {
            Some(id) => Some(applied(g, Term::Def(id), &args[..args.len() - 1], 0)?),
            None => None,
        };
        Ok::<_, crate::Diagnostic>(Step::Member {
            item: eval(g, &scope.env, item)?,
            within: eval(g, &scope.env, items.as_ref().unwrap_or(within))?,
            is_there,
            inside: inside.clone(),
        })
    };
    // The false operand found last, not yet among the steps: a later one
    // inside it says more.
    let mut part: Option<Part> = None;
    // The last branch taken, for where that is the constant `False`.
    let mut taken: Option<Step> = None;
    // An `if`'s condition and branches, each a thunk whose body doesn't use
    // its parameter.
    let branches = |term: &Term| -> Option<(Term, Under, Under)> {
        let (Term::Def(id), args) = term.spine() else {
            return None;
        };
        let [_, cond, then, otherwise] = args[..] else {
            return None;
        };
        let branches = (cond.clone(), lambda(then)?, lambda(otherwise)?);
        (*id == if_then_else).then_some(branches)
    };
    // `a && b`, which is `if a then b else False`: `a`, the thunk's parameter
    // and `b`.
    let and = |term: &Term| -> Option<(Term, Name, Rc<Term>)> {
        let (cond, (unused, then), (_, otherwise)) = branches(term)?;
        (constant(&otherwise) == Some(false)).then_some((cond, unused, then))
    };
    // `a || b`, which is `if a then True else b`.
    let or = |term: &Term| -> Option<(Term, Name, Rc<Term>)> {
        let (cond, (_, then), (unused, otherwise)) = branches(term)?;
        (constant(&then) == Some(true)).then_some((cond, unused, otherwise))
    };
    for _ in 0..STEPS {
        at = located(&term).or(at.take());
        if matches!(term.strip_loc(), Term::Var(_)) {
            term = Rc::new(scope.resolve(g, &term, true)?);
            at = located(&term).or(at.take());
        }
        if constant(&term) == Some(false) {
            why.steps.extend(part.take().map(Step::Part));
            // Not where all it would say is the item just named.
            let named = match (&taken, why.steps.last()) {
                (Some(Step::Match { values, .. }), Some(Step::Item { item, .. })) => {
                    matches!(&values[..], [value]
                        if stitchwort_core::value::same_value(value, item))
                }
                _ => false,
            };
            why.steps.extend(taken.take().filter(|_| !named));
            break;
        }
        if let Some(inner) = same_result(g, &term) {
            term = inner;
            continue;
        }
        // A computation that runs another first: its result is found, and
        // what goes on with it is followed.
        if let Some((first, next, proved)) = sequenced(g, &term) {
            let Some(result) = finished(g, eval(g, &scope.env, &first)?)? else {
                break;
            };
            let (name, mut body) = match lambda(&next) {
                Some(lambda) => lambda,
                None => {
                    let called = Term::app(next.shift(g, 1, 0)?, Term::Var(0));
                    (Name::from("result"), Rc::new(called))
                }
            };
            scope.push(name, result, Some(Written::Performed(first)));
            if proved {
                let Some((name, inner)) = lambda(&body) else {
                    break;
                };
                scope.push(name, Value::Refl, None);
                body = inner;
            }
            term = body;
            continue;
        }
        // A `let` of the test, or the unused proof an `&&`'s operand is under.
        if let Term::Let(name, _, value, body, _, _) = term.strip_loc() {
            let computed = eval(g, &scope.env, value)?;
            scope.push(
                name.clone(),
                computed,
                Some(Written::Value((**value).clone())),
            );
            term = body.clone();
            continue;
        }
        if let Some(outermost) = and(&term) {
            // `a && b && c` is `(a && b) && c`: the chain is taken from its
            // first operand out, so each operand is computed once, not once
            // for every `&&` it is under.
            let mut chain = vec![outermost];
            while chain.len() < STEPS
                && let Some(inner) = and(&chain[chain.len() - 1].0)
            {
                chain.push(inner);
            }
            let first = chain[chain.len() - 1].0.clone();
            match holds(&scope.env, &first)? {
                Some(false) => {
                    part = Some(part_of(&scope, &first, &inside, None)?);
                    taken = None;
                    term = Rc::new(first);
                    at = None;
                    continue;
                }
                Some(true) => {}
                None => break,
            }
            // The first of the second operands that is false. The whole
            // is false, so the outermost's is if none before it is.
            let mut found = None;
            while let Some((_, unused, then)) = chain.pop() {
                scope.push(unused, Value::Refl, None);
                let holds = match chain.is_empty() {
                    true => Some(false),
                    false => holds(&scope.env, &then)?,
                };
                if holds == Some(false) {
                    found = Some(then);
                    break;
                }
                scope.pop();
                if holds.is_none() {
                    break;
                }
            }
            let Some(then) = found else {
                break;
            };
            part = Some(part_of(&scope, &then, &inside, None)?);
            taken = None;
            term = then;
            at = None;
            continue;
        }
        if stitchwort_core::pretty::bool_comparison(g, &term).is_some() {
            // Every step above gives a part that is false if the whole is:
            // computed once more, so that a comparison is never shown as
            // false where it isn't.
            if holds(&scope.env, &term)? != Some(false) {
                return Ok(FalsePart::default());
            }
            why.comparison = compared(&scope, &term, part_of(&scope, &term, &inside, at)?);
            break;
        }
        // `a || b`: each operand is false.
        if or(&term).is_some() {
            let mut operands = Vec::new();
            loop {
                let operator = or(&term);
                let shown = operator.as_ref().map_or(&*term, |(first, ..)| first);
                if holds(&scope.env, shown)? != Some(false) {
                    return Ok(FalsePart::default());
                }
                operands.push(operand(&scope, shown, &inside)?);
                let Some((_, unused, otherwise)) = operator else {
                    break;
                };
                scope.push(unused, Value::Refl, None);
                term = otherwise;
            }
            why.steps.extend(part.take().map(Step::Part));
            why.steps.push(Step::Neither(operands));
            break;
        }
        if let Some((cond, then, otherwise)) = branches(&term) {
            let Some(holds) = holds(&scope.env, &cond)? else {
                break;
            };
            let cond = part_of(&scope, &cond, &inside, None)?;
            taken = Some(Step::If { cond, holds });
            let (unused, branch) = if holds { then } else { otherwise };
            scope.push(unused, Value::Refl, None);
            term = branch;
            at = None;
            continue;
        }
        // A definition by cases: the arm its values pick. Fields of a value
        // it took apart are matched on in the arms, and aren't values it is
        // on of their own.
        if matches!(term.strip_loc(), Term::Case(..) | Term::NumCase(..)) {
            let outer = scope.env.len();
            let mut values = Vec::new();
            while let Term::Case(ix, ..) | Term::NumCase(ix, ..) = term.strip_loc() {
                let Some(place) = scope.env.len().checked_sub(ix + 1) else {
                    return Ok(why);
                };
                let value = force(g, scope.env[place].clone())?;
                if place < outer {
                    values.push(value.clone());
                }
                let arm = match term.strip_loc() {
                    Term::Case(_, _, branches) => {
                        let Some((c, fields)) = constructed(g, &value) else {
                            return Ok(why);
                        };
                        let Some((names, body)) = (branches.get(c))
                            .and_then(|b| Some((&b.names, b.body.as_ref()?)))
                            .filter(|(names, _)| names.len() == fields.len())
                        else {
                            return Ok(why);
                        };
                        for (name, field) in names.iter().zip(fields) {
                            scope.push(name.clone(), field, None);
                        }
                        body.clone()
                    }
                    Term::NumCase(_, arms, default) => {
                        let Value::Nat(n) = &value else {
                            return Ok(why);
                        };
                        let arm = arms.iter().find(|arm| arm.value == *n);
                        arm.map_or(default, |arm| &arm.body).clone()
                    }
                    _ => unreachable!("a case, by the pattern above"),
                };
                term = arm;
            }
            let inside = inside.clone();
            taken = Some(Step::Match { values, inside });
            at = None;
            continue;
        }
        let whole = term.clone();
        let (head, spine) = whole.spine_icit();
        let args: Vec<&Term> = spine.iter().map(|(arg, _)| *arg).collect();
        // `(x => x == 1) xs.length`: a comparison whose decision was found
        // after its sides.
        let mut function = head;
        while let Term::Ann(inner, _) = function.strip_loc() {
            function = inner;
        }
        if let Some((name, body)) = lambda(function)
            && let [(arg, _), rest @ ..] = &spine[..]
        {
            let computed = eval(g, &scope.env, arg)?;
            scope.push(name, computed, Some(Written::Value((*arg).clone())));
            term = Rc::new(applied(g, (*body).clone(), rest, 1)?);
            continue;
        }
        // A call of a function the caller passed.
        if let Term::Var(_) = head {
            let function = scope.resolve(g, head, false)?;
            if matches!(function.strip_loc(), Term::Var(_)) {
                break;
            }
            term = Rc::new(applied(g, function, &spine, 0)?);
            continue;
        }
        let Term::Def(id) = head else {
            break;
        };
        let def = g.def(*id);
        if let Some((item, within)) = membership(g, &whole) {
            // Computed again, as a comparison is.
            if holds(&scope.env, &whole)? != Some(false) {
                break;
            }
            why.steps.extend(part.take().map(Step::Part));
            why.steps
                .push(member(&scope, (item, within), &whole, false, &inside)?);
            break;
        }
        // `!a`: `a` is true.
        if registry.is_def(Builtin::BoolNot, *id)
            && let [denied] = args[..]
        {
            if holds(&scope.env, denied)? != Some(true) {
                return Ok(FalsePart::default());
            }
            why.steps.extend(part.take().map(Step::Part));
            let written = as_written(&scope, denied)?;
            why.steps.push(match membership(g, &written) {
                Some(sides) => member(&scope, sides, &written, true, &inside)?,
                None => Step::Denied(operand(&scope, denied, &inside)?),
            });
            break;
        }
        // What runs a test that may fail: its result is the test's, since it
        // didn't.
        if matches!(&**def.path(), "Std.Fail.testOutcome" | "Fail.testOutcome")
            && let [.., test] = args[..]
        {
            scope.push(Name::from("test"), Value::Refl, None);
            term = Rc::new(Term::app(test.shift(g, 1, 0)?, Term::Var(0)));
            continue;
        }
        if let "Std.Set.all" | "Set.all" | "Std.Set.any" | "Set.any" = &**def.path() {
            of_set = true;
        }
        // `m.all p` and `m.any p`, over a map's entries in key order; a
        // set's are its map's, whose values say nothing.
        if let "Std.Map.all" | "Map.all" | "Std.Map.any" | "Map.any" = &**def.path()
            && let [.., map, p] = args[..]
        {
            let Some(entries) = entries(e, g, *id, &args)? else {
                break;
            };
            let mut rest = force(g, eval(g, &scope.env, &entries)?)?;
            let test = eval(g, &scope.env, p)?;
            let every = def.path().ends_with(".all");
            let of_set = std::mem::take(&mut of_set);
            let mut keys = Vec::new();
            let mut failing = None;
            let mut count = 0;
            while let Some((entry, tail)) = next(&rest) {
                let entry = force(g, entry)?;
                let Some((_, fields)) = constructed(g, &entry) else {
                    break;
                };
                let [key, value] = &fields[..] else {
                    break;
                };
                count += 1;
                if !every && of_set {
                    keys.push(key.clone());
                }
                if every {
                    let result = apply(g, apply(g, test.clone(), key.clone())?, value.clone())?;
                    match truth(result)? {
                        Some(true) => {}
                        Some(false) => {
                            failing = Some((entry.clone(), key.clone(), value.clone()));
                            break;
                        }
                        // One after it wouldn't be known to be the first.
                        None => break,
                    }
                }
                rest = force(g, tail)?;
            }
            if !every {
                let list = match (of_set, registry.data(Builtin::List)) {
                    (true, Some(list)) => (keys.into_iter().rev())
                        .fold(Value::Ctor(list, 0, Vec::new().into()), |rest, key| {
                            Value::Ctor(list, 1, vec![key, rest].into())
                        }),
                    _ => eval(g, &scope.env, map)?,
                };
                why.steps.extend(part.take().map(Step::Part));
                why.steps.push(Step::NoItem { list, count });
                break;
            }
            let Some((entry, key, value)) = failing else {
                break;
            };
            why.steps.extend(part.take().map(Step::Part));
            why.steps.push(Step::Item {
                item: if of_set { key.clone() } else { entry },
                index: None,
            });
            let called = scope.resolve(g, p, false)?.shift(g, 2, 0)?;
            scope.push(Name::from("key"), key, None);
            scope.push(Name::from("value"), value, None);
            let called = Term::app(Term::app(called, Term::Var(1)), Term::Var(0));
            term = Rc::new(called);
            at = None;
            taken = None;
            continue;
        }
        // `xs.all p`: the first item `p` is false for, then `p`'s body on it.
        if matches!(&**def.path(), "Std.List.all" | "List.all")
            && let [.., xs, p] = args[..]
        {
            let test = eval(g, &scope.env, p)?;
            let mut rest = force(g, eval(g, &scope.env, xs)?)?;
            let mut failing = None;
            let mut index = 0;
            while let Some((item, tail)) = next(&rest) {
                let result = apply(g, test.clone(), item.clone())?;
                match truth(result)? {
                    Some(true) => {}
                    Some(false) => {
                        failing = Some(item);
                        break;
                    }
                    // One after it wouldn't be known to be the first.
                    None => break,
                }
                index += 1;
                rest = force(g, tail)?;
            }
            let Some(item) = failing else {
                break;
            };
            why.steps.extend(part.take().map(Step::Part));
            why.steps.push(Step::Item {
                item: item.clone(),
                index: Some(index),
            });
            taken = None;
            let p = scope.resolve(g, p, false)?;
            let (name, body) = match lambda(&p) {
                Some(lambda) => lambda,
                // `xs.all isSmall`: `isSmall item`.
                None => {
                    let called = Term::app(p.shift(g, 1, 0)?, Term::Var(0));
                    (Name::from("item"), Rc::new(called))
                }
            };
            scope.push(name, item, None);
            term = body;
            at = None;
            continue;
        }
        // `xs.any p` is false: `p` is, for every item.
        if matches!(&**def.path(), "Std.List.any" | "List.any")
            && let [.., xs, _] = args[..]
        {
            let list = eval(g, &scope.env, xs)?;
            let mut rest = force(g, list.clone())?;
            let mut count = 0;
            while let Some((_, tail)) = next(&rest) {
                count += 1;
                rest = force(g, tail)?;
            }
            why.steps.extend(part.take().map(Step::Part));
            why.steps.push(Step::NoItem { list, count });
            break;
        }
        // `(Throw.toOption prog).isSome`, a check that stops at the first
        // rule broken: what `prog` threw, which names the rule.
        if matches!(&**def.path(), "Std.Option.isSome" | "Option.isSome")
            && let [.., option] = args[..]
            && let (Term::Def(handler), _) = option.spine()
            && matches!(
                &**g.def(*handler).path(),
                "Std.Throw.toOption" | "Throw.toOption"
            )
            && let Some(to_result) = thrown_handler(e)
        {
            let kept = with_head(option, to_result);
            if let Some((result, err)) = registry.loaded_ctor(Builtin::ResultErr)
                && let Value::Ctor(d, c, fields) = force(g, eval(g, &scope.env, &kept)?)?
                && d == result
                && c == err
                && let Some(thrown) = fields.last()
            {
                why.steps.extend(part.take().map(Step::Part));
                why.steps.push(Step::Threw(force(g, thrown.clone())?));
            }
            break;
        }
        // A call of a definition whose body is the next thing to follow.
        if def.opaque() {
            break;
        }
        let Some(mut body) = def.computing_body().cloned() else {
            break;
        };
        let mut called = Vec::with_capacity(args.len());
        let mut whole = true;
        for arg in &args {
            let Some((name, inner)) = lambda(&body) else {
                whole = false;
                break;
            };
            called.push((
                name,
                eval(g, &scope.env, arg)?,
                arg.shift(g, called.len(), 0)?,
            ));
            body = inner;
        }
        if !whole {
            break;
        }
        // A `match` lifted out of a definition is still in it.
        if !def.path().contains(".%match") {
            inside = Some(e.written(def.path()));
        }
        for (name, value, written) in called {
            scope.push(name, value, Some(Written::Value(written)));
        }
        term = body;
        at = None;
    }
    why.steps.extend(part.map(Step::Part));
    Ok(why)
}

/// `Throw.toResult`, which keeps what a computation threw where
/// `Throw.toOption` drops it; they take the same arguments. In a file that a
/// use of `Throw.toOption` has loaded.
fn thrown_handler(e: &Elaborator) -> Option<DefId> {
    library_def(e, "%key:Std.Throw.toResult")
}

/// The parameters of a definition: their names, and how each is given.
fn parameters(g: &Ev, id: DefId) -> Vec<(Name, Icit)> {
    let mut names = Vec::new();
    let mut body = g.def(id).computing_body().cloned();
    while let Some(Term::Lam(name, icit, inner, _)) = body.as_deref().map(Term::strip_loc) {
        names.push((name.clone(), *icit));
        body = Some(inner.clone());
    }
    names
}

/// `m.toList`, for the arguments `args` of a call of `walk`, which is
/// `Map.all` or `Map.any`: each argument of `toList` is the one of the same
/// name. `None` if one has no namesake.
fn entries(e: &Elaborator, g: &Ev, walk: DefId, args: &[&Term]) -> Result<Option<Term>> {
    let Some(to_list) = library_def(e, "%key:Std.Map.toList") else {
        return Ok(None);
    };
    let given = parameters(g, walk);
    let mut term = Term::Def(to_list);
    for (name, icit) in parameters(g, to_list) {
        let Some(arg) = (given.iter().position(|(n, _)| *n == name)).and_then(|i| args.get(i))
        else {
            return Ok(None);
        };
        term = Term::app_icit(term, (*arg).clone(), icit);
    }
    Ok(Some(term))
}

/// A definition of a library file that is loaded, looked up for a message
/// only.
fn library_def(e: &Elaborator, key: &str) -> Option<DefId> {
    crate::reads::for_diagnostic(|| match e.resolve_any(key) {
        crate::scope::Resolved::Found {
            global: Global::Def(id),
            ..
        } => Some(id),
        _ => None,
    })
}

/// The call `term` with definition `head` in place of the one it calls.
fn with_head(term: &Term, head: DefId) -> Term {
    let mut arguments = Vec::new();
    let mut called = term.strip_loc();
    while let Term::App(f, a, icit) = called {
        arguments.push((a.clone(), *icit));
        called = f.strip_loc();
    }
    (arguments.into_iter().rev()).fold(Term::Def(head), |f, (a, icit)| {
        Term::App(Rc::new(f), a, icit)
    })
}

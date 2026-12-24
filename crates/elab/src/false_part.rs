//! Which part of a `Bool` that computed to `False` is the false one: for a
//! proof that can't exist (`E-AUTO-FALSE`) and for a test that failed (the
//! driver's `Session::failure`). It only words a message.

use std::rc::Rc;

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{eval, force};
use stitchwort_core::{DefId, Ev, Name, Term, Value};
use stitchwort_syntax::Span;

use crate::{Elaborator, Global, Result};

/// The most characters of a part's text shown.
const PART_SHOWN: usize = 240;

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
    /// The first item an `all` is false for, and its place in the list.
    Item { item: Value, index: usize },
    /// An `any` with no item it is true for: the list, and how many it has.
    NoItem { list: Value, count: usize },
    /// What a check written with `Throw` threw.
    Threw(Value),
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

/// The variables the term followed is under. A definition's parameters go
/// on top of the caller's variables, so that what was given for one can still
/// be followed as the caller wrote it.
struct Scope {
    env: Vec<Value>,
    names: Vec<Name>,
    /// What a variable stands for as written, if that is known: a term over
    /// the variables before it.
    written: Vec<Option<Term>>,
}

impl Scope {
    fn push(&mut self, name: Name, value: Value, written: Option<Term>) {
        self.env.push(value);
        self.names.push(name);
        self.written.push(written);
    }

    fn pop(&mut self) {
        self.env.pop();
        self.names.pop();
        self.written.pop();
    }

    /// `term`, or if it is a variable, what that stands for.
    fn resolve(&self, g: &Ev, term: &Term) -> Result<Term> {
        let mut term = term.clone();
        while let Term::Var(ix) = term.strip_loc() {
            let up = *ix + 1;
            let Some(Some(written)) =
                (self.written.len().checked_sub(up)).map(|i| &self.written[i])
            else {
                break;
            };
            term = written.shift(g, up, 0)?;
        }
        Ok(term)
    }
}

/// Where `term` is written, if it says.
fn located(term: &Term) -> Option<Span> {
    match term {
        Term::Loc(span, _) => Some(*span),
        _ => None,
    }
}

/// Follows `term`, a `Bool` that computes to `False`, as written, through
/// the definitions it calls, for as long as each step is one of: the first
/// false operand of an `&&` chain, the first item an `all` is false for, an
/// `any` (which ends it), what a check written with `Throw` threw, and a
/// comparison (which ends it). `env` and `names` are its variables' values
/// and names.
pub(crate) fn follow(
    e: &Elaborator,
    g: &Ev,
    env: Vec<Value>,
    names: Vec<Name>,
    term: Term,
) -> Result<FalsePart> {
    /// The most steps followed: operands taken, definitions unfolded.
    const STEPS: usize = 64;
    let mut why = FalsePart::default();
    let registry = g.env.registry();
    let (Some((bool, true_)), Some(if_then_else)) = (
        registry.loaded_ctor(Builtin::True),
        registry.loaded_def(Builtin::IfThenElse),
    ) else {
        return Ok(why);
    };
    let truth = |value: Value| -> Result<Option<bool>> {
        Ok(match force(g, value)? {
            Value::Ctor(d, c, _) if d == bool => Some(c == true_),
            _ => None,
        })
    };
    let holds = |env: &[Value], term: &Term| truth(eval(g, env, term)?);
    let lambda = |term: &Term| match term.strip_loc() {
        Term::Lam(name, _, body, _) => Some((name.clone(), body.clone())),
        _ => None,
    };
    let is_false = |term: &Term| {
        matches!(term.strip_loc(), Term::Ctor(d, c, fields)
            if *d == bool && *c != true_ && fields.is_empty())
    };
    // The next item of a list and the rest of it.
    let next = |list: &Value| -> Option<(Value, Value)> {
        let fields: Vec<Value> = match (list, g.env.builtins().text.as_ref()) {
            (Value::Chars(chars), Some(text)) => stitchwort_core::chars::split(text, chars).1,
            (Value::Ctor(_, _, fields), _) => fields.iter().cloned().collect(),
            _ => return None,
        };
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
    // The definition whose body `term` is part of, once one is unfolded.
    let mut inside: Option<String> = None;
    let part_of = |names: &[Name], term: &Term, inside: &Option<String>, at: Option<Span>| {
        let shown = stitchwort_core::pretty::term_for_message_in(g, e, names, term);
        Part {
            shown: crate::shown::cut_to(&shown, PART_SHOWN),
            inside: inside.clone(),
            at: located(term).or(at),
        }
    };
    // The false operand found last, not yet among the steps: a later one
    // inside it says more.
    let mut part: Option<Part> = None;
    // `a && b`, which is `if a then b else False` with each branch a thunk:
    // `a`, the thunk's parameter (which its body doesn't use) and `b`.
    let and = |term: &Term| -> Option<(Term, Name, Rc<Term>)> {
        let (Term::Def(id), args) = term.spine() else {
            return None;
        };
        let [_, cond, then, otherwise] = args[..] else {
            return None;
        };
        let (unused, then) = lambda(then)?;
        let (_, otherwise) = lambda(otherwise)?;
        (*id == if_then_else && is_false(&otherwise)).then(|| (cond.clone(), unused, then))
    };
    for _ in 0..STEPS {
        at = located(&term).or(at.take());
        if matches!(term.strip_loc(), Term::Var(_)) {
            term = Rc::new(scope.resolve(g, &term)?);
            at = located(&term).or(at.take());
        }
        // A `let` of the test, or the unused proof an `&&`'s operand is under.
        if let Term::Let(name, _, value, body, _, _) = term.strip_loc() {
            let computed = eval(g, &scope.env, value)?;
            scope.push(name.clone(), computed, Some((**value).clone()));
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
                    part = Some(part_of(&scope.names, &first, &inside, None));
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
            part = Some(part_of(&scope.names, &then, &inside, None));
            term = then;
            at = None;
            continue;
        }
        if let Some((op, left, right)) = stitchwort_core::pretty::bool_comparison(g, &term) {
            why.comparison = Some(Compared {
                op,
                part: part_of(&scope.names, &term, &inside, at),
                left: left.clone(),
                right: right.clone(),
                env: scope.env,
            });
            break;
        }
        let (head, args) = term.spine();
        // `(x => x == 1) xs.length`: a comparison whose decision was found
        // after its sides.
        let function = match head {
            Term::Ann(function, _) => function,
            head => head,
        };
        if let Some((name, body)) = lambda(function)
            && let [arg] = args[..]
        {
            let computed = eval(g, &scope.env, arg)?;
            scope.push(name, computed, Some(arg.clone()));
            term = body;
            continue;
        }
        let Term::Def(id) = head else {
            break;
        };
        let def = g.def(*id);
        // `xs.all p`: the first item `p` is false for, then `p`'s body on it.
        if matches!(&**def.path(), "Std.List.all" | "List.all")
            && let [.., xs, p] = args[..]
        {
            let test = eval(g, &scope.env, p)?;
            let mut rest = force(g, eval(g, &scope.env, xs)?)?;
            let mut failing = None;
            let mut index = 0;
            while let Some((item, tail)) = next(&rest) {
                let result = stitchwort_core::value::apply(g, test.clone(), item.clone())?;
                if truth(result)? == Some(false) {
                    failing = Some(item);
                    break;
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
                index,
            });
            let p = scope.resolve(g, p)?;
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
        inside = Some(e.written(def.path()));
        for (name, value, written) in called {
            scope.push(name, value, Some(written));
        }
        term = body;
        at = None;
    }
    why.steps.extend(part.map(Step::Part));
    Ok(why)
}

/// `Throw.toResult`, which keeps what a computation threw where
/// `Throw.toOption` drops it; they take the same arguments. Looked up for a
/// message only, in a file that a use of `Throw.toOption` has loaded.
fn thrown_handler(e: &Elaborator) -> Option<DefId> {
    crate::reads::for_diagnostic(|| match e.resolve_any("%key:Std.Throw.toResult") {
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

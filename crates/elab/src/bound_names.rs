//! The names the effects pre-pass has gone past
//! (docs/proposals/bound-names-perform.md).
//!
//! The pre-pass (`effects::may_perform_at`) walks an expression before it is
//! elaborated, so the names bound inside it, by a `let`, a `match`'s arm, a
//! lambda it calls or a local definition, aren't in the context. They are
//! kept here while the walk is past their binding, each with what is known
//! of it. A name found here is never looked up in the context or among the
//! globals: something there of the same name has nothing to do with it, and
//! whether a global is there depends on what else has been loaded.

//!
//! **Types.** A name's type is read off without elaborating anything, where
//! what it is bound to tells: a field of what an arm matches, the value of a
//! `let` or a pipe, or a type written. Such a type is for its heads only: a
//! parameter it doesn't tell is a variable at a level the context hasn't
//! reached (a *stand-in*), which may be anything ([`stands_in`]).

use std::cell::RefCell;

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, force};
use stitchwort_core::{DataId, Value};
use stitchwort_syntax::ast::{Bracket, Decl, Expr, LocalDef, Name, Pattern, Scrutinee};

use crate::Global;
use crate::check::{Ctx, Result};
use crate::effects::{self, HeadType, ParamSlot};

/// What is known of a bound name.
#[derive(Clone)]
pub(crate) enum Known {
    /// It is another name: `let step := next`.
    Name(String),
    /// Applying it applies this: a lambda, or a call of a named function (a
    /// partial application when it is short of arguments).
    Value(Expr),
    /// A `let`'s value, of which nothing else is known. If it was a
    /// computation it has run, so the name alone performs nothing.
    Result,
    /// The type written for it.
    Written(Expr),
    /// A proof, which performs nothing.
    Proof,
    /// Nothing.
    Unknown,
}

/// What judging a bound value has answered so far, as `(explicit arguments,
/// performs)`. Without it a chain of `let`s each using the last twice is
/// judged in time doubling with its length.
type Verdicts = Vec<(usize, bool)>;

struct Binding {
    name: String,
    known: Known,
    /// Its type, where it can be read off ([`type_of`]).
    ty: Option<Value>,
    verdicts: Verdicts,
}

thread_local! {
    /// The names gone past in the walk in progress, innermost last.
    static NAMES: RefCell<Vec<Binding>> = const { RefCell::new(Vec::new()) };
}

/// Forgets, when dropped, the names gone past since it was made, so that a
/// walk's aren't seen by the walks after it.
pub(crate) struct Mark(usize);

impl Mark {
    pub(crate) fn new() -> Mark {
        Mark(NAMES.with_borrow(Vec::len))
    }
}

impl Drop for Mark {
    fn drop(&mut self) {
        NAMES.with_borrow_mut(|names| names.truncate(self.0));
    }
}

pub(crate) fn push(name: &str, known: Known, ty: Option<Value>) {
    NAMES.with_borrow_mut(|names| {
        names.push(Binding {
            name: name.to_string(),
            known,
            ty,
            verdicts: Vec::new(),
        })
    });
}

/// Goes past `let name: written := value`.
pub(crate) fn push_let(cx: &Ctx, name: &str, written: Option<&Expr>, value: &Expr) -> Result<()> {
    let (known, ty) = match written {
        Some(written) => (Known::Written(written.clone()), None),
        None => match known_of(value) {
            known @ Known::Name(_) => (known, None),
            known => (known, type_of(cx, value)?),
        },
    };
    push(name, known, ty);
    Ok(())
}

/// Goes past an arm's `patterns`, which match values of `types`.
pub(crate) fn push_patterns(cx: &Ctx, patterns: &[Pattern], types: &[Option<Value>]) -> Result<()> {
    for (i, pattern) in patterns.iter().enumerate() {
        push_pattern(cx, pattern, types.get(i).cloned().flatten())?;
    }
    Ok(())
}

/// Goes past the variables of `pattern`, which matches a value of type `ty`
/// if that is known: each has the type of the field it matches.
fn push_pattern(cx: &Ctx, pattern: &Pattern, ty: Option<Value>) -> Result<()> {
    let ty = match ty {
        Some(ty) => Some(force(&cx.g(), ty)?),
        None => None,
    };
    // The type's parameters, if it is of data type `d`.
    let params = |d: DataId| match &ty {
        Some(Value::Data(of, params)) if *of == d => Some(params.to_vec()),
        _ => None,
    };
    let param = |b: Builtin, i: usize| {
        (effects::data(cx, b).ok().and_then(params)).and_then(|p| p.get(i).cloned())
    };
    let fields = |d: DataId, c: usize| effects::ctor_slots(cx, d, c, params(d).as_deref());
    // Depth: the pattern's own nesting, which the parser limits.
    match pattern {
        Pattern::Var(name) => push(&name.text, Known::Unknown, ty),
        Pattern::TextRest(name) => push(&name.text, Known::Unknown, None),
        Pattern::Prefix { rest, .. } => push_pattern(cx, rest, ty)?,
        Pattern::Named(_, p, _) => push_pattern(cx, p, None)?,
        // Each alternative binds the same names, where a type may differ.
        Pattern::Or(alternatives, _) => {
            for p in alternatives {
                push_pattern(cx, p, None)?;
            }
        }
        Pattern::Tuple(a, b, _) => {
            push_pattern(cx, a, param(Builtin::Pair, 0))?;
            push_pattern(cx, b, param(Builtin::Pair, 1))?;
        }
        Pattern::Cons(first, rest, _) => {
            push_pattern(cx, first, param(Builtin::List, 0))?;
            push_pattern(cx, rest, ty.clone())?;
        }
        Pattern::Ctor(name, args, _) => {
            let slots = match cx.e.named(&name.text) {
                Some((Global::Ctor(d, c), _)) => fields(*d, *c)?,
                _ => Vec::new(),
            };
            let mut explicit = slots.into_iter().filter(|s| s.explicit);
            for arg in args {
                push_pattern(cx, arg, explicit.next().map(|s| s.ty))?;
            }
        }
        Pattern::Record { fields: given, .. } => {
            let slots = match &ty {
                Some(Value::Data(d, _)) if cx.g().data(*d).ctors().len() == 1 => fields(*d, 0)?,
                _ => Vec::new(),
            };
            push_fields(cx, given, &slots)?;
        }
        Pattern::CtorFields {
            ctor,
            fields: given,
            ..
        } => {
            let slots = match cx.e.named(&ctor.text) {
                Some((Global::Ctor(d, c), _)) => fields(*d, *c)?,
                _ => Vec::new(),
            };
            push_fields(cx, given, &slots)?;
        }
        Pattern::Wildcard(_)
        | Pattern::Absurd(_)
        | Pattern::Num(..)
        | Pattern::NegNum(..)
        | Pattern::Char(..)
        | Pattern::Text(..)
        | Pattern::Nil(_) => {}
    }
    Ok(())
}

fn push_fields(cx: &Ctx, given: &[(Name, Pattern)], slots: &[ParamSlot]) -> Result<()> {
    for (name, pattern) in given {
        let slot = slots.iter().find(|s| *s.name == *name.text);
        push_pattern(cx, pattern, slot.map(|s| s.ty.clone()))?;
    }
    Ok(())
}

/// Goes past the equations a `match` names, `h` in `match h: x with`.
pub(crate) fn push_equations(scrutinees: &[Scrutinee]) {
    for name in scrutinees.iter().filter_map(|s| s.name.as_ref()) {
        push(&name.text, Known::Proof, None);
    }
}

/// Goes past a block's local definitions.
pub(crate) fn push_definitions(defs: &[LocalDef]) {
    for def in defs {
        let (name, ty, theorem, _) = crate::local::signature(def);
        // A call may leave out a parameter with a default, so its arguments
        // don't say how far it reaches.
        let defaulted = matches!(&def.signature,
            Decl::Signature { defaults, .. } if defaults.iter().any(Option::is_some));
        let known = if theorem {
            Known::Proof
        } else if defaulted {
            Known::Unknown
        } else {
            Known::Written(ty.clone())
        };
        push(&name.text, known, None);
    }
}

/// Whether `ty`, a type read off, is a stand-in for one that isn't known
/// (the module doc).
pub(crate) fn stands_in(cx: &Ctx, ty: &Value) -> Result<bool> {
    Ok(matches!(
        force(&cx.g(), ty.clone())?,
        Value::Neutral(Head::Var(level, ..), _) if level >= cx.level()
    ))
}

/// The type of `expr`'s value, what it returns if it performs, where that
/// can be read off without elaborating it: a variable's, a call's by the
/// type of its function, a pair's, or that of a receiver of dot notation.
pub(crate) fn type_of(cx: &Ctx, expr: &Expr) -> Result<Option<Value>> {
    // Depth: brackets and pairs, whose nesting the parser limits, and the
    // head of a call.
    let mut explicit = 0;
    let mut head = expr;
    while let Expr::App(f, a) = head {
        match &**a {
            Expr::NamedArg(.., Bracket::Square) => {}
            Expr::NamedArg(.., Bracket::Round) => return Ok(None),
            _ => explicit += 1,
        }
        head = f;
    }
    let ty = match head {
        Expr::Bracketed(inner, _) => type_of(cx, inner)?,
        Expr::Var(name) => match stands_for(&name.text) {
            Stands::Bound(bound) => {
                note_read(cx, &name.text);
                bound.ty
            }
            Stands::For(_) => match effects::head_type(cx, name) {
                HeadType::Typed(ty) => Some(ty),
                HeadType::Def(id) => Some(crate::kernel::def_ty(&cx.g(), id)?),
                _ => None,
            },
        },
        Expr::Field(recv, field, _) => {
            if let Some(id) = crate::dot::helper(cx, recv, field) {
                Some(crate::kernel::def_ty(&cx.g(), id)?)
            } else if let Some(id) = crate::dot::target(cx, recv, field)? {
                explicit += 1;
                Some(crate::kernel::def_ty(&cx.g(), id)?)
            } else {
                None
            }
        }
        Expr::Tuple(a, b, _) if explicit == 0 => {
            let Ok(pair) = effects::data(cx, Builtin::Pair) else {
                return Ok(None);
            };
            let part = |e: &Expr| -> Result<Value> {
                let unknown = || Value::var_unmarked(cx.level());
                Ok(type_of(cx, e)?.unwrap_or_else(unknown))
            };
            return Ok(Some(Value::Data(pair, vec![part(a)?, part(b)?].into())));
        }
        _ => None,
    };
    match ty {
        Some(ty) => effects::given(cx, ty, explicit),
        None => crate::dot::type_read_off(cx, expr),
    }
}

/// What `value` says of a name bound to it, by its syntax alone.
fn known_of(value: &Expr) -> Known {
    let mut value = value;
    while let Expr::Bracketed(inner, _) = value {
        value = inner;
    }
    match value {
        Expr::Var(v) => Known::Name(v.text.clone()),
        Expr::Lam(..) | Expr::TypedLam(..) => Known::Value(value.clone()),
        Expr::App(..) => {
            let mut head = value;
            while let Expr::App(f, _) = head {
                head = f;
            }
            match head {
                Expr::Var(_) => Known::Value(value.clone()),
                _ => Known::Result,
            }
        }
        _ => Known::Result,
    }
}

/// What a name the walk meets stands for.
pub(crate) enum Stands {
    /// A name from outside the expression: itself, or the one it was bound
    /// to.
    For(Option<String>),
    /// What was bound inside it. The innermost binding decides, through the
    /// names bound to names.
    Bound(Bound),
}

pub(crate) struct Bound {
    pub(crate) known: Known,
    pub(crate) ty: Option<Value>,
    /// Its place in the list.
    pub(crate) at: usize,
}

/// Notes, for the memo, a read of a bound name that matters: it is asked
/// about again once it is in the context, where the answer may be another.
pub(crate) fn note_read(cx: &Ctx, name: &str) {
    crate::performs_memo::read(cx, name, true);
}

/// What `name` stands for. A caller whose answer depends on what a name is
/// bound to notes it ([`note_read`]).
pub(crate) fn stands_for(name: &str) -> Stands {
    NAMES.with_borrow(|names| {
        let mut current: Option<String> = None;
        let mut below = names.len();
        loop {
            let wanted = current.as_deref().unwrap_or(name);
            let Some(at) = names[..below].iter().rposition(|b| b.name == wanted) else {
                return Stands::For(current);
            };
            match &names[at].known {
                Known::Name(target) => {
                    current = Some(target.clone());
                    below = at;
                }
                known => {
                    return Stands::Bound(Bound {
                        known: known.clone(),
                        ty: names[at].ty.clone(),
                        at,
                    });
                }
            }
        }
    })
}

/// The name outside the expression that `name` stands for, or `None` if it is
/// bound inside to something else.
pub(crate) fn outside<'a>(cx: &Ctx, name: &'a str) -> Option<std::borrow::Cow<'a, str>> {
    match stands_for(name) {
        Stands::For(None) => Some(name.into()),
        Stands::For(Some(other)) => {
            note_read(cx, name);
            Some(other.into())
        }
        Stands::Bound(..) => {
            note_read(cx, name);
            None
        }
    }
}

/// `judge`, which judges the value bound at `at` given `explicit` arguments,
/// with only the names it could see in the list. Remembered.
///
/// A value's free names mean what they do where it is judged, except those
/// bound since.
pub(crate) fn verdict(
    at: usize,
    explicit: usize,
    judge: impl FnOnce() -> Result<bool>,
) -> Result<bool> {
    let known = NAMES.with_borrow(|names| {
        (names[at].verdicts.iter())
            .find(|(given, _)| *given == explicit)
            .map(|(_, performs)| *performs)
    });
    if let Some(performs) = known {
        return Ok(performs);
    }
    let since = NAMES.with_borrow_mut(|names| names.split_off(at));
    let performs = judge();
    NAMES.with_borrow_mut(|names| names.extend(since));
    let performs = performs?;
    NAMES.with_borrow_mut(|names| names[at].verdicts.push((explicit, performs)));
    Ok(performs)
}

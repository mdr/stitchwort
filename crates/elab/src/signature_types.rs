//! What the program's signatures say of an expression's type, whatever the
//! check finds it to be (SW-8848, SW-8849).
//!
//! A declaration is checked in several ways, one after another where one fails
//! (`crate::retries`), and the type a way works out for an expression can be
//! another in the next: a type parameter solved from the goal in the first may
//! be solved from the arguments in the second. So that a value's type rules
//! something out isn't enough to stop: `x => x.stock` is wrong while `x` is an
//! `Other`, and right in the next way, where it is a `House`.
//!
//! What a signature says is the same in every way. [`Signed`] is an expression
//! whose type one does: a call, by plain names, of a declaration or of a
//! variable whose type was written, applied to so many explicit arguments.
//! [`Signed::ty`] is that type with every parameter a variable that nothing is
//! known of. What it has at its head it has for all arguments, so for those
//! that any way gives. A type that depends on what an argument is, or is a
//! parameter itself (`a` of `idl: a → a`), has a variable or a stuck call
//! there instead, and says nothing.
//!
//! **What isn't signed**, though it may be as sure (unmarked is always safe):
//! - A dot call, an operator or a literal: which function it is depends on the
//!   type of what it is on, which may differ. Where a signature says that type
//!   too, a dot call is looked through for a missing member
//!   (`dot::signed_receiver`, SW-9297).
//! - A variable whose type nobody wrote: a lambda's plain parameter, a
//!   pattern's variable, a `let` of anything but a call as above.
//! - A call with an argument given by name, or whose head isn't a name.
//! - A local definition, a constructor, and a name with fields after it.
//!
//! Plain names are found in the scope alone, the same in every way. A `match`
//! can give a variable a type that is worked out further than the one written:
//! here it keeps the one written, and so says no more than that.

use stitchwort_core::value::{apply_icit, eval, force};
use stitchwort_core::{DataId, DefId, Icit, Name, ProofMark, Term, Value};
use stitchwort_syntax::ast::Expr;

use crate::Global;
use crate::check::{Ctx, Result};
use crate::scope::Resolved;

/// An expression whose type a signature says.
#[derive(Clone)]
pub(crate) struct Signed {
    root: Root,
    /// How many explicit arguments `root` is applied to.
    arguments: usize,
}

#[derive(Clone)]
enum Root {
    /// A declaration, by its signature.
    Declared(DefId),
    /// A parameter of the declaration being checked: its type, in the context
    /// of the variables below that level.
    Parameter(Value, usize),
    /// A variable written to be of the type that a call of this definition,
    /// with so many explicit arguments, is.
    OfCall(DefId, usize),
    /// A variable written to be of this data type.
    OfData(DataId),
}

/// What tells one [`Signed`] from another in one attempt at a body: a
/// parameter by its level, as its type was read before the body.
#[derive(PartialEq, Eq)]
pub(crate) enum SignedBy {
    Declared(DefId, usize),
    Parameter(usize, usize),
    OfCall(DefId, usize, usize),
    OfData(DataId, usize),
}

impl Signed {
    pub(crate) fn by(&self) -> SignedBy {
        let Signed { root, arguments } = self;
        match root {
            Root::Declared(id) => SignedBy::Declared(*id, *arguments),
            Root::Parameter(_, level) => SignedBy::Parameter(*level, *arguments),
            Root::OfCall(id, n) => SignedBy::OfCall(*id, *n, *arguments),
            Root::OfData(d) => SignedBy::OfData(*d, *arguments),
        }
    }

    /// The first parameters of a declaration, whose type is `ty` in the
    /// context of the `level` before it.
    pub(crate) fn parameter(ty: &Value, level: usize) -> Signed {
        Signed::root(Root::Parameter(ty.clone(), level))
    }

    fn root(root: Root) -> Signed {
        Signed { root, arguments: 0 }
    }

    /// `expr`, if a signature says its type.
    pub(crate) fn of(cx: &Ctx, expr: &Expr) -> Result<Option<Signed>> {
        let (head, arguments) = call(expr);
        let found = match head {
            Expr::Var(name) => match cx.lookup(&name.text) {
                Some(level) => cx.signed(level).cloned(),
                None => match plain_name(cx, &name.text)? {
                    Some(Global::Def(id)) => Some(Signed::root(Root::Declared(id))),
                    _ => None,
                },
            },
            Expr::Ann(_, ty, _) => Signed::written(cx, ty)?,
            _ => None,
        };
        Ok(found.zip(arguments).map(|(mut signed, more)| {
            signed.arguments += more;
            signed
        }))
    }

    /// A variable written to be of type `ty`.
    pub(crate) fn written(cx: &Ctx, ty: &Expr) -> Result<Option<Signed>> {
        let (Expr::Var(name), Some(arguments)) = call(ty) else {
            return Ok(None);
        };
        if cx.lookup(&name.text).is_some() {
            return Ok(None);
        }
        Ok(match plain_name(cx, &name.text)? {
            Some(Global::Def(id)) => Some(Signed::root(Root::OfCall(id, arguments))),
            Some(Global::Data(d)) => Some(Signed::root(Root::OfData(d))),
            _ => None,
        })
    }

    /// The data type it is of, where that is what is written: not where a
    /// definition computes to it, whose own functions a value has too.
    pub(crate) fn data(&self, cx: &Ctx) -> Option<DataId> {
        if let Root::OfData(d) = self.root {
            return (self.arguments == 0).then_some(d);
        }
        self.aside(cx, |ty| match ty {
            Value::Data(d, _) => Some(d),
            _ => None,
        })
    }

    /// The result of calling the definition `id` with `arguments` explicit
    /// arguments.
    pub(crate) fn call_of(id: DefId, arguments: usize) -> Signed {
        Signed {
            root: Root::Declared(id),
            arguments,
        }
    }

    /// [`Signed::data`], or the data type it has once run, and `true`, where it
    /// may perform what a function given to it does and nothing else (`xs.map f`,
    /// of type `{e} (List b)`).
    pub(crate) fn data_or_result(&self, cx: &Ctx) -> Option<(DataId, bool)> {
        if let Some(d) = self.data(cx) {
            return Some((d, false));
        }
        self.aside_at(cx, |ty, level| {
            let (row, result) = crate::effects::comp_parts_at(cx, level, &ty).ok()??;
            let bare = row.labels.is_empty() && !row.partial && row.tail.is_some();
            match cx.form(&result).ok()? {
                Value::Data(d, _) if bare => Some((d, true)),
                _ => None,
            }
        })
    }

    /// The failed definition that its type is a call of, if it is one
    /// ([`Elaborator::has_error`]): the call computes to nothing.
    ///
    /// That it failed is final. It is said, and a stand-in made, once the
    /// check of the definition, and of all that it is mutually recursive with,
    /// has ended with an error, every retry included (`stand_in_for_failed`,
    /// at the end of a component's check). Until then the definitions of a
    /// group name each other by what they were declared as, which no attempt
    /// at a body makes failed.
    ///
    /// [`Elaborator::has_error`]: crate::Elaborator::has_error
    pub(crate) fn failed(&self, cx: &Ctx) -> Option<DefId> {
        use stitchwort_core::value::Head;
        self.aside(cx, |ty| match force(&cx.g(), ty).ok()? {
            Value::Neutral(Head::Def(id), _) if cx.e.has_error(id) => Some(id),
            _ => None,
        })
    }

    /// What `read` makes of its type: within a budget of its own, since it is
    /// asked about an error, and `None` past that.
    fn aside<T>(&self, cx: &Ctx, read: impl FnOnce(Value) -> Option<T>) -> Option<T> {
        self.aside_at(cx, |ty, _| read(ty))
    }

    /// [`Signed::aside`], with how many variables its type is in the scope of.
    fn aside_at<T>(&self, cx: &Ctx, read: impl FnOnce(Value, usize) -> Option<T>) -> Option<T> {
        let _unnoted = cx.metas().unnoted();
        (cx.g().machine.budget).aside(crate::assume::side_limits(), || {
            let (ty, level) = self.ty(cx).ok()??;
            read(ty, level)
        })
    }

    /// Its type, for whatever arguments, and how many variables that is in the
    /// scope of.
    fn ty(&self, cx: &Ctx) -> Result<Option<(Value, usize)>> {
        let g = &cx.g();
        let (ty, level) = match &self.root {
            Root::Declared(id) => (g.def(*id).ty_value().clone(), 0),
            Root::Parameter(ty, level) => (ty.clone(), *level),
            Root::OfData(_) => return Ok(None),
            Root::OfCall(id, arguments) => {
                let mut call = eval(g, &[], &Term::Def(*id))?;
                let ty = g.def(*id).ty_value().clone();
                let result = applied(cx, ty, 0, *arguments, |variable, icit| {
                    call = apply_icit(g, call.clone(), variable, icit)?;
                    Ok(())
                })?;
                let Some((Value::Sort(_), level)) = result else {
                    return Ok(None);
                };
                (call, level)
            }
        };
        applied(cx, ty, level, self.arguments, |_, _| Ok(()))
    }
}

/// What is left of the function type `ty`, which has `level` variables, after
/// `explicit` explicit arguments and the implicit ones before and after them,
/// each a new variable, which `take` is given; and how many variables there
/// are then. `None` if it takes fewer.
fn applied(
    cx: &Ctx,
    mut ty: Value,
    mut level: usize,
    mut explicit: usize,
    mut take: impl FnMut(Value, Icit) -> Result<()>,
) -> Result<Option<(Value, usize)>> {
    let g = &cx.g();
    loop {
        let Value::Pi(_, icit, _, cod, _) = force(g, ty.clone())? else {
            return Ok((explicit == 0).then_some((ty, level)));
        };
        if !icit.is_implicit() {
            if explicit == 0 {
                return Ok(Some((ty, level)));
            }
            explicit -= 1;
        }
        let variable = Value::var_unmarked(level);
        level += 1;
        take(variable.clone(), icit)?;
        ty = cod.apply(g, variable)?;
    }
}

/// The explicit parameters of the definition `id` after its first `given`, up to
/// the first whose type its signature doesn't say to be a data type: none if
/// that is the next one. By name, and a proposition is no data type here.
pub(crate) fn data_before(cx: &Ctx, id: DefId, given: usize) -> Vec<Name> {
    let _unnoted = cx.metas().unnoted();
    (cx.g().machine.budget)
        .aside(crate::assume::side_limits(), || {
            let g = &cx.g();
            let mut names = Vec::new();
            let Some((mut ty, mut level)) =
                applied(cx, g.def(id).ty_value().clone(), 0, given, |_, _| Ok(())).ok()?
            else {
                return Some(names);
            };
            while let Value::Pi(x, icit, dom, cod, _) = force(g, ty).ok()? {
                if !icit.is_implicit() {
                    match force(g, (*dom).clone()).ok()? {
                        Value::Data(d, _) if !ProofMark::of_sort(g.data(d).sort()).is_proof() => {}
                        _ => break,
                    }
                    names.push(x.clone());
                }
                ty = cod.apply(g, Value::var_unmarked(level)).ok()?;
                level += 1;
            }
            Some(names)
        })
        .unwrap_or_default()
}

/// The head of a call, without brackets, and how many arguments it has:
/// `None` if one of them is given by name.
pub(crate) fn call(expr: &Expr) -> (&Expr, Option<usize>) {
    let mut head = expr;
    let mut arguments = Some(0);
    loop {
        head = match head {
            Expr::Bracketed(inner, _) => inner,
            Expr::App(f, a) => {
                let plain = !matches!(**a, Expr::NamedArg(..) | Expr::Spread(..));
                arguments = arguments.filter(|_| plain).map(|n| n + 1);
                f
            }
            _ => return (head, arguments),
        };
    }
}

/// The declaration `name` names, if it is one, with nothing local in the way:
/// neither of the whole name nor of its first part, whose field it is then.
pub(crate) fn plain_name(cx: &Ctx, name: &str) -> Result<Option<Global>> {
    let first = name.split('.').next().unwrap_or(name);
    if cx.lookup(first).is_some() || cx.local(first)?.is_some() || cx.local(name)?.is_some() {
        return Ok(None);
    }
    Ok(match cx.e.resolve(name) {
        Resolved::Found { global, rest, .. } if rest.is_empty() => Some(global),
        _ => None,
    })
}

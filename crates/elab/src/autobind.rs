//! Implicitly bound variables (DESIGN.md §4, §16).
//!
//! An unknown lowercase name in a signature is bound automatically, as an
//! implicit parameter at the front, if *every* use of it is in a position where
//! a type is expected:
//!
//! - the domain or result of a function type (`a -> b`, `(x : a) -> …`);
//! - a binder's type, `[x : a]`;
//! - an argument of a data type (or a definition whose result is a type)
//!   whose parameter is a type (`List a`, `Or p q`);
//!
//! - an argument of a variable that the signature itself binds with a written
//!   kind, where that kind takes a type (`f a`, for `f: Type → Type`), or, in
//!   a local definition's signature, of a variable in scope around it;
//!
//! - an argument of an unknown capitalised name (`NonEmptyList a`, not
//!   imported), so the signature's error is that name's;
//!
//! or is the whole argument of a data type, or of a definition whose result
//! is a type, for a parameter that's a value (Idris's way): `Dial highest`,
//! for `type Dial (highest : Nat) = …`, binds `[highest : Nat]`.
//!
//! The variables are bound in the order of their first uses, each with an
//! unknown type worked out from its uses: usually `Type`, and for a value
//! argument the parameter's type. Uses that disagree are a type mismatch at
//! the later one, with a note saying the name was bound automatically
//! ([`explain`]).
//!
//! A type given to a function as an argument, by name (`size [a := a] xs`)
//! or by position where the parameter is a type (`sizeAt a xs`), counts
//! neither way: it doesn't bind the name, so a misspelling there is still an
//! unknown name, but a name that its other uses bind is bound. Nor does an
//! argument of one of the language's own words (`Quot.lift f h q`) count,
//! but for the type `Quot a r`, which takes a type and a value.
//!
//! A value that a bound variable is applied to (`p x`, for `p: a → Prop`)
//! isn't bound: it must be named, and the error says how.
//!
//! In an index a function binds too (`Vec a (f n)`), where the signature says
//! what it takes and gives. Where it doesn't, the signature is refused, and the
//! error is that the name is unknown ([`AutoBound::explain`]): most often it is
//! misspelt.
//!
//! Anywhere else (e.g. `length xs` with `xs` unbound, or `Dial (highest + 1)`)
//! it stays an unknown name, so a misspelt value doesn't silently become a
//! new parameter.
//!
//! A name declared anywhere in the module isn't unknown, wherever it's
//! declared: it means that declaration. Such names that would otherwise have
//! been bound are reported, so the elaborator can warn
//! (docs/proposals/mutual-recursion.md §8.1), and so are imported names
//! (docs/proposals/namespaces.md §4.11).

use stitchwort_core::value::{Head, force};
use stitchwort_core::{Icit, Term, Value};
use stitchwort_syntax::ast::{Bracket, Decl, Expr, Name};
use stitchwort_syntax::{Diagnostic, Span};

use stitchwort_core::ResourceError;

use crate::check::Ctx;
use crate::scope::{CallSite, Level, Resolved};
use crate::{Elaborator, Global, RESERVED};

type Result<T> = std::result::Result<T, ResourceError>;

/// The implicitly bound names of a signature, and the names of this module
/// that would have been bound if they weren't declared by it.
pub struct AutoBound {
    pub names: Vec<Name>,
    /// The first use of each.
    pub shadowing: Vec<Name>,
    /// The uses of bound names as a value argument of a type.
    values: Vec<Name>,
    /// The bound names used only as the tail of a row, bare `{e}` or with
    /// abilities `{A | e}`, never in a row that says `Partial`: row
    /// variables that get a divergence index, so they may stand for a
    /// partial row (docs/proposals/partial-stage-3.md §2.2, D1214;
    /// docs/proposals/partial-handlers.md §4, D1255).
    pub indexed_rows: Vec<String>,
    /// The unknown names given to a bound variable whose kind takes a value
    /// there, each with that value's type, where it is a name.
    applied: Vec<(Name, String)>,
    /// The unknown names applied, where a type is expected, to nothing but
    /// types, each with how many.
    heads: Vec<(Name, usize)>,
    /// The bound names whose first use is as a function in an index.
    functions: Vec<IndexFunction>,
}

/// A name applied in an index of a type, `f` in `Vec a (f n)`.
#[derive(Clone)]
struct IndexFunction {
    name: Name,
    /// The application, and those to fewer of its arguments.
    calls: Vec<Span>,
}

/// `d`, a failure elaborating the signature, with a note if it's a type
/// mismatch at a bound name used as a value argument of a type (one of
/// `values`): the uses' types disagree.
fn explain_values(values: &[Name], d: Diagnostic) -> Diagnostic {
    let Some(at) = d.labels.first().map(|l| l.span) else {
        return d;
    };
    match values.iter().find(|n| n.span == at) {
        Some(name) if d.code == "E-TYPE-MISMATCH" => d.with_note(format!(
            "`{0}` isn't declared, so it's bound automatically, its type taken from its first \
             use; its uses here need different types. Bind it yourself (`[{0}: …]`), or use \
             different names",
            name.text
        )),
        _ => d,
    }
}

/// `d`, a failure elaborating a signature with these `functions`, as that one of
/// them is unknown where it is that nothing says what type it has.
///
/// The type of such a function comes from its first use, so an error at that
/// is that it couldn't be worked out.
fn explain_function(functions: &[IndexFunction], e: &Elaborator, mut d: Diagnostic) -> Diagnostic {
    if d.is_resource() || d.unknown_name_data().is_some() {
        return d;
    }
    let Some(at) = d.primary_span() else {
        return d;
    };
    let Some(function) = (functions.iter()).find(|f| f.calls.contains(&at)) else {
        return d;
    };
    let name = &function.name;
    let arguments = function.calls.len();
    let arrows = "→ … ".repeat(arguments);
    let call = CallSite {
        argc: Some(arguments),
        ..CallSite::default()
    };
    let mut unknown = e.not_found_with(name, &[], call);
    // Another way of checking the signature is still tried as it was: only what
    // is said has changed.
    unknown.detail_mut().certain = false;
    unknown
        .with_note(format!(
            "if `{0}` stands for any function, write its type, `[{0}: … {1}]`, before the \
             parameters that use it: nothing here says what it is",
            name.text,
            arrows.trim_end()
        ))
        .with_beside(d.take_beside())
}

/// A signature with automatically bound names, as an error frame (D2091):
/// what [`explain_values`] and [`explain_function`] say, also for a check
/// inside the signature that waits and fails after it is elaborated, when the
/// declaration finishes.
pub(crate) struct AutoFrame {
    values: Vec<Name>,
    functions: Vec<IndexFunction>,
}

impl AutoBound {
    /// `d`, a failure elaborating the signature. Where it is that nothing says
    /// what type a function bound in an index has, the function is unknown.
    /// And with a note if it's a name unknown where a bound variable takes a
    /// value.
    pub(crate) fn explain(&self, e: &Elaborator, d: Diagnostic) -> Diagnostic {
        self.explain_applied(explain_function(&self.functions, e, d))
    }

    fn explain_applied(&self, d: Diagnostic) -> Diagnostic {
        if d.unknown_name_data().is_none() {
            return d;
        }
        let at = d.labels.first().map(|l| l.span);
        if let Some((name, takes)) = self.heads.iter().find(|(name, _)| Some(name.span) == at) {
            return d.with_note(format!(
                "a name applied to types isn't bound automatically: if `{0}` stands for any type \
                 that takes them, write `[{0}: {1}Type]` before the parameters that use it",
                name.text,
                "Type → ".repeat(*takes)
            ));
        }
        match self.applied.iter().find(|(name, _)| Some(name.span) == at) {
            Some((name, ty)) => d.with_note(format!(
                "if `{0}` stands for any `{ty}`, write `[{0}: {ty}]` before the parameters that \
                 use it: only a type is bound automatically here",
                name.text
            )),
            None => d,
        }
    }

    pub(crate) fn frame(&self) -> AutoFrame {
        AutoFrame {
            values: self.values.clone(),
            functions: self.functions.clone(),
        }
    }
}

impl crate::queue::ErrorFrame for AutoFrame {
    fn map(&self, cx: &mut crate::check::Ctx, d: Diagnostic) -> Diagnostic {
        explain_values(&self.values, explain_function(&self.functions, cx.e, d))
    }
}

/// How to have a type variable `name` where a declaration has that name.
pub(crate) fn shadowing_cure(name: &str) -> String {
    format!(
        "give one of them another name, or write `[{name}: Type]` before the parameters to make \
         it a type variable"
    )
}

/// What an error in a signature says of `name`, which would have been bound
/// automatically if it weren't declared.
pub(crate) fn shadowing_note(name: &str) -> String {
    format!(
        "`{name}` here is the declaration of that name, not a type variable: {}",
        shadowing_cure(name)
    )
}

/// `d`, the error for a term that isn't a type where one is wanted: marked in a
/// type's declaration, for [`Elaborator::explain_taken_name`].
#[cold]
pub(crate) fn type_wanted(cx: &crate::check::Ctx, mut d: Diagnostic) -> Diagnostic {
    if cx.e.decl.declaring_type.borrow().is_some() {
        d.detail_mut().type_wanted = true;
    }
    d
}

impl Elaborator {
    /// `d`, an error of `decl`, a type's declaration. No name is bound
    /// automatically there, so a small letter's name that a definition or an
    /// operation has (`args`, of `IO`) may have been meant for a parameter:
    /// where a type is wanted ([`type_wanted`]), the error points to what has
    /// the name and says so.
    #[cold]
    pub(crate) fn explain_taken_name(&self, decl: &Decl, d: Diagnostic) -> Diagnostic {
        let (Decl::Data { name: own, .. }, Some(at)) = (decl, d.primary_span()) else {
            return d;
        };
        if !d.detail.as_ref().is_some_and(|d| d.type_wanted) {
            return d;
        }
        let refs = crate::module::decl_refs(decl, &[]);
        let taken = refs.iter().find_map(|(r, _)| match r {
            crate::module::Ref::Name(name) if name.span == at => Some(*name),
            _ => None,
        });
        let Some(name) = taken.filter(|n| n.text.starts_with(char::is_lowercase)) else {
            return d;
        };
        let Resolved::Found {
            global: Global::Def(_) | Global::Op(..),
            span,
            ref rest,
            ..
        } = self.resolve(&name.text)
        else {
            return d;
        };
        if !rest.is_empty() || name.text.contains('.') {
            return d;
        }
        d.with_label(span, format!("`{}` is defined here", name.text))
            .with_note(format!(
                "`{0}` here is the declaration of that name. To let it stand for any type, make \
                 it a parameter: `type {1} ({0}: Type) = …`",
                name.text, own.text
            ))
    }

    /// `d`, an error in a signature with the names `shadowing`
    /// ([`AutoBound::shadowing`]): if it is at one of them, it points to the
    /// declaration too, and says first what the name means.
    pub(crate) fn explain_shadowing(&self, shadowing: &[Name], mut d: Diagnostic) -> Diagnostic {
        let Some(at) = d.labels.first().map(|l| l.span) else {
            return d;
        };
        let Some(name) = shadowing.iter().find(|n| n.span == at) else {
            return d;
        };
        let Resolved::Found { span: defined, .. } = self.resolve(&name.text) else {
            return d;
        };
        if d.labels.iter().all(|l| l.span != defined) {
            d = d.with_label(defined, format!("`{}` is defined here", name.text));
        }
        d.add_note_at(0, shadowing_note(&name.text));
        d
    }
}

pub fn auto_bound(e: &Elaborator, ty: &Expr) -> Result<AutoBound> {
    auto_bound_in(e, ty, Vec::new())
}

/// [`auto_bound`] for a local definition's signature, written at `cx`: the
/// names in scope there mean what they already mean
/// (docs/proposals/syntax-conveniences.md §3.1), and a variable of `cx`'s
/// takes its type arguments along as one the signature binds itself does.
pub(crate) fn auto_bound_at(cx: &Ctx, ty: &Expr) -> Result<AutoBound> {
    let found = Found {
        outer: Some(cx),
        ..Found::default()
    };
    auto_bound_from(cx.e, ty, cx.scope_names(), found)
}

/// [`auto_bound`] for a signature where the names `bound` are already in
/// scope (a family's parameters).
pub fn auto_bound_in(e: &Elaborator, ty: &Expr, bound: Vec<String>) -> Result<AutoBound> {
    auto_bound_from(e, ty, bound, Found::default())
}

fn auto_bound_from(
    e: &Elaborator,
    ty: &Expr,
    mut bound: Vec<String>,
    mut found: Found,
) -> Result<AutoBound> {
    found.outside = bound.len();
    walk(e, ty, &mut bound, true, &mut found)?;
    let Found {
        uses,
        applied,
        heads,
        mut functions,
        ..
    } = found;
    let mut names: Vec<Name> = Vec::new();
    let mut shadowing: Vec<Name> = Vec::new();
    for use_ in &uses {
        let name = &use_.name;
        let all_types = uses
            .iter()
            .filter(|u| u.name.text == name.text && u.position != Position::Given)
            // A module's name in an index means that name: no warning.
            .all(|u| u.position != Position::Value && !(u.module && u.position == Position::Index))
            // A use in an index binds a name that isn't the module's.
            || (!use_.module
                && (uses.iter()).any(|u| u.name.text == name.text && u.position == Position::Index));
        let found = if use_.module {
            &mut shadowing
        } else {
            &mut names
        };
        // A module's name used as a value (a function passed as an argument,
        // `Holds isBlank xs`) is just a reference: it could never have been a
        // type variable, so there's nothing to warn about.
        let could_have_been_a_variable = !use_.module || use_.position == Position::Type;
        let binds = uses
            .iter()
            .any(|u| u.name.text == name.text && u.position != Position::Given);
        if binds
            && all_types
            && could_have_been_a_variable
            && !found.iter().any(|n| n.text == name.text)
        {
            found.push(name.clone());
        }
    }
    functions.retain(|f| {
        let first = uses.iter().find(|u| u.name.text == f.name.text);
        first.is_some_and(|u| u.name.span == f.name.span)
            && names.iter().any(|n| n.text == f.name.text)
    });
    let indexed_rows = names
        .iter()
        .filter(|n| {
            uses.iter()
                .filter(|u| u.name.text == n.text && u.position != Position::Given)
                .all(|u| u.row_tail)
        })
        .map(|n| n.text.clone())
        .collect();
    let values = uses
        .into_iter()
        .filter(|u| u.position == Position::ValueArg && names.iter().any(|n| n.text == u.name.text))
        .map(|u| u.name)
        .collect();
    Ok(AutoBound {
        names,
        shadowing,
        values,
        indexed_rows,
        applied,
        heads,
        functions,
    })
}

/// What a walk over a signature finds.
#[derive(Default)]
struct Found<'a, 'c> {
    uses: Vec<Use>,
    /// The parameters of each variable in scope that the signature binds with
    /// a written kind (`f: Type → Type`), with its place in `bound`.
    kinds: Vec<(usize, Params)>,
    /// How many of the names in `bound` were in scope before the signature.
    outside: usize,
    /// [`AutoBound::applied`].
    applied: Vec<(Name, String)>,
    /// [`AutoBound::heads`].
    heads: Vec<(Name, usize)>,
    /// Every name applied in an index.
    functions: Vec<IndexFunction>,
    /// Where a local definition's signature is written.
    outer: Option<&'a Ctx<'c>>,
}

impl Found<'_, '_> {
    /// The parameters of `head`, if it is a variable whose kind is known: one
    /// the signature binds with a written kind, or one in scope around it.
    fn kind_of(&self, head: &Expr, bound: &[String]) -> Result<Option<Params>> {
        let Expr::Var(name) = head else {
            return Ok(None);
        };
        let Some(at) = bound.iter().rposition(|b| *b == name.text) else {
            return Ok(None);
        };
        if let Some((_, params)) = self.kinds.iter().find(|(place, _)| *place == at) {
            return Ok(Some(params.clone()));
        }
        match self.outer {
            Some(cx) if at < self.outside => match cx.lookup(&name.text) {
                Some(level) => known_kind(cx, &cx.types[level]),
                None => Ok(None),
            },
            _ => Ok(None),
        }
    }
}

/// The explicit parameters of a variable of type `ty`, as [`written_kind`]
/// gives a written one's; none if what it makes isn't a type.
fn known_kind(cx: &Ctx, ty: &Value) -> Result<Option<Params>> {
    let g = &cx.g();
    let (mut ty, mut level) = (force(g, ty.clone())?, cx.level());
    let mut params = Vec::new();
    while let Value::Pi(x, icit, dom, cod, binder) = ty {
        if icit == Icit::Explicit {
            let takes = match force(g, (*dom).clone())? {
                Value::Sort(_) => Takes::Type,
                ty => Takes::ValueOfBound(type_name(cx, &ty)),
            };
            params.push((Some(x.to_string()), takes));
        }
        ty = force(g, cod.open(g, level, binder)?)?;
        level += 1;
    }
    Ok(matches!(ty, Value::Sort(_)).then_some(params))
}

/// The name that means the type `ty` (forced) at `cx`, as [`written_kind`]
/// gives a written one's: a data type without arguments, or a variable of
/// `cx`'s. None for any other type, which isn't read back to find one: it
/// can be large, and only a note wants the name.
fn type_name(cx: &Ctx, ty: &Value) -> Option<String> {
    match ty {
        Value::Data(d, args) if args.is_empty() => {
            let shown = cx.show(ty);
            let means_it = cx.lookup(&shown).is_none()
                && matches!(cx.e.named(&shown), Some((Global::Data(found), _)) if found == d);
            means_it.then_some(shown)
        }
        Value::Neutral(Head::Var(level, ..), spine) if spine.is_empty() => (cx.scope_names())
            .into_iter()
            .find(|name| cx.lookup(name) == Some(*level)),
        _ => None,
    }
}

/// A use of a name that's a candidate for binding.
struct Use {
    name: Name,
    position: Position,
    /// The name is declared by the module being elaborated.
    module: bool,
    /// The use is the tail of a row that doesn't say `Partial`: `{e}` or
    /// `{A | e}`.
    row_tail: bool,
}

/// Where a name is used.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Position {
    /// Where a type is expected.
    Type,
    /// The whole argument of a type for a parameter that's a value.
    ValueArg,
    /// In an index of an indexed family (`Vec a (Succ n)`): it binds the
    /// name whatever its other uses are, since a variable in an index is
    /// almost always meant as one (docs/proposals/indexed-families.md §7).
    Index,
    /// The argument of a function that is given by name in square brackets,
    /// or is for a parameter that's a type, or any argument of one of the
    /// language's words (`Quot.mk r x`): neither binds the name nor keeps
    /// it from being bound. Only an unknown name's use is one: a declared
    /// name there is a reference to it, as in any other argument.
    Given,
    /// Anywhere else.
    Value,
}

/// The explicit parameters of a type or function: each with its name, where
/// an argument may give it by name, and what it takes.
type Params = Vec<(Option<String>, Takes)>;

/// What a parameter takes.
#[derive(Clone)]
enum Takes {
    Type,
    Value,
    /// An index of an indexed family.
    Index,
    /// A value, for a bound variable's parameter: with its type, where that
    /// is a name.
    ValueOfBound(Option<String>),
}

impl Takes {
    fn of(ty: &Term) -> Takes {
        match is_sort(ty) {
            true => Takes::Type,
            false => Takes::Value,
        }
    }
}

/// The explicit parameters that the written kind `ty` gives a variable; none
/// if what it makes isn't a type.
fn written_kind(mut ty: &Expr) -> Option<Params> {
    let mut params = Vec::new();
    let mut add = |name: Option<&Name>, dom: &Expr| {
        let takes = match dom {
            Expr::Type(..) | Expr::Prop(_) => Takes::Type,
            Expr::Var(ty) => Takes::ValueOfBound(Some(ty.text.clone())),
            _ => Takes::ValueOfBound(None),
        };
        params.push((name.map(|n| n.text.clone()), takes));
    };
    loop {
        match ty {
            Expr::Pi {
                name,
                implicit,
                auto,
                dom,
                cod,
                ..
            } => {
                if !implicit && !auto {
                    add(Some(name), dom);
                }
                ty = cod;
            }
            Expr::Arrow(dom, cod) => {
                add(None, dom);
                ty = cod;
            }
            Expr::Type(..) | Expr::Prop(_) => return Some(params),
            _ => return None,
        }
    }
}

/// The explicit parameters of the type-former `head` (a data type, an
/// ability, or a definition whose result is a type): for each, what it
/// takes, and for a definition's, its name (a data type's parameters are
/// given by position). `None` if `head` isn't one. `is_type` says a type is
/// expected where `head` is applied: there a `new` type's name, which is
/// its constructor's too, means the type, as it does when the signature is
/// elaborated (`Elaborator::named`).
fn type_former(e: &Elaborator, head: &Expr, bound: &[String], is_type: bool) -> Option<Params> {
    let Expr::Var(name) = head else {
        return None;
    };
    if bound.contains(&name.text) {
        return None;
    }
    if is_type {
        e.decl.type_names.borrow_mut().push(name.text.clone());
    }
    let named = e.named(&name.text);
    if is_type {
        e.decl.type_names.borrow_mut().pop();
    }
    let data = match named? {
        (Global::Data(d), _) => e.kernel.data(*d),
        // An ability's parameters are those of its operations' type.
        (Global::Ability(a), _) => e.kernel.data(e.tables.abilities[*a].op_data),
        (Global::Def(id), _) => {
            let (params, result) = explicit_params(e.kernel.def(*id).ty());
            return is_sort(result).then_some(params);
        }
        _ => return None,
    };
    // The indices come after the parameters. An
    // `auto` parameter is given by name, if at all (`auto_param`).
    Some(
        data.params()
            .iter()
            .enumerate()
            .filter(|(k, _)| data.auto_params().get(*k) != Some(&true))
            .map(|(_, (_, ty))| (None, Takes::of(ty)))
            .chain(data.indices().iter().map(|_| (None, Takes::Index)))
            .collect(),
    )
}

/// The explicit parameters of the function `head`, as [`type_former`] gives a
/// type's; none if `head` isn't a definition's name.
fn function_params(e: &Elaborator, head: &Expr, bound: &[String]) -> Params {
    let Expr::Var(name) = head else {
        return Vec::new();
    };
    if bound.contains(&name.text) {
        return Vec::new();
    }
    match e.named(&name.text) {
        Some((Global::Def(id), _)) => explicit_params(e.kernel.def(*id).ty()).0,
        _ => Vec::new(),
    }
}

/// The explicit parameters of a definition of type `ty`, and the type of its
/// result.
fn explicit_params(mut ty: &Term) -> (Params, &Term) {
    let mut params = Vec::new();
    while let Term::Pi(x, icit, dom, cod, _) = ty.strip_loc() {
        if *icit == Icit::Explicit {
            params.push((Some(x.to_string()), Takes::of(dom)));
        }
        ty = cod;
    }
    (params, ty)
}

fn is_sort(ty: &Term) -> bool {
    matches!(ty.strip_loc(), Term::Sort(_))
}

/// Whether `x` is an `auto` parameter of the data type `head`: a variable
/// given for it by name, `Map k v [ord := o]`, is a value argument, so `o` is
/// bound automatically (docs/proposals/interfaces.md §7.5).
fn auto_param(e: &Elaborator, head: &Expr, x: &str, bound: &[String]) -> bool {
    let Expr::Var(name) = head else {
        return false;
    };
    if bound.contains(&name.text) {
        return false;
    }
    let Some((Global::Data(d), _)) = e.named(&name.text) else {
        return false;
    };
    let data = e.kernel.data(*d);
    data.params()
        .iter()
        .zip(data.auto_params())
        .any(|((p, _), auto)| *auto && **p == *x)
}

/// Whether `name` is a lowercase name that nothing in scope has.
fn unknown_variable(e: &Elaborator, name: &Name, bound: &[String]) -> bool {
    name.text.starts_with(|c: char| c.is_ascii_lowercase())
        && !bound.contains(&name.text)
        && !RESERVED.contains(&name.text.as_str())
        && matches!(e.resolve(&name.text), Resolved::Missing)
}

/// Whether each of `args` is a type variable, one that the signature binds
/// as such or an unknown name.
fn types_only(e: &Elaborator, args: &[&Expr], bound: &[String], found: &Found) -> Result<bool> {
    for arg in args {
        let Expr::Var(name) = arg else {
            return Ok(false);
        };
        let a_type = found
            .kind_of(arg, bound)?
            .is_some_and(|takes| takes.is_empty());
        if !a_type && !unknown_variable(e, name, bound) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The name `expr` applies, if it is an application of one.
fn index_function(expr: &Expr) -> Option<IndexFunction> {
    let (mut head, mut calls) = (expr, Vec::new());
    while let Expr::App(f, _) = head {
        calls.push(head.span());
        head = f;
    }
    match head {
        Expr::Var(name) if !calls.is_empty() => Some(IndexFunction {
            name: name.clone(),
            calls,
        }),
        _ => None,
    }
}

/// Walks an index of an indexed family: every candidate name in it is a
/// qualifying use, its type worked out by unification.
fn walk_index(
    e: &Elaborator,
    expr: &Expr,
    bound: &mut Vec<String>,
    found: &mut Found,
) -> Result<()> {
    e.kernel.machine.budget.nesting(crate::check::PASS)?;
    match expr {
        Expr::Var(_) => walk_at(e, expr, bound, Position::Index, found),
        Expr::App(a, b) | Expr::Binary(_, a, b, _) => {
            if let Some(function) = index_function(expr) {
                found.functions.push(function);
            }
            walk_index(e, a, bound, found)?;
            walk_index(e, b, bound, found)
        }
        // A list literal is `Cons`/`Nil` applications: its elements and
        // spread tail are indices just as `Cons x xs`'s arguments are.
        Expr::List(items, _) => {
            for item in items {
                walk_index(e, item, bound, found)?;
            }
            Ok(())
        }
        Expr::Spread(list, _) => walk_index(e, list, bound, found),
        _ => walk_at(e, expr, bound, Position::Value, found),
    }
}

fn walk(
    e: &Elaborator,
    expr: &Expr,
    bound: &mut Vec<String>,
    is_type: bool,
    found: &mut Found,
) -> Result<()> {
    walk_at(
        e,
        expr,
        bound,
        if is_type {
            Position::Type
        } else {
            Position::Value
        },
        found,
    )
}

fn walk_at(
    e: &Elaborator,
    expr: &Expr,
    bound: &mut Vec<String>,
    position: Position,
    found: &mut Found,
) -> Result<()> {
    e.kernel.machine.budget.nesting(crate::check::PASS)?;
    let is_type = position == Position::Type;
    match expr {
        Expr::Var(name) => {
            let candidate = name.text.starts_with(|c: char| c.is_ascii_lowercase())
                && !bound.contains(&name.text)
                && !RESERVED.contains(&name.text.as_str());
            // A name of this module's, or an imported one, means that
            // declaration, which is worth a warning; a default name just
            // means it.
            let (module, unknown) = match e.resolve(&name.text) {
                Resolved::Found {
                    level: Level::Import | Level::Wildcard,
                    ..
                } => (true, false),
                Resolved::Found {
                    level: Level::Module,
                    key,
                    ..
                } => (e.unit.module.names.contains(key), false),
                Resolved::Missing => (false, true),
                _ => (false, false),
            };
            let position = match position {
                Position::Given if module => Position::Value,
                position => position,
            };
            if candidate && (module || unknown) {
                found.uses.push(Use {
                    name: name.clone(),
                    position,
                    module,
                    row_tail: false,
                });
            }
        }
        Expr::App(..) => {
            let mut args = Vec::new();
            let mut head = expr;
            while let Expr::App(f, a) = head {
                args.push(a.as_ref());
                head = f;
            }
            args.reverse();
            let params =
                (found.kind_of(head, bound)?).or_else(|| type_former(e, head, bound, is_type));
            // An unknown capitalised head (`NonEmptyList a`, not imported)
            // is most likely a type: its arguments count as types, so the
            // signature's error is the head's unknown name, not one at a
            // variable that only failed to bind because of it. The
            // signature is rejected either way, so no misspelling becomes
            // a parameter unnoticed. So with a type of this name that was
            // refused, whose own error is the one to mend.
            //
            // `Quot.lift f h q` and the language's other words come here
            // too, as no declaration has their names, but they are known, so
            // the signature isn't rejected for them. `Quot a r` is a type,
            // of a type and a value. The others are no types, so what they
            // are given binds nothing: a misspelling there is unknown.
            if params.is_none()
                && let Expr::Var(name) = head
                && name.text.starts_with(|c: char| c.is_ascii_uppercase())
                && !bound.contains(&name.text)
                && (matches!(e.resolve(&name.text), Resolved::Missing)
                    || matches!(e.named(&name.text), Some((Global::Failed, _))))
            {
                let word = RESERVED.contains(&name.text.as_str());
                for (i, arg) in args.into_iter().enumerate() {
                    let position = match arg {
                        _ if !word || name.text == "Quot" && i == 0 => Position::Type,
                        Expr::Var(_) if name.text == "Quot" => Position::ValueArg,
                        Expr::Var(_) => Position::Given,
                        _ => Position::Value,
                    };
                    walk_at(e, arg, bound, position, found)?;
                }
                return Ok(());
            }
            if params.is_none() {
                if is_type
                    && let Expr::Var(name) = head
                    && unknown_variable(e, name, bound)
                    && types_only(e, &args, bound, found)?
                {
                    found.heads.push((name.clone(), args.len()));
                }
                walk(e, head, bound, false, found)?;
            }
            // Each argument's parameter, filled as a call fills them
            // (docs/proposals/named-arguments.md §4.2): `(x := e)` takes the
            // explicit parameter named `x`, and a positional argument the
            // first one still free.
            let is_former = params.is_some();
            let params = params.unwrap_or_else(|| function_params(e, head, bound));
            let mut filled = vec![false; params.len()];
            for arg in args {
                let (param, arg) = match arg {
                    // Only an unknown name: a named alternative of the
                    // module's, `[ord := descending]`, is just that.
                    Expr::NamedArg(x, value, _, Bracket::Square)
                        if matches!(&**value, Expr::Var(v)
                            if matches!(e.resolve(&v.text), Resolved::Missing))
                            && auto_param(e, head, &x.text, bound) =>
                    {
                        walk_at(e, value, bound, Position::ValueArg, found)?;
                        continue;
                    }
                    Expr::NamedArg(x, value, _, Bracket::Round) => (
                        params
                            .iter()
                            .position(|(name, _)| name.as_deref() == Some(x.text.as_str())),
                        &**value,
                    ),
                    Expr::NamedArg(..) => (None, arg),
                    _ => (filled.iter().position(|f| !f), arg),
                };
                if let Some(k) = param {
                    filled[k] = true;
                }
                let position = match param.map(|k| &params[k].1) {
                    Some(Takes::Type) if is_former => Position::Type,
                    Some(Takes::Type) => Position::Given,
                    Some(Takes::Value) if is_former && matches!(arg, Expr::Var(_)) => {
                        Position::ValueArg
                    }
                    Some(Takes::Index) => {
                        walk_index(e, arg, bound, found)?;
                        continue;
                    }
                    Some(Takes::ValueOfBound(Some(ty))) => {
                        if let Expr::Var(name) = arg {
                            found.applied.push((name.clone(), ty.clone()));
                        }
                        Position::Value
                    }
                    _ => Position::Value,
                };
                walk_at(e, arg, bound, position, found)?;
            }
        }
        Expr::Pi { name, dom, cod, .. } => {
            walk(e, dom, bound, true, found)?;
            let before = bound.len();
            bound.push(name.text.clone());
            let kinds = found.kinds.len();
            if let Some(params) = written_kind(dom) {
                found.kinds.push((before, params));
            }
            walk(e, cod, bound, true, found)?;
            found.kinds.truncate(kinds);
            bound.truncate(before);
        }
        Expr::Arrow(a, b) => {
            walk(e, a, bound, true, found)?;
            walk(e, b, bound, true, found)?;
        }
        Expr::Lam(names, body, _) => {
            let before = bound.len();
            bound.extend(names.iter().map(|n| n.text.clone()));
            walk(e, body, bound, false, found)?;
            bound.truncate(before);
        }
        Expr::TypedLam(name, _, ty, body, _) => {
            walk(e, ty, bound, true, found)?;
            let before = bound.len();
            bound.push(name.text.clone());
            walk(e, body, bound, false, found)?;
            bound.truncate(before);
        }
        Expr::Binary(_, a, b, _) => {
            walk(e, a, bound, false, found)?;
            walk(e, b, bound, false, found)?;
        }
        Expr::If {
            binder,
            cond,
            then,
            otherwise,
            ..
        } => {
            // With a binder, the condition is a proposition: a type position.
            walk(e, cond, bound, binder.is_some(), found)?;
            let before = bound.len();
            bound.extend(binder.iter().map(|n| n.text.clone()));
            walk(e, then, bound, false, found)?;
            walk(e, otherwise, bound, false, found)?;
            bound.truncate(before);
        }
        // Whichever its reading, its binder is never a name to bind: below
        // a step it isn't in scope at all.
        Expr::IfLine {
            binder,
            cond,
            then,
            rest,
            ..
        } => {
            walk(e, cond, bound, binder.is_some(), found)?;
            let before = bound.len();
            bound.extend(binder.iter().map(|n| n.text.clone()));
            walk(e, then, bound, false, found)?;
            walk(e, rest, bound, false, found)?;
            bound.truncate(before);
        }
        Expr::Ann(x, ty, _) => {
            walk(e, x, bound, false, found)?;
            walk(e, ty, bound, true, found)?;
        }
        // The components are types or values, as the tuple is; auto-bound
        // names are only sought where it is a type.
        Expr::Tuple(a, b, _) => {
            let position = match position {
                Position::Type | Position::Given => position,
                _ => Position::Value,
            };
            walk_at(e, a, bound, position, found)?;
            walk_at(e, b, bound, position, found)?;
        }
        Expr::Spread(list, _) => walk(e, list, bound, false, found)?,
        Expr::List(items, _) => {
            for item in items {
                walk(e, item, bound, false, found)?;
            }
        }
        Expr::Record { base, fields, .. } => {
            if let Some(base) = base {
                walk(e, base, bound, false, found)?;
            }
            for (_, value) in fields {
                walk(e, value, bound, false, found)?;
            }
        }
        Expr::CtorFields { base, fields, .. } => {
            if let Some(base) = base {
                walk(e, base, bound, false, found)?;
            }
            for (_, value) in fields {
                walk(e, value, bound, false, found)?;
            }
        }
        Expr::Field(x, _, _) => walk(e, x, bound, false, found)?,
        Expr::Omega { facts, .. } | Expr::Ring { facts, .. } => {
            for fact in facts {
                walk(e, fact, bound, false, found)?;
            }
        }
        Expr::Cases { body, .. } => {
            if let Some(body) = body {
                walk(e, body, bound, false, found)?;
            }
        }
        Expr::Walk(w) => {
            for item in w.items.iter().chain(&w.body) {
                walk(e, item, bound, false, found)?;
            }
        }
        Expr::Facts(f) => {
            for item in f.items.iter().chain(&f.body) {
                walk(e, item, bound, false, found)?;
            }
        }
        Expr::Calc { first, steps, .. } => {
            walk(e, first, bound, false, found)?;
            for step in steps {
                walk(e, &step.rhs, bound, false, found)?;
                if let Some(proof) = &step.proof {
                    walk(e, proof, bound, false, found)?;
                }
            }
        }
        Expr::Rewrite {
            rules,
            target,
            body,
            ..
        } => {
            for rule in rules {
                walk(e, &rule.proof, bound, false, found)?;
            }
            if let Some(target) = target {
                walk(e, target, bound, false, found)?;
            }
            if let Some(body) = body {
                walk(e, body, bound, false, found)?;
            }
        }
        Expr::NamedArg(_, value, _, Bracket::Square) => {
            walk_at(e, value, bound, Position::Given, found)?
        }
        Expr::NamedArg(_, value, _, _) => walk(e, value, bound, false, found)?,
        Expr::Neg(x, _, _) | Expr::Bracketed(x, _) | Expr::Interpolated(x, _) => {
            walk(e, x, bound, false, found)?
        }
        Expr::Num(..)
        | Expr::Float(..)
        | Expr::Char(..)
        | Expr::Str(..)
        | Expr::Include(..)
        | Expr::Type(..)
        | Expr::Prop(_)
        | Expr::Hole(_)
        | Expr::Goal(_)
        | Expr::Missing(_)
        | Expr::Unit(_) => {}
        // `{State s | e} b`: `e` is a row variable, bound like a type.
        Expr::Effect(row, ty) => {
            for ability in &row.abilities {
                walk(e, ability, bound, true, found)?;
            }
            if let Some(tail) = &row.tail
                && !row.open_tail()
            {
                let before = found.uses.len();
                walk(e, &Expr::Var(tail.clone()), bound, true, found)?;
                let partial = row
                    .abilities
                    .iter()
                    .any(|a| matches!(a, Expr::Var(n) if n.text == "Partial"));
                if !partial {
                    for u in &mut found.uses[before..] {
                        u.row_tail = true;
                    }
                }
            }
            walk(e, ty, bound, true, found)?;
        }
        Expr::Let {
            name,
            ty,
            value,
            body,
            ..
        } => {
            if let Some(ty) = ty {
                walk(e, ty, bound, true, found)?;
            }
            walk(e, value, bound, false, found)?;
            bound.push(name.text.clone());
            walk(e, body, bound, false, found)?;
            bound.pop();
        }
        Expr::LocalDefs { defs, body, .. } => {
            let before = bound.len();
            for def in defs {
                if let stitchwort_syntax::ast::Decl::Signature { name, .. } = &def.signature {
                    bound.push(name.text.clone());
                }
            }
            walk(e, body, bound, false, found)?;
            bound.truncate(before);
        }
        Expr::Seq(a, b) | Expr::Pipe(a, b) => {
            walk(e, a, bound, false, found)?;
            walk(e, b, bound, false, found)?;
        }
        Expr::Match {
            scrutinees, alts, ..
        } => {
            for s in scrutinees {
                walk(e, &s.expr, bound, false, found)?;
            }
            for alt in alts {
                let before = bound.len();
                for p in &alt.patterns {
                    pattern_vars(p, bound);
                }
                if let Some(guard) = &alt.guard {
                    walk(e, &guard.cond, bound, false, found)?;
                    bound.extend(guard.binder.iter().map(|h| h.text.clone()));
                }
                if let Some(body) = &alt.body {
                    walk(e, body, bound, false, found)?;
                }
                bound.truncate(before);
            }
        }
        Expr::Induct { call, alts, .. } => {
            walk(e, call, bound, false, found)?;
            for alt in alts {
                let before = bound.len();
                bound.extend(alt.binders.iter().map(|b| b.text.clone()));
                walk(e, &alt.body, bound, false, found)?;
                bound.truncate(before);
            }
        }
        Expr::Handle { body, clauses, .. }
        | Expr::Reify {
            thunk: body,
            clauses,
            ..
        } => {
            walk(e, body, bound, false, found)?;
            for clause in clauses {
                let before = bound.len();
                let body = match clause {
                    stitchwort_syntax::ast::Clause::Return { var, body } => {
                        bound.push(var.text.clone());
                        body
                    }
                    stitchwort_syntax::ast::Clause::Op { arg, k, body, .. } => {
                        pattern_vars(arg, bound);
                        bound.push(k.text.clone());
                        body
                    }
                };
                walk(e, body, bound, false, found)?;
                bound.truncate(before);
            }
        }
    }
    Ok(())
}

/// The variables a pattern binds, pushed onto `out`.
pub(crate) fn pattern_vars(pattern: &stitchwort_syntax::ast::Pattern, out: &mut Vec<String>) {
    use stitchwort_syntax::ast::Pattern;
    match pattern {
        Pattern::Var(x) | Pattern::TextRest(x) => out.push(x.text.clone()),
        Pattern::Prefix { rest, .. } => pattern_vars(rest, out),
        Pattern::Ctor(_, args, _) => args.iter().for_each(|p| pattern_vars(p, out)),
        Pattern::Tuple(a, b, _) => {
            pattern_vars(a, out);
            pattern_vars(b, out);
        }
        Pattern::Cons(a, b, _) => {
            pattern_vars(a, out);
            pattern_vars(b, out);
        }
        Pattern::Record { fields, .. } | Pattern::CtorFields { fields, .. } => {
            fields.iter().for_each(|(_, p)| pattern_vars(p, out))
        }
        Pattern::Named(_, p, _) => pattern_vars(p, out),
        Pattern::Or(alternatives, _) => alternatives.iter().for_each(|p| pattern_vars(p, out)),
        Pattern::Wildcard(_)
        | Pattern::Absurd(_)
        | Pattern::Num(..)
        | Pattern::NegNum(..)
        | Pattern::Char(..)
        | Pattern::Text(..)
        | Pattern::Nil(_) => {}
    }
}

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
//!
//! **A name of an arm that is a plain value.** The type a field is declared
//! with has its data type's parameters in it, so `hold` in
//! `match (holdById id).first.means way db with | Some hold => …` has a
//! stand-in for its type, and so would be taken for a computation that may
//! have to be run: every proof that failed under such a `match` was checked
//! a second time, both ways at each `match` (SW-8766). So where an arm leaves
//! such a name, the type matched is read once more with the parameters that
//! the receivers of its dot calls tell ([`filled_type_of`]). That is used
//! for one thing: a name found to be of a data type known in full, with no
//! computation in it, performs nothing alone ([`Binding::plain`]). So are
//! the two halves of a proof of `p ∧ q`, whatever `p` and `q` are. And the
//! type is kept ([`Binding::filled`]), so that a field or a method of such a
//! name, `row.pieces`, is known to perform nothing where what it gives is a
//! plain value too ([`plain_field`]); a proof that says `pieces > row.pieces`
//! again, as the program does, was checked a second time for that alone
//! (SW-8809).
//!
//! **What a type was read through.** The memo ([`crate::performs_memo`])
//! reuses an answer once a name the walk went past is in the context, unless
//! the answer read it. An answer can depend on a name it doesn't read:
//!
//! ```text
//! let start := reader 1        -- `reader` has a second parameter, with a default
//! let fed := start.feed bytes
//! fed.closed.map f
//! ```
//!
//! The type of `start` can't be read off, so neither can that of `fed`, nor
//! what the last line calls; with `start` in the context both can. So each
//! name keeps its *roots*: the names whose type was not known in full when its
//! own was read through them, itself included if its own isn't. A read of
//! the name is a read of them ([`note_read`]). A name whose type is known in
//! full has in the context the type it was given here, so one read through it
//! alone has no roots, and a long block of such `let`s is still walked once.

use std::cell::RefCell;

use stitchwort_core::collections::HashMap;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, conv, force};
use stitchwort_core::{DataId, Term, Value};
use stitchwort_syntax::ast::{
    BinOp, Bracket, Decl, Expr, LocalDef, Name, NodeKey, Pattern, Scrutinee,
};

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

/// What judging a bound value has answered so far. Without it a chain of
/// `let`s each using the last twice is judged in time doubling with its
/// length.
type Verdicts = Vec<Verdict>;

struct Verdict {
    /// Given this many explicit arguments.
    explicit: usize,
    performs: bool,
    /// The names that judging it read, for the memo.
    read: Names,
}

struct Binding {
    name: String,
    known: Known,
    /// Its type, where it can be read off ([`type_of`]).
    ty: Option<Value>,
    /// What that was read through (the module doc).
    roots: Names,
    verdicts: Verdicts,
    /// Whether it is known to be a proof or a value with no computation in
    /// it, though `ty` doesn't say (the module doc).
    plain: bool,
    /// The type of such a value: the one it has once it is in the context.
    filled: Option<Value>,
    /// What [`filled_type_of`] found for the dot calls on such a value.
    calls: HashMap<(NodeKey, usize), FilledCall>,
}

/// The filled in type of a dot call, by the call and how many explicit
/// arguments it is given, so that a chain is gone down once and not from each
/// of its calls.
#[derive(Clone)]
struct FilledCall {
    ty: Option<Value>,
    /// The names that finding it read, and their roots.
    names: Names,
    roots: Names,
    numeral: bool,
}

/// A few names, by their hashes.
#[derive(Clone, Default)]
struct Names {
    hashes: Vec<u64>,
    /// Whether it may be any name: there were more than [`MOST_NAMES`], or
    /// the memo answered ([`note_hit`]).
    any: bool,
}

/// Every read of a name with roots notes each of them.
const MOST_NAMES: usize = 32;

impl Names {
    fn add(&mut self, hash: u64) {
        if self.any || self.hashes.contains(&hash) {
            return;
        }
        if self.hashes.len() == MOST_NAMES {
            return self.widen();
        }
        self.hashes.push(hash);
    }

    /// Makes it any name.
    fn widen(&mut self) {
        self.any = true;
        self.hashes.clear();
    }

    fn add_all(&mut self, other: &Names) {
        if other.any {
            self.widen();
        }
        for hash in &other.hashes {
            self.add(*hash);
        }
    }

    /// Notes for the memo that these are read.
    fn note(&self, cx: &Ctx) {
        if self.any {
            crate::performs_memo::read_all(cx);
        }
        for hash in &self.hashes {
            crate::performs_memo::read_bound(cx, *hash);
        }
    }
}

/// What was read of the names in the list while something was worked out.
#[derive(Default)]
struct Reading {
    /// Every name read.
    names: Names,
    /// The roots of those.
    roots: Names,
    /// Whether a number literal was given the type it defaults to.
    numeral: bool,
}

/// A type read off by [`read_type`].
#[derive(Clone, Default)]
pub(crate) struct ReadType {
    ty: Option<Value>,
    roots: Names,
    /// Whether a name of this type may have another in the context for all
    /// that the type says: the literal's it was read from isn't settled yet.
    numeral: bool,
}

impl ReadType {
    /// The type of a part of what this is the type of, read off this.
    fn part(&self, ty: Option<Value>) -> ReadType {
        ReadType { ty, ..self.clone() }
    }
}

thread_local! {
    /// The names gone past in the walk in progress, innermost last.
    static NAMES: RefCell<Vec<Binding>> = const { RefCell::new(Vec::new()) };
    /// The [`reading`]s in progress, innermost last.
    static READING: RefCell<Vec<Reading>> = const { RefCell::new(Vec::new()) };
}

/// `f`, and what it read of the names in the list.
fn reading<T>(f: impl FnOnce() -> Result<T>) -> Result<(T, Reading)> {
    READING.with_borrow_mut(|all| all.push(Reading::default()));
    let found = f();
    let read = READING.with_borrow_mut(|all| {
        let read = all.pop().unwrap_or_default();
        if let Some(around) = all.last_mut() {
            around.names.add_all(&read.names);
            around.roots.add_all(&read.roots);
            around.numeral |= read.numeral;
        }
        read
    });
    Ok((found?, read))
}

/// Notes an answer found in the memo, which doesn't say what names it read.
pub(crate) fn note_hit() {
    READING.with_borrow_mut(|all| {
        if let Some(read) = all.last_mut() {
            read.names.widen();
            read.roots.widen();
        }
    });
}

/// Notes that a number literal was given the type it defaults to.
pub(crate) fn note_numeral() {
    READING.with_borrow_mut(|all| {
        if let Some(read) = all.last_mut() {
            read.numeral = true;
        }
    });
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

/// Goes past a binding of `name`, of the type `read` if that was read off.
pub(crate) fn push(cx: &Ctx, name: &str, known: Known, read: ReadType) -> Result<()> {
    let ReadType {
        ty,
        mut roots,
        numeral,
    } = read;
    let settled = match (&known, &ty) {
        // Another name's roots are its own.
        (Known::Proof | Known::Name(_), _) => true,
        (Known::Written(written), _) => match crate::dot::written_type_value(cx, written)? {
            Some(ty) => known_in_full(cx, ty)?,
            None => false,
        },
        (_, Some(ty)) => !numeral && known_in_full(cx, ty.clone())?,
        (_, None) => false,
    };
    if !settled {
        roots.add(crate::check::name_hash(name));
    }
    NAMES.with_borrow_mut(|names| {
        names.push(Binding {
            name: name.to_string(),
            known,
            ty,
            roots,
            verdicts: Vec::new(),
            plain: false,
            filled: None,
            calls: HashMap::default(),
        })
    });
    Ok(())
}

/// Whether `ty`, a type read off, is a data type with all its arguments, none
/// of which has a stand-in or an unknown in it.
fn known_in_full(cx: &Ctx, ty: Value) -> Result<bool> {
    let mut left = vec![ty];
    while let Some(value) = left.pop() {
        match force(&cx.g(), value)? {
            Value::Data(d, args) => {
                let data = cx.g().data(d);
                if args.len() != data.params().len() + data.indices().len() {
                    return Ok(false);
                }
                left.extend(args.iter().cloned());
            }
            Value::Ctor(_, _, fields) => left.extend(fields.iter().cloned()),
            Value::Sort(_) | Value::Nat(_) | Value::Chars(_) => {}
            Value::Neutral(Head::Var(level, ..), spine)
                if level < cx.level() && spine.is_empty() => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// Goes past `let name: written := value`.
pub(crate) fn push_let(cx: &Ctx, name: &str, written: Option<&Expr>, value: &Expr) -> Result<()> {
    let (known, read) = match written {
        Some(written) => (Known::Written(written.clone()), ReadType::default()),
        None => match known_of(value) {
            known @ Known::Name(_) => (known, ReadType::default()),
            known => (known, read_type(cx, value)?),
        },
    };
    push(cx, name, known, read)
}

/// Goes past an arm's `patterns`, which match the values of `scrutinees`, of
/// `types`.
pub(crate) fn push_patterns(
    cx: &Ctx,
    patterns: &[Pattern],
    scrutinees: &[Scrutinee],
    types: &[ReadType],
) -> Result<()> {
    for (i, pattern) in patterns.iter().enumerate() {
        let first = NAMES.with_borrow(Vec::len);
        push_pattern(cx, pattern, types.get(i).cloned().unwrap_or_default())?;
        if let Some(scrutinee) = scrutinees.get(i)
            && some_type_unread(cx, first)?
        {
            note_plain(cx, pattern, &scrutinee.expr, first)?;
        }
    }
    Ok(())
}

/// Whether the type of a name gone past since there were `first` isn't known.
fn some_type_unread(cx: &Ctx, first: usize) -> Result<bool> {
    let types: Vec<_> = NAMES.with_borrow(|names| {
        let since = names[first..].iter();
        since.map(|b| b.ty.clone()).collect()
    });
    for ty in types {
        let known = match ty {
            Some(ty) => !stands_in(cx, &ty)?,
            None => false,
        };
        if !known {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Notes which of the names of `pattern`, those from `first` on, are plain
/// values ([`Binding::plain`]), by the type of `scrutinee` filled in.
#[inline(never)]
fn note_plain(cx: &Ctx, pattern: &Pattern, scrutinee: &Expr, first: usize) -> Result<()> {
    let (ty, read) = reading(|| filled_type_of(cx, scrutinee))?;
    // Only a type that is the same in the context.
    if ty.is_none() || read.numeral || read.roots.any || !read.roots.hashes.is_empty() {
        return Ok(());
    }
    // The same names again, in the same order, with the types this gives.
    let mark = Mark::new();
    let again = mark.0;
    let filled = ReadType {
        ty,
        ..ReadType::default()
    };
    push_pattern(cx, pattern, filled)?;
    let found = NAMES.with_borrow_mut(|names| names.split_off(again));
    let mut plain = Vec::with_capacity(found.len());
    for binding in found {
        plain.push(match (binding.known, binding.ty) {
            (Known::Proof, _) => (true, None),
            (_, Some(ty)) if is_plain(cx, &ty)? => (true, Some(ty)),
            _ => (false, None),
        });
    }
    NAMES.with_borrow_mut(|names| {
        for (binding, (plain, filled)) in names[first..].iter_mut().zip(plain) {
            binding.plain = plain;
            binding.filled = filled;
        }
    });
    Ok(())
}

/// Whether `ty`, a type read off, is a data type known in full with no
/// computation in it.
fn is_plain(cx: &Ctx, ty: &Value) -> Result<bool> {
    Ok(known_in_full(cx, ty.clone())? && !effects::holds_computation(cx, ty)?)
}

/// Whether `recv.field`, given `explicit` arguments, is known to give a plain
/// value and to perform nothing, where the type of `recv` can't be read off
/// but can be filled in ([`Binding::filled`]), or `recv` is arithmetic
/// ([`operation_type`]).
///
/// Asked at each call of a chain whose type can't be read off, so a chain that
/// doesn't start at such a name is answered before any type is looked up
/// (SW-8871).
#[inline(never)]
pub(crate) fn plain_field(cx: &Ctx, recv: &Expr, field: &Name, explicit: usize) -> Result<bool> {
    let receiver = match filled_root(recv) {
        Some(_) => filled_type_of(cx, recv)?,
        None => operation_type(cx, recv)?,
    };
    let Some(receiver) = receiver else {
        return Ok(false);
    };
    Ok(match filled_field(cx, recv, field, explicit, receiver)? {
        Some(ty) => is_plain(cx, &ty)?,
        None => false,
    })
}

/// The type of `a + b`, `a - b` or `a * b`, which is that of both sides
/// (`Add.add`, `Sub.sub` and `Mul.mul` are of `a → a → a`), where it can be read
/// off both, or off one beside a number: `Int` for the receiver of
/// `(b - c).toNat` (SW-9428). `None` for any other expression.
fn operation_type(cx: &Ctx, expr: &Expr) -> Result<Option<Value>> {
    // Depth: operators and brackets, whose nesting the parser limits.
    let (a, b) = match expr {
        Expr::Bracketed(inner, _) => return operation_type(cx, inner),
        Expr::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul, a, b, _) => (a, b),
        _ => return Ok(None),
    };
    let side = |side: &Expr| -> Result<ReadType> {
        Ok(match operation_type(cx, side)? {
            Some(ty) => ReadType {
                ty: Some(ty),
                ..ReadType::default()
            },
            None => read_type(cx, side)?,
        })
    };
    let (a, b) = (side(a)?, side(b)?);
    Ok(match (a.ty, b.ty) {
        (Some(ty), Some(_)) if b.numeral && !a.numeral => Some(ty),
        (Some(_), Some(ty)) if a.numeral && !b.numeral => Some(ty),
        (Some(ty), Some(other)) if conv(&cx.g(), cx.level(), &ty, &other)? => Some(ty),
        _ => None,
    })
}

/// The type of `recv.field` given `explicit` arguments, for a `recv` of the
/// type `receiver`, if that is a plain value's and the call performs nothing.
fn filled_field(
    cx: &Ctx,
    recv: &Expr,
    field: &Name,
    explicit: usize,
    receiver: Value,
) -> Result<Option<Value>> {
    if !is_plain(cx, &receiver)? {
        return Ok(None);
    }
    let Some(id) = crate::dot::target_on(cx, recv, field, receiver.clone()) else {
        return Ok(None);
    };
    let ty = crate::kernel::def_ty(&cx.g(), id)?;
    // One with parameter defaults may be given more than is written.
    if crate::defaults::of_head(cx, &Term::Def(id)).is_some()
        || !effects::gives_value(cx, ty.clone(), explicit + 1)?
    {
        return Ok(None);
    }
    effects::given_to(cx, ty, explicit + 1, Some(receiver))
}

/// [`type_of`], with the parameters of a dot call's type that its receiver's
/// type tells in their places.
fn filled_type_of(cx: &Ctx, expr: &Expr) -> Result<Option<Value>> {
    // Depth: brackets and receivers (through `filled_call`), whose nesting the
    // parser limits.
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
    match head {
        Expr::Bracketed(inner, _) if explicit == 0 => filled_type_of(cx, inner),
        Expr::Var(name)
            if explicit == 0
                && let Some(filled) = filled_name(cx, &name.text) =>
        {
            Ok(Some(filled))
        }
        Expr::Field(recv, field, id) if crate::dot::helper(cx, recv, field).is_none() => {
            let Some(root) = filled_root(recv) else {
                return filled_call(cx, recv, field, explicit);
            };
            let call = (id.key(), explicit);
            if let Some(found) = NAMES.with_borrow(|names| names[root].calls.get(&call).cloned()) {
                note_names(cx, &found.names, &found.roots);
                if found.numeral {
                    note_numeral();
                }
                return Ok(found.ty);
            }
            let (ty, read) = reading(|| filled_call(cx, recv, field, explicit))?;
            let found = FilledCall {
                ty: ty.clone(),
                names: read.names,
                roots: read.roots,
                numeral: read.numeral,
            };
            NAMES.with_borrow_mut(|names| names[root].calls.insert(call, found));
            Ok(ty)
        }
        _ => type_of(cx, expr),
    }
}

/// [`filled_type_of`] for the call `recv.field` given `explicit` arguments.
fn filled_call(cx: &Ctx, recv: &Expr, field: &Name, explicit: usize) -> Result<Option<Value>> {
    let target = crate::dot::target(cx, recv, field)?;
    let receiver = filled_type_of(cx, recv)?;
    match (target, receiver) {
        (Some(id), receiver) => {
            let ty = crate::kernel::def_ty(&cx.g(), id)?;
            effects::given_to(cx, ty, explicit + 1, receiver)
        }
        (None, Some(receiver)) => filled_field(cx, recv, field, explicit, receiver),
        (None, None) => Ok(None),
    }
}

/// The place in the list of the name that the chain of dot calls `expr`
/// starts at, if its type is only filled in ([`Binding::filled`]).
fn filled_root(expr: &Expr) -> Option<usize> {
    let mut at = expr;
    let name = loop {
        at = match at {
            Expr::App(inner, _) | Expr::Bracketed(inner, _) | Expr::Field(inner, ..) => inner,
            Expr::Var(name) => break name,
            _ => return None,
        };
    };
    NAMES.with_borrow(|names| {
        let at = names.iter().rposition(|b| b.name == name.text)?;
        names[at].filled.is_some().then_some(at)
    })
}

/// The type of the bound `name` where only filling it in tells
/// ([`Binding::filled`]). The name has that type once it is in the context, so
/// what is read off it has no roots; but the name itself is read.
fn filled_name(cx: &Ctx, name: &str) -> Option<Value> {
    let filled = NAMES.with_borrow(|names| {
        let binding = names.iter().rfind(|b| b.name == name)?;
        binding.filled.clone()
    })?;
    let mut read = Names::default();
    read.add(crate::check::name_hash(name));
    note_names(cx, &read, &Names::default());
    Some(filled)
}

/// Goes past the variables of `pattern`, which matches a value of the type
/// `read` if that is known: each has the type of the field it matches.
fn push_pattern(cx: &Ctx, pattern: &Pattern, read: ReadType) -> Result<()> {
    let ty = match read.ty.clone() {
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
        Pattern::Var(name) => push(cx, &name.text, Known::Unknown, read.part(ty))?,
        Pattern::TextRest(name) => push(cx, &name.text, Known::Unknown, read.part(None))?,
        Pattern::Prefix { rest, .. } => push_pattern(cx, rest, read.part(ty))?,
        Pattern::Named(_, p, _) => push_pattern(cx, p, read.part(None))?,
        // Each alternative binds the same names, where a type may differ.
        Pattern::Or(alternatives, _) => {
            for p in alternatives {
                push_pattern(cx, p, read.part(None))?;
            }
        }
        // Each half is a proof.
        Pattern::Tuple(a, b, _) if param(Builtin::And, 0).is_some() => {
            for (i, half) in [a, b].into_iter().enumerate() {
                match &**half {
                    Pattern::Var(name) => {
                        push(cx, &name.text, Known::Proof, ReadType::default())?;
                    }
                    half => push_pattern(cx, half, read.part(param(Builtin::And, i)))?,
                }
            }
        }
        Pattern::Tuple(a, b, _) => {
            push_pattern(cx, a, read.part(param(Builtin::Pair, 0)))?;
            push_pattern(cx, b, read.part(param(Builtin::Pair, 1)))?;
        }
        Pattern::Cons(first, rest, _) => {
            push_pattern(cx, first, read.part(param(Builtin::List, 0)))?;
            push_pattern(cx, rest, read.part(ty.clone()))?;
        }
        Pattern::Ctor(name, args, _) => {
            let slots = match cx.e.ctor_in_value(&name.text) {
                Some((d, c)) => fields(d, c)?,
                None => Vec::new(),
            };
            let mut explicit = slots.into_iter().filter(|s| s.explicit);
            for arg in args {
                push_pattern(cx, arg, read.part(explicit.next().map(|s| s.ty)))?;
            }
        }
        Pattern::Record { fields: given, .. } => {
            let slots = match &ty {
                Some(Value::Data(d, _)) if cx.g().data(*d).ctors().len() == 1 => fields(*d, 0)?,
                _ => Vec::new(),
            };
            push_fields(cx, given, &slots, &read)?;
        }
        Pattern::CtorFields {
            ctor,
            fields: given,
            ..
        } => {
            let slots = match cx.e.ctor_in_value(&ctor.text) {
                Some((d, c)) => fields(d, c)?,
                None => Vec::new(),
            };
            push_fields(cx, given, &slots, &read)?;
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

fn push_fields(
    cx: &Ctx,
    given: &[(Name, Pattern)],
    slots: &[ParamSlot],
    read: &ReadType,
) -> Result<()> {
    for (name, pattern) in given {
        let slot = slots.iter().find(|s| *s.name == *name.text);
        push_pattern(cx, pattern, read.part(slot.map(|s| s.ty.clone())))?;
    }
    Ok(())
}

/// Goes past the equations a `match` names, `h` in `match h: x with`.
pub(crate) fn push_equations(cx: &Ctx, scrutinees: &[Scrutinee]) -> Result<()> {
    for name in scrutinees.iter().filter_map(|s| s.name.as_ref()) {
        push(cx, &name.text, Known::Proof, ReadType::default())?;
    }
    Ok(())
}

/// Goes past a block's local definitions.
pub(crate) fn push_definitions(cx: &Ctx, defs: &[LocalDef]) -> Result<()> {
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
        push(cx, &name.text, known, ReadType::default())?;
    }
    Ok(())
}

/// Whether `ty`, a type read off, is a stand-in for one that isn't known
/// (the module doc).
pub(crate) fn stands_in(cx: &Ctx, ty: &Value) -> Result<bool> {
    Ok(matches!(
        force(&cx.g(), ty.clone())?,
        Value::Neutral(Head::Var(level, ..), _) if level >= cx.level()
    ))
}

/// The type of `expr`'s value ([`type_of`]), with what it was read through.
pub(crate) fn read_type(cx: &Ctx, expr: &Expr) -> Result<ReadType> {
    let (ty, read) = reading(|| type_of(cx, expr))?;
    Ok(ReadType {
        ty,
        roots: read.roots,
        numeral: read.numeral,
    })
}

/// The type of `expr`'s value, what it returns if it performs, where that
/// can be read off without elaborating it: a variable's, a call's by the
/// type of its function, a pair's, or that of a receiver of dot notation.
fn type_of(cx: &Ctx, expr: &Expr) -> Result<Option<Value>> {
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
                HeadType::Method(recv, field) => match crate::dot::target(cx, &recv, &field)? {
                    Some(id) => {
                        explicit += 1;
                        Some(crate::kernel::def_ty(&cx.g(), id)?)
                    }
                    None => None,
                },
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

/// The type of `value`, which failed, where the function it calls or the name
/// it is says that by itself: a data type, known in full. Not one that is
/// written by another name, which may have methods of its own.
pub(crate) fn type_of_failed(cx: &Ctx, value: &Expr) -> Result<Option<Value>> {
    let mut value = value;
    while let Expr::Bracketed(inner, _) = value {
        value = inner;
    }
    // Of an `if` or a `match` the wrong branch may be the one that is read.
    if !matches!(value, Expr::Var(_) | Expr::App(..) | Expr::Field(..)) {
        return Ok(None);
    }
    let _names = Mark::new();
    let (ty, read) = reading(|| filled_type_of(cx, value))?;
    Ok(match ty {
        Some(ty @ Value::Data(..)) if !read.numeral && is_plain(cx, &ty)? => Some(ty),
        _ => None,
    })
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
    /// [`Binding::plain`].
    pub(crate) plain: bool,
}

/// Notes, for the memo, a read of a bound name that matters: it is asked
/// about again once it is in the context, where the answer may be another.
/// So are the names it stands for, and the roots of what it is bound to (the
/// module doc).
pub(crate) fn note_read(cx: &Ctx, name: &str) {
    let mut read = Reading::default();
    NAMES.with_borrow(|names| {
        let mut wanted = name;
        let mut below = names.len();
        while let Some(at) = names[..below].iter().rposition(|b| b.name == wanted) {
            read.names.add(crate::check::name_hash(wanted));
            read.roots.add_all(&names[at].roots);
            let Known::Name(target) = &names[at].known else {
                break;
            };
            wanted = target;
            below = at;
        }
    });
    read.names.add_all(&read.roots);
    note_names(cx, &read.names, &read.roots);
}

/// Notes a use of the name bound at `at` alone, which performs nothing as far
/// as its type is known: once a root of it is in the context, its type may
/// turn out a computation's. When the name itself is, its type is looked at
/// ([`crate::effects::inert_binding_type`]).
pub(crate) fn note_alone(cx: &Ctx, at: usize) {
    let roots = NAMES.with_borrow(|names| {
        let binding = &names[at];
        let mut roots = binding.roots.clone();
        let own = crate::check::name_hash(&binding.name);
        roots.hashes.retain(|hash| *hash != own);
        roots
    });
    note_names(cx, &roots, &roots);
}

/// Notes that `names`, of which `roots` are roots, are read.
fn note_names(cx: &Ctx, names: &Names, roots: &Names) {
    names.note(cx);
    READING.with_borrow_mut(|all| {
        if let Some(read) = all.last_mut() {
            read.names.add_all(names);
            read.roots.add_all(roots);
        }
    });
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
                        plain: names[at].plain,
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
/// with only the names it could see in the list. Remembered, with what it
/// read, which each use of it reads again.
///
/// A value's free names mean what they do where it is judged, except those
/// bound since.
pub(crate) fn verdict(
    cx: &Ctx,
    at: usize,
    explicit: usize,
    judge: impl FnOnce() -> Result<bool>,
) -> Result<bool> {
    let known = NAMES.with_borrow(|names| {
        (names[at].verdicts.iter())
            .find(|v| v.explicit == explicit)
            .map(|v| (v.performs, v.read.clone()))
    });
    if let Some((performs, read)) = known {
        note_names(cx, &read, &read);
        return Ok(performs);
    }
    let since = NAMES.with_borrow_mut(|names| names.split_off(at));
    let judged = reading(judge);
    NAMES.with_borrow_mut(|names| names.extend(since));
    let (performs, read) = judged?;
    let verdict = Verdict {
        explicit,
        performs,
        read: read.names,
    };
    NAMES.with_borrow_mut(|names| names[at].verdicts.push(verdict));
    Ok(performs)
}

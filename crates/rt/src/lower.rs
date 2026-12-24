//! Lowering checked core terms to the erased IR ([`crate::ir`]).
//!
//! Erasure follows the JS backend exactly, through the decisions both share
//! ([`crate::erasure`], [`crate::natives`]): the same parameters, fields and
//! `let`s are erased, the same definitions are native, and a program uses
//! the same definitions. Like the JS generator, lowering recurses over a
//! definition's body, so each level checks there's stack left first.

use std::cell::OnceCell;
use std::rc::Rc;
use stitchwort_core::ProofMark;

use num_bigint::BigInt;
use stitchwort_core::collections::HashMap;
use stitchwort_core::determined::{Rebuild, Replay, ctor_determined};
use stitchwort_core::native::Native;
use stitchwort_core::registry::Builtin;
use stitchwort_core::term::{Branch, NumArm};
use stitchwort_core::{BigUint, DataId, DefId, Ev, Icit, Limits, QuotForm, Sort, Term};
use stitchwort_syntax::Diagnostic;

use crate::cells;
use crate::clauses::Classifier;
use crate::dispatch::{Dispatch, Step};
use crate::effect::{Carrier, EffectNatives, EffectOp, Forwards};
use crate::erasure::{
    DefShape, def_shape, is_done_continuation, nat_shape, stored_count, stored_fields, text_literal,
};
use crate::fusion::{Fused, StateFusion};
use crate::hoist::SigMaps;
use crate::ir::{
    Arm, Body, CtorInfo, Expr, Global, GlobalId, GlobalKind, Lambda, LambdaId, Lit, MainRow,
    MatchKind, PrimOp, Program, Reuse, Shapes, Slot, TypeId, TypeInfo,
};
use crate::natives::{
    ArrayNative, BytesNative, FinNative, FloatPrim, IntNative, Representation, TextNative,
    bind_array, bind_bytes, fin_natives,
};
use crate::opt::{Types, optimize};
use crate::specialise::{self, RowConstant, Specialiser, Variant};

type Result<T> = std::result::Result<T, Diagnostic>;

const PASS: &str = "runtime lowering pass";

fn internal(message: impl Into<String>) -> Diagnostic {
    Diagnostic::error("E-RUNTIME", format!("internal error: {}", message.into()))
}

/// Lowers the program that runs `main`: the closed term of type
/// `{IO, Partial} ()`, with `Fail` in the row as `row` says
/// ([`MainRow`]), that `stitchwort run` runs (`Main`'s term and row in the
/// driver), with every definition it uses. Uses at most
/// `limits.stack` bytes of stack: a definition nested too deeply for that
/// is an `E-RESOURCE` error. With `STITCHWORT_DUMP_IR_RAW=<definitions>` set,
/// writes the definitions it asks for, as the program is printed, to standard
/// error before the optimiser passes run ([`crate::pretty`]): comma-separated
/// names, last parts, or `*` patterns.
pub fn lower_main(g: &Ev, limits: Limits, main: &Term, row: MainRow) -> Result<Program> {
    if row.fail && g.env.registry().loaded_data(Builtin::Fail).is_none() {
        return Err(internal("a `main` that may fail, with `Fail` not loaded"));
    }
    let mut program = lower_program(g, limits, main)?;
    program.main_row = row;
    Ok(program)
}

/// Lowers global `id` and every definition it uses; the program's entry is
/// `id`'s value. For tests and debugging.
pub fn lower_global(g: &Ev, limits: Limits, id: DefId) -> Result<Program> {
    lower_program(g, limits, &Term::Def(id))
}

/// Lowers the definitions `ids` and every definition they use, with no
/// entry (it's `erased`). For tests that lower everything a program has.
pub fn lower_definitions(g: &Ev, limits: Limits, ids: &[DefId]) -> Result<Program> {
    lower_roots(g, limits, ids.to_vec(), &Term::Refl)
}

fn lower_program(g: &Ev, limits: Limits, entry: &Term) -> Result<Program> {
    // The definitions the entry uses are found by scanning it, which sees
    // which of its calls are at the empty row.
    lower_roots(g, limits, Vec::new(), entry)
}

/// What a program reaches that runs as code of the runtime's own, not as
/// its checked definitions: what `stitchwort audit` lists.
#[derive(Default)]
pub struct Reached {
    /// The definitions the runtime replaces with native code, each with the
    /// kind of thing it is, in declaration order.
    pub natives: Vec<(DefId, &'static str)>,
    /// The host operations of the table that a call of `IO.host` names in
    /// its own argument, each with the first definition that calls it, in
    /// the table's order; and the names held anywhere in a definition of
    /// `unnamed`, as the likely ones.
    pub host: Vec<(&'static crate::host::table::Operation, DefId)>,
    /// The definitions with a call of `IO.host` whose name is not written
    /// at the call (computed, or passed in), whatever other names they
    /// hold: the name is worked out when the program runs, so what they
    /// reach can't be listed.
    pub unnamed: Vec<DefId>,
    /// `IO`'s other operations, by constructor name (`%print`), each with
    /// the first definition that performs it, or `None` for the entry.
    pub io: Vec<(String, Option<DefId>)>,
}

/// What the program whose entry is `entry` reaches ([`Reached`]), found as
/// lowering finds what to compile: a native or erased definition's body
/// isn't followed. A host operation's name is a text at run time: a call
/// counts for the operation whose name is written in its argument, and a
/// call whose name isn't written there puts its definition in `unnamed`.
///
/// `handlers` gives each ability's dispatcher with its operations' data
/// type ([`performed`] says how they narrow the lists). The natives are
/// not narrowed.
pub fn reached(
    g: &Ev,
    limits: Limits,
    entry: &Term,
    handlers: &[(DefId, DataId)],
) -> Result<Reached> {
    let _op = g.machine.budget.operation(Limits::stack_only(limits.stack));
    let cx = Lowerer::new(g)?;
    let failure = std::cell::RefCell::new(None);
    let reach = specialise::reachable(&cx.spec, Vec::new(), &[entry], |id| match cx.shape(id) {
        Ok(shape) => {
            shape.result_erased || cx.native_op(id).is_some() || cx.fin_natives.contains_key(&id)
        }
        Err(e) => {
            failure.borrow_mut().get_or_insert(e);
            true
        }
    })?;
    if let Some(e) = failure.into_inner() {
        return Err(e);
    }
    let mut found = Reached::default();
    // The definitions whose bodies run: reached, and neither erased nor
    // replaced by the runtime's code.
    let mut runs = vec![false; g.env.defs().len()];
    for id in (0..g.env.defs().len()).map(DefId) {
        if !(reach.used[id.0] || reach.empty[id.0]) {
            continue;
        }
        if cx.shape(id)?.result_erased {
            continue;
        }
        let kind = match cx.native_op(id) {
            Some(PrimOp::Nat(_)) => Some("arithmetic on whole numbers"),
            Some(PrimOp::Int(_) | PrimOp::NegSucc | PrimOp::IntEqual) => {
                Some("arithmetic on integers")
            }
            Some(PrimOp::Text(_) | PrimOp::TextEqual) => Some("text"),
            Some(PrimOp::Float(_)) => Some("floating-point numbers"),
            Some(PrimOp::Array(_)) => Some("arrays"),
            // Not the runtime's own code but libraries': said apart, so
            // that a reader of the report knows whose code is trusted.
            Some(PrimOp::Bytes(
                BytesNative::Sha256
                | BytesNative::HmacSha256
                | BytesNative::Pbkdf2HmacSha256
                | BytesNative::SameBytes
                | BytesNative::Xor,
            )) => {
                Some("cryptography (the Rust crates sha2, hmac and subtle; docs/trusted-crypto.md)")
            }
            Some(PrimOp::Bytes(_)) => Some("bytes"),
            Some(PrimOp::Delay(_) | PrimOp::Effect(_)) => {
                Some("running abilities and their handlers")
            }
            Some(_) => Some("the runtime's own"),
            None if cx.fin_natives.contains_key(&id) => Some("bounded numbers"),
            None => None,
        };
        match kind {
            Some(kind) => found.natives.push((id, kind)),
            None => runs[id.0] = g.def(id).run_body().is_some(),
        }
    }
    let done = performed(g, entry, handlers, &runs);
    let mut io: Vec<(String, Option<DefId>)> = Vec::new();
    for (owner, did) in &done {
        for name in &did.io {
            if !io.iter().any(|(known, _)| known == name) {
                io.push((name.clone(), *owner));
            }
        }
        let Some(by) = owner.filter(|_| did.calls_host) else {
            continue;
        };
        if did.any_name {
            found.unnamed.push(by);
        }
        let held = did.held.iter().filter(|_| did.any_name);
        for op in did.named.iter().chain(held) {
            if found.host.iter().all(|(known, _)| known.name != op.name) {
                found.host.push((op, by));
            }
        }
    }
    found.io = io;
    let order = |name: &str| {
        crate::host::table::TABLE
            .iter()
            .position(|op| op.name == name)
    };
    found.host.sort_by_key(|(op, _)| order(op.name));
    Ok(found)
}

/// What one definition's code (or the entry's, under `None`) does outside
/// the program, in the parts of it that can run.
#[derive(Default)]
struct Does {
    /// `IO`'s operations but `host`, by constructor name.
    io: Vec<String>,
    calls_host: bool,
    /// The host operations it calls by a name written at the call.
    named: Vec<&'static crate::host::table::Operation>,
    /// Whether it calls the host with a name not written at the call:
    /// one computed or passed in, which may be any operation's.
    any_name: bool,
    /// The host operations whose names it holds anywhere, at a call or
    /// not: the likely ones when a call's name is not written there.
    held: Vec<&'static crate::host::table::Operation>,
}

/// What the code that can run does, definition by definition in
/// declaration order, the entry first. `runs` marks the definitions whose
/// bodies lowering would compile.
///
/// A handler is its ability's dispatcher applied to a clause for each
/// operation, and a clause runs only when that operation is performed. An
/// operation is a constructor of the ability's data type, and a value of
/// that type is made only by code that names the constructor. So a clause
/// is read only once its operation's constructor has been met in code
/// already read, to a fixed point: a handler's clause for an operation the
/// program never names is not counted. Naming is enough to count: an
/// operation kept as a value, put in a record or performed in a branch
/// never taken has its constructor in the code, as has a clause of another
/// handler that performs it once that clause is read. Anything that is not
/// plainly a dispatcher applied to all its clauses is read whole.
///
/// This must never leave out an operation the program could perform when
/// run. It finds less than reading every body of `runs` whole only by
/// skipping clauses whose operation no code it has read names, and such a
/// clause can't run. Lowering finds some definitions by other ways than a
/// name in a body (a text literal's expansion, a twin of `bind`, an
/// export's validators), so any of `runs` that following names from the
/// entry, with every clause read, doesn't come to is read as a root of its
/// own. One of those that is also named inside a skipped clause is neither
/// a root nor followed; that loses nothing only because the definitions
/// found those ways perform nothing, which the library keeps to and this
/// doesn't check.
fn performed(
    g: &Ev,
    entry: &Term,
    handlers: &[(DefId, DataId)],
    runs: &[bool],
) -> Vec<(Option<DefId>, Does)> {
    let (_, followed) = read(g, vec![(entry, None)], handlers, runs, false);
    let mut roots = vec![(entry, None)];
    for id in (0..runs.len()).filter(|i| runs[*i] && !followed[*i]) {
        let body = g.def(DefId(id)).run_body().expect("a body that runs");
        roots.push((&**body, Some(DefId(id))));
    }
    let (mut does, _) = read(g, roots, handlers, runs, true);
    does.sort_by_key(|(owner, _)| owner.map(|id| id.0 + 1).unwrap_or(0));
    does
}

/// Reads the roots (each a term and the definition it is of, `None` for
/// the entry) and the bodies of the definitions of `runs` they name,
/// clauses as [`performed`] says when `narrow`, and every clause otherwise.
/// Also which definitions it read.
fn read<'t>(
    g: &'t Ev,
    roots: Vec<(&'t Term, Option<DefId>)>,
    handlers: &[(DefId, DataId)],
    runs: &[bool],
    narrow: bool,
) -> (Vec<(Option<DefId>, Does)>, Vec<bool>) {
    type Op = (DataId, usize);
    let io = g.env.registry().loaded_data(Builtin::Io);
    let host = g.env.registry().ctor(Builtin::IoHost).map(|(_, c)| c);
    let ability = |data: DataId| handlers.iter().any(|(_, ops)| *ops == data);
    let dispatcher = |id: DefId| handlers.iter().find(|(elim, _)| *elim == id);
    let mut followed = vec![false; runs.len()];
    for id in roots.iter().filter_map(|(_, owner)| *owner) {
        followed[id.0] = true;
    }
    let mut named_ops: stitchwort_core::collections::HashSet<Op> = Default::default();
    let mut waiting: HashMap<Op, Vec<Reading<'t>>> = Default::default();
    let mut does: Vec<(Option<DefId>, Does)> = Vec::new();
    let mut places: HashMap<Option<DefId>, usize> = Default::default();
    let mut pending: Vec<Reading<'t>> = (roots.into_iter())
        .map(|(term, owner)| (term, owner, None))
        .collect();
    while let Some((term, owner, scope)) = pending.pop() {
        let at = *places.entry(owner).or_insert_with(|| {
            does.push((owner, Does::default()));
            does.len() - 1
        });
        match term {
            // A function written out and applied where it stands, as an
            // operation's call is (`(x => Call (op x) …) argument`): the
            // parameter stands for the argument.
            Term::App(function, argument, _) if matches!(unwrapped(function), Term::Lam(..)) => {
                pending.push((argument, owner, scope.clone()));
                let mut function = &**function;
                loop {
                    match function {
                        Term::Loc(_, inner) => function = inner,
                        Term::Ann(inner, ty) => {
                            pending.push((ty, owner, scope.clone()));
                            function = inner;
                        }
                        _ => break,
                    }
                }
                let Term::Lam(_, _, body, _) = function else {
                    unreachable!("a function written out");
                };
                let inside = Scope {
                    value: Some(argument),
                    up: scope,
                };
                pending.push((body, owner, Some(Rc::new(inside))));
            }
            Term::App(..) if narrow => {
                let mut head = term;
                let mut args = Vec::new();
                while let Term::App(f, a, _) = head.strip_loc() {
                    args.push(&**a);
                    head = f;
                }
                args.reverse();
                pending.push((head, owner, scope.clone()));
                // `A.elim [params] [r] clause…`, perhaps applied further.
                let clauses = match head.strip_loc() {
                    Term::Def(id) => dispatcher(*id).and_then(|(_, ops)| {
                        // Its type is `[params] -> [r] -> clause… -> …`: the
                        // clauses are the first arguments written out.
                        let mut ty = g.def(*id).ty().strip_loc();
                        let mut first = 0;
                        while let Term::Pi(_, Icit::Implicit, _, rest, _) = ty {
                            first += 1;
                            ty = rest.strip_loc();
                        }
                        let count = g.data(*ops).ctors().len();
                        (first == g.data(*ops).params().len() + 1 && args.len() >= first + count)
                            .then_some((*ops, first, count))
                    }),
                    _ => None,
                };
                for (i, arg) in args.into_iter().enumerate() {
                    match clauses {
                        Some((ops, first, count)) if (first..first + count).contains(&i) => {
                            let op = (ops, i - first);
                            if named_ops.contains(&op) {
                                pending.push((arg, owner, scope.clone()));
                            } else {
                                (waiting.entry(op).or_default()).push((arg, owner, scope.clone()));
                            }
                        }
                        _ => pending.push((arg, owner, scope.clone())),
                    }
                }
            }
            Term::Def(id) => {
                if runs.get(id.0) == Some(&true) && !std::mem::replace(&mut followed[id.0], true) {
                    let body = g.def(*id).run_body().expect("a body that runs");
                    pending.push((body, Some(*id), None));
                }
            }
            Term::Ctor(data, ctor, args) => {
                if ability(*data) && named_ops.insert((*data, *ctor)) {
                    pending.extend(waiting.remove(&(*data, *ctor)).unwrap_or_default());
                }
                if Some(*data) == io {
                    if Some(*ctor) == host {
                        does[at].1.calls_host = true;
                        // The call's own argument says which operation: a
                        // pair written with the name as a literal. A name
                        // that is computed, or passed in, can be any.
                        let name =
                            args.first().and_then(|pair| {
                                let (pair, around) = written(pair, &scope);
                                match pair {
                                    Term::Ctor(_, _, fields) => fields.first().and_then(|name| {
                                        match written(name, &around).0 {
                                            Term::Ctor(_, _, text) => match text.as_slice() {
                                                [chars] => match unwrapped(chars) {
                                                    Term::Chars(chars) => Some(
                                                        chars.as_slice().iter().collect::<String>(),
                                                    ),
                                                    _ => None,
                                                },
                                                _ => None,
                                            },
                                            _ => None,
                                        }
                                    }),
                                    _ => None,
                                }
                            });
                        match name.and_then(|name| crate::host::table::operation(&name)) {
                            Some(op) => {
                                if does[at].1.named.iter().all(|known| known.name != op.name) {
                                    does[at].1.named.push(op);
                                }
                            }
                            None => does[at].1.any_name = true,
                        }
                    } else {
                        let name = g.data(*data).ctors()[*ctor].name.to_string();
                        if !does[at].1.io.contains(&name) {
                            does[at].1.io.push(name);
                        }
                    }
                }
                pending.extend(args.iter().map(|arg| (&**arg, owner, scope.clone())));
            }
            Term::Chars(chars) => {
                let name: String = chars.as_slice().iter().collect();
                if let Some(op) = crate::host::table::operation(&name)
                    && does[at].1.held.iter().all(|known| known.name != op.name)
                {
                    does[at].1.held.push(op);
                }
            }
            Term::Let(_, ty, value, body, _, _) => {
                pending.push((ty, owner, scope.clone()));
                pending.push((value, owner, scope.clone()));
                let inside = Scope {
                    value: Some(value),
                    up: scope,
                };
                pending.push((body, owner, Some(Rc::new(inside))));
            }
            _ => term.for_each_child(|child, under| {
                let mut inside = scope.clone();
                for _ in 0..under {
                    inside = Some(Rc::new(Scope {
                        value: None,
                        up: inside,
                    }));
                }
                pending.push((child, owner, inside));
            }),
        }
    }
    (does, followed)
}

/// The term inside its source locations and type annotations.
fn unwrapped(term: &Term) -> &Term {
    let mut term = term;
    while let Term::Loc(_, inner) | Term::Ann(inner, _) = term {
        term = inner;
    }
    term
}

/// A binder a term being read is under, with the value it stands for when
/// that is written there: a `let`'s, or the parameter of a function
/// applied where it is written.
struct Scope<'t> {
    value: Option<&'t Term>,
    up: Option<Rc<Scope<'t>>>,
}

/// A term to read, the definition it is of, and the binders it is under.
type Reading<'t> = (&'t Term, Option<DefId>, Option<Rc<Scope<'t>>>);

/// The term as it was written, with the binders it is under: a variable
/// whose binder has a value stands for that value. Any other variable is
/// itself.
fn written<'t>(term: &'t Term, scope: &Option<Rc<Scope<'t>>>) -> (&'t Term, Option<Rc<Scope<'t>>>) {
    let mut term = unwrapped(term);
    let mut scope = scope.clone();
    while let Term::Var(index) = term {
        let mut binder = scope.clone();
        for _ in 0..*index {
            binder = binder.and_then(|b| b.up.clone());
        }
        match binder {
            Some(b) if b.value.is_some() => {
                term = unwrapped(b.value.expect("a let's value"));
                scope = b.up.clone();
            }
            _ => break,
        }
    }
    (term, scope)
}

fn lower_roots(g: &Ev, limits: Limits, roots: Vec<DefId>, entry: &Term) -> Result<Program> {
    let _op = g.machine.budget.operation(Limits::stack_only(limits.stack));
    let mut cx = Lowerer::new(g)?;
    // What the entry uses, as the JS backend finds it: an erased definition
    // or a native one is opaque. A call at the empty row uses the callee's
    // variant (docs/proposals/effect-polymorphism.md, design E).
    let failure = std::cell::RefCell::new(None);
    let root_defs = roots.clone();
    let reach = specialise::reachable(&cx.spec, roots, &[entry], |id| match cx.shape(id) {
        Ok(shape) => {
            shape.result_erased || cx.native_op(id).is_some() || cx.fin_natives.contains_key(&id)
        }
        Err(e) => {
            failure.borrow_mut().get_or_insert(e);
            true
        }
    })?;
    if let Some(e) = failure.into_inner() {
        return Err(e);
    }
    let used = &reach.used;
    let finals = |id: DefId| {
        (reach.finals)
            .range((id, Variant::EMPTY)..)
            .take_while(move |(d, _)| *d == id)
            .map(|(_, variant)| *variant)
    };
    // The globals, in declaration order (dependency order), each variant
    // just after its definition's place.
    let mut plans = Vec::new();
    for id in (0..g.env.defs().len())
        .map(DefId)
        .filter(|id| used[id.0] || reach.empty[id.0] || finals(*id).next().is_some())
    {
        let shape = cx.shape(id)?;
        if shape.result_erased {
            continue;
        }
        let mask = shape.mask().to_vec();
        let params = u32::try_from(shape.runtime_arity()).expect("arity fits");
        let native = cx.native_op(id);
        if let Some(op) = native {
            if op.arity() != params {
                return Err(internal(format!(
                    "`{}` takes {params} runtime arguments, but its native operation {}",
                    g.def(id).name(),
                    op.arity()
                )));
            }
        } else if g.def(id).body().is_none() && !g.def(id).is_open_goal() {
            return Err(Diagnostic::error(
                "E-RUNTIME",
                format!("can't run `{}`", g.def(id).name()),
            )
            .with_label(
                g.def(id).span(),
                "it hasn't been checked successfully, so it has no definition to run",
            ));
        }
        if used[id.0] {
            let gid = GlobalId(u32::try_from(plans.len()).expect("globals fit"));
            cx.global_of.insert(id, (gid, params, native));
            plans.push((id, params, native, None));
        }
        for variant in (reach.empty[id.0].then_some(Variant::EMPTY).into_iter()).chain(finals(id)) {
            let mask = cx.spec.empty_mask(id, &mask)?;
            let params = u32::try_from(mask.iter().filter(|e| !**e).count()).expect("arity fits");
            let gid = GlobalId(u32::try_from(plans.len()).expect("globals fit"));
            cx.variant_of.insert((id, variant), (gid, params, mask));
            plans.push((id, params, None, Some(variant)));
        }
    }
    cx.hoisted_base = plans.len();
    let mut globals = Vec::with_capacity(plans.len());
    for (id, params, native, variant) in plans {
        let def = g.def(id);
        let kind = match native {
            Some(op) => GlobalKind::Native(op),
            None if variant.is_none() && cx.fin_natives.contains_key(&id) => GlobalKind::Function {
                params,
                body: cx.fin_identity(id, cx.fin_natives[&id])?,
            },
            // An open goal standing for data: a constant that stops the
            // run when it's computed, naming the goal (its global's name,
            // `half.?1`).
            None if def.is_open_goal() => GlobalKind::Constant {
                body: Body {
                    frame: 0,
                    expr: Expr::Unreachable,
                },
            },
            None => {
                let body = if let Some(variant) = variant {
                    cx.variant_body(id, variant)
                } else {
                    cx.def_body(id)
                }
                .map_err(|e| e.with_label(def.span(), "while lowering this for the runtime"))?;
                if params == 0 {
                    GlobalKind::Constant { body }
                } else {
                    GlobalKind::Function { params, body }
                }
            }
        };
        globals.push(Global {
            name: if let Some(variant) = variant {
                format!("{}{}", def.path(), variant.mark()).into()
            } else if let Some(message) = def
                .is_open_goal()
                .then(|| crate::host::goal_message(def.path()))
                .flatten()
            {
                format!(
                    "{}{}{message}",
                    def.path(),
                    crate::host::GOAL_MESSAGE_SEPARATOR
                )
                .into()
            } else {
                def.path().clone()
            },
            def: id,
            kind,
            reuse: Reuse::None,
        });
    }
    let entry = cx.frame_body(&[], |cx| cx.expr(entry))?;
    globals.append(&mut cx.hoisted);
    // The simplifier needs to recognise, and build, `Bool`.
    let types = Types {
        bool_: g.env.registry().data(Builtin::Bool).map(|d| cx.type_id(d)),
        comp: (g.env.registry().data(Builtin::Comp)).and_then(|d| cx.type_of.get(&d).copied()),
        char_: (g.env.registry().data(Builtin::Char)).and_then(|d| cx.type_of.get(&d).copied()),
    };
    let mut program = Program {
        globals,
        lambdas: cx.lambdas,
        types: cx.types,
        entry,
        main_row: MainRow::IO,
        shapes: shapes(g)?,
    };
    if let Ok(spec) = std::env::var("STITCHWORT_DUMP_IR_RAW") {
        eprint!("{}", program.display_named(&spec));
    }
    let type_of = |b: Builtin| (g.env.registry().data(b)).and_then(|d| cx.type_of.get(&d).copied());
    let (comp, plus, rec) = (
        type_of(Builtin::Comp),
        type_of(Builtin::Plus),
        type_of(Builtin::Rec),
    );
    optimize(&mut program, types);
    // After the optimiser, which assumes everything is total; before the
    // passes after it, which keep every `let` (`crate::direct`).
    let mut pure: HashMap<DefId, bool> = HashMap::default();
    let mut pure_partial: Vec<bool> = (program.globals.iter())
        .map(|global| {
            matches!(global.kind, GlobalKind::Function { .. })
                && *pure.entry(global.def).or_insert_with(|| {
                    def_shape(g, global.def, true).is_ok_and(|shape| shape.pure_partial)
                })
        })
        .collect();
    // Before the `direct` pass makes partial code recurse, and before
    // `share_closed_data` makes records of constants globals.
    if crate::loop_records::enabled() {
        crate::loop_records::apply(&mut program, &mut pure_partial);
    }
    let facts = crate::direct::Facts {
        pure_partial,
        comp,
        plus,
        rec,
        from_no: g.env.registry().loaded_def(Builtin::SigFromNo),
        optimize: Some(types),
    };
    crate::direct::apply(&mut program, &facts);
    crate::array_matches::apply(&mut program);
    crate::opt::share_closed_data(&mut program);
    crate::sink::apply(&mut program);
    if crate::prune::enabled() {
        crate::prune::apply(&mut program, &root_defs);
    }
    crate::sums::apply(&mut program);
    crate::trmc::apply(&mut program);
    crate::dead_params::apply(&mut program);
    crate::reuse::apply(&mut program);
    crate::slots::apply(&mut program);
    crate::lend::apply(&mut program);
    program
        .validate()
        .map_err(|e| internal(format!("the program isn't well formed after loops: {e}")))?;
    Ok(program)
}

/// The constructors the runtime builds and takes apart, from the prelude:
/// constructor `c` of data type `d`, checked to have `fields` runtime
/// fields.
fn shape(g: &Ev, d: DataId, c: usize, fields: usize) -> Result<u32> {
    let data = g.data(d);
    let ctor = data
        .ctors()
        .get(c)
        .ok_or_else(|| internal(format!("`{}` has no constructor {c}", data.name())))?;
    // The runtime takes these apart as cells, so none may be a record stored
    // as its field (D866) or a type stored as a number.
    if data.unboxed_field().is_some() || nat_shape(g, d).is_some() {
        return Err(internal(format!(
            "`{}` is stored unboxed, not as a cell",
            data.name()
        )));
    }
    let runtime = stored_count(g, d, c);
    if runtime != fields {
        return Err(internal(format!(
            "`{}` has {runtime} runtime fields, not {fields}",
            ctor.name
        )));
    }
    Ok(u32::try_from(c).expect("ctors fit"))
}

fn shapes(g: &Ev) -> Result<Shapes> {
    let missing = |b: Builtin| internal(format!("the prelude doesn't declare `{}`", b.name()));
    let ctor = |b: Builtin, fields: usize| -> Result<u32> {
        let (d, c) = g.env.registry().ctor(b).ok_or_else(|| missing(b))?;
        shape(g, d, c, fields)
    };
    // For the constructors the registry doesn't name: by index.
    let nth = |b: Builtin, c: usize, fields: usize| -> Result<u32> {
        let d = g.env.registry().data(b).ok_or_else(|| missing(b))?;
        shape(g, d, c, fields)
    };
    Ok(Shapes {
        false_: ctor(Builtin::False, cells::FALSE.fields)?,
        true_: ctor(Builtin::True, cells::TRUE.fields)?,
        none: ctor(Builtin::None, cells::NONE.fields)?,
        some: ctor(Builtin::Some, cells::SOME.fields)?,
        nil: ctor(Builtin::Nil, cells::NIL.fields)?,
        cons: ctor(Builtin::Cons, cells::CONS.fields)?,
        pair: ctor(Builtin::MkPair, cells::PAIR.fields)?,
        char_: ctor(Builtin::MkChar, cells::CHAR.fields)?,
        unit: ctor(Builtin::UnitValue, cells::UNIT.fields)?,
        done: ctor(Builtin::Done, cells::DONE.fields)?,
        call: ctor(Builtin::Call, cells::CALL.fields)?,
        bind_node: ctor(Builtin::Done, cells::DONE.fields)?
            .max(ctor(Builtin::Call, cells::CALL.fields)?)
            + 1,
        row_empty: match g.env.registry().ctor(Builtin::RowEmpty) {
            Some((d, c)) if g.env.registry().loaded_data(Builtin::Row) == Some(d) => {
                shape(g, d, c, 0)?
            }
            _ => u32::MAX,
        },
        left: nth(Builtin::Plus, 0, cells::LEFT.fields)?,
        right: nth(Builtin::Plus, 1, cells::RIGHT.fields)?,
        recur: nth(Builtin::Rec, 0, 1)?,
        sig_map: nth(Builtin::SigMap, 0, 2)?,
        print: ctor(Builtin::Print, 1)?,
        read_line: ctor(Builtin::ReadLine, 1)?,
        read_all: ctor(Builtin::ReadAll, 1)?,
        console: ctor(Builtin::IoConsole, 1)?,
        keys_mode: ctor(Builtin::KeysMode, 1)?,
        read_bytes: ctor(Builtin::ReadBytes, 1)?,
        write: ctor(Builtin::IoWrite, 1)?,
        console_record: nth(Builtin::Console, 0, cells::CONSOLE.fields)?,
        random_seed: ctor(Builtin::RandomSeed, 1)?,
        args: ctor(Builtin::Args, 1)?,
        print_error: ctor(Builtin::PrintError, 1)?,
        host: ctor(Builtin::IoHost, 1)?,
        wire_absent: ctor(Builtin::WireAbsent, cells::WIRE_ABSENT.fields)?,
        wire_number: ctor(Builtin::WireNumber, cells::WIRE_NUMBER.fields)?,
        wire_words: ctor(Builtin::WireWords, cells::WIRE_WORDS.fields)?,
        wire_items: ctor(Builtin::WireItems, cells::WIRE_ITEMS.fields)?,
        wire_bytes: ctor(Builtin::WireBytes, cells::WIRE_BYTES.fields)?,
        bytes_buffered: u32::from(bind_bytes(g).map_err(Diagnostic::from)?.bound),
        stop: match g.env.registry().loaded_data(Builtin::Fail) {
            Some(d) => shape(g, d, 0, 1)?,
            None => u32::MAX,
        },
    })
}

/// What a de Bruijn level stands for while lowering.
#[derive(Clone, Copy)]
enum Bind {
    /// An erased value: a proof, a type, or an erased parameter or field.
    Erased,
    /// Slot `slot` of frame `frame` (an index into [`Lowerer::frames`]).
    Slot { frame: usize, slot: Slot },
    /// Another name for the variable at this (lower) level, never itself an
    /// alias: an unboxed record's field stands for the record. It must not
    /// copy that level's `Slot`, since a closure records what it captures
    /// by level, and the copy's level may be one the frame that makes the
    /// closure doesn't have.
    Alias(usize),
}

/// Where lowering is in a definition's case tree: the path from its root,
/// which the kernel's refinements are replayed along when a branch has a
/// field to rebuild ([`stitchwort_core::determined`]).
struct Tree {
    def: DefId,
    /// The row parameters a variant fixes, by level, and the row each is
    /// fixed at.
    assumed: Vec<RowConstant>,
    steps: Vec<TreeStep>,
}

/// A step down a case tree.
#[derive(Clone)]
enum TreeStep {
    /// Into the branch for constructor `c` of a case on the variable at
    /// level `x` of data type `d`, with `level` variables in scope.
    Branch {
        x: usize,
        d: DataId,
        c: usize,
        level: usize,
    },
    /// Into the arm for `k` of a number case on the variable at `x`.
    NumArm { x: usize, k: Rc<BigUint> },
    /// Into the default of a number case on the variable at `x`.
    NumDefault { x: usize, arms: Rc<[NumArm]> },
}

/// A function's or lambda's frame, while its body is lowered.
struct Frame {
    /// The next free slot. Slots are given out in scope order and reused by
    /// sibling scopes (the arms of a match).
    next: Slot,
    /// How many slots it needs.
    size: Slot,
    /// Whether each slot has been read since it was last bound: a match
    /// binds only the fields its arm uses.
    used: Vec<bool>,
    /// The levels of the outer variables it captures, in order.
    captures: Vec<usize>,
}

struct Lowerer<'g> {
    g: &'g Ev<'g>,
    repr: Representation,
    /// The `Fin` conversions that run as the identity
    /// ([`crate::natives::fin_natives`]).
    fin_natives: HashMap<DefId, FinNative>,
    /// The library's `Array`, if it is loaded: an array is then a buffer.
    array: Option<DataId>,
    /// Its operations with native implementations: all of them, or the
    /// program is refused ([`crate::natives::ArrayBinding::refusal`]).
    array_natives: HashMap<DefId, ArrayNative>,
    /// The library's `Bytes`, if it is loaded and is the declaration the
    /// buffer was written for: a `Bytes` is then a piece of a buffer.
    bytes: Option<DataId>,
    /// Its operations with native implementations that apply.
    bytes_natives: HashMap<DefId, BytesNative>,
    shapes: Vec<OnceCell<DefShape>>,
    if_then_else: Option<DefId>,
    to_bool: Option<DefId>,
    /// The effect runtime's natives, if the core's effect machinery has the
    /// shapes they were written for.
    effect: Option<EffectNatives>,
    /// Recognises state-passing handlers (stage 4d), when there are
    /// natives.
    fusion: Option<StateFusion>,
    /// Finds the clauses that only forward their operation, for the loop
    /// to skip (stage B of docs/proposals/operations-in-place.md), when
    /// there are natives.
    classifier: Option<Classifier>,
    /// Each global's id, runtime arity and native operation.
    global_of: HashMap<DefId, (GlobalId, u32, Option<PrimOp>)>,
    /// Decides which calls are at the empty row or a failure row, and makes
    /// the variants.
    spec: Specialiser<'g>,
    /// Each variant's global, runtime arity and erasure mask.
    variant_of: HashMap<(DefId, Variant), (GlobalId, u32, Vec<bool>)>,
    lambdas: Vec<Lambda>,
    types: Vec<TypeInfo>,
    type_of: HashMap<DataId, TypeId>,
    /// What each de Bruijn level stands for, outermost first.
    env: Vec<Bind>,
    frames: Vec<Frame>,
    /// Recognises closed signature maps, each made a constant
    /// ([`crate::hoist`], stage 4f).
    sig_maps: Option<SigMaps>,
    /// The constants made of closed maps, which go after the program's own
    /// globals (from `hoisted_base`), and each one's index by its code.
    hoisted: Vec<Global>,
    hoisted_of: HashMap<String, GlobalId>,
    hoisted_base: usize,
    /// Whether a map's own code is being lowered (a map inside it is part
    /// of the same constant).
    hoisting: bool,
    /// Where lowering is in the case tree of the definition being lowered.
    tree: Option<Tree>,
    /// Lowers each handler's step as one closure that dispatches on the
    /// operation ([`crate::dispatch`]), when there are natives.
    dispatch: Option<Dispatch>,
}

impl<'g> Lowerer<'g> {
    fn new(g: &'g Ev<'g>) -> Result<Self> {
        let repr = Representation::new(g, true, true).map_err(Diagnostic::from)?;
        // As for `run --js`: the runtime is written for native numbers and
        // text.
        if repr.nat.is_none() {
            return Err(internal(
                "the prelude's `Nat` doesn't have the representation the runtime expects",
            ));
        }
        if repr.text.is_none() {
            return Err(internal(
                "the prelude's `Text` doesn't have the representation the runtime expects",
            ));
        }
        // All or nothing, and loud: an array without its natives would run
        // each O(1) operation as an O(n) one on its list.
        let arrays = bind_array(g).map_err(Diagnostic::from)?;
        if let Some(why) = arrays.refusal() {
            return Err(Diagnostic::error("E-BUILTIN", why));
        }
        let (array, array_natives) = match arrays.applies() {
            Some((d, natives)) => (Some(d), natives),
            None => (None, HashMap::default()),
        };
        let (bytes, bytes_natives) = match bind_bytes(g).map_err(Diagnostic::from)?.applies() {
            Some((d, natives)) => (Some(d), natives),
            None => (None, HashMap::default()),
        };
        Ok(Lowerer {
            g,
            repr,
            fin_natives: fin_natives(g).map_err(Diagnostic::from)?,
            array,
            array_natives,
            bytes,
            bytes_natives,
            shapes: g.env.defs().iter().map(|_| OnceCell::new()).collect(),
            if_then_else: g.env.registry().def(Builtin::IfThenElse),
            to_bool: g.env.registry().def(Builtin::Holds),
            effect: EffectNatives::new(g),
            fusion: EffectNatives::new(g).and_then(|_| StateFusion::new(g)),
            classifier: EffectNatives::new(g).and_then(|_| Classifier::new(g)),
            global_of: HashMap::default(),
            // State handlers at failure rows are lowered to loops only for
            // handler removal to compile.
            spec: if crate::direct::handlers::enabled()
                && crate::direct::handlers::handlers_enabled()
            {
                Specialiser::with_final_rows(g)
            } else {
                Specialiser::new(g)
            },
            variant_of: HashMap::default(),
            lambdas: Vec::new(),
            types: Vec::new(),
            type_of: HashMap::default(),
            env: Vec::new(),
            frames: Vec::new(),
            sig_maps: SigMaps::new(g),
            hoisted: Vec::new(),
            hoisted_of: HashMap::default(),
            hoisted_base: 0,
            hoisting: false,
            tree: None,
            dispatch: EffectNatives::new(g).and_then(|_| Dispatch::new(g)),
        })
    }

    /// What erasure decides about `id`, computed on first use. `Delay`'s
    /// constants take all their parameters: the runtime builds `Delay`
    /// values.
    fn shape(&self, id: DefId) -> Result<&DefShape> {
        let cell = &self.shapes[id.0];
        if let Some(shape) = cell.get() {
            return Ok(shape);
        }
        let shape = def_shape(self.g, id, true)?;
        Ok(cell.get_or_init(|| shape))
    }

    /// The body of `id`, bound to `native`: its number parameter.
    fn fin_identity(&self, id: DefId, native: FinNative) -> Result<Body> {
        let shape = self.shape(id)?;
        let mask = shape.mask();
        let k = native.number_param();
        if mask.get(k) != Some(&false) {
            return Err(internal(format!(
                "`{}`'s number isn't passed at run time",
                self.g.def(id).name()
            )));
        }
        let slot = mask[..k].iter().filter(|erased| !**erased).count();
        Ok(Body {
            frame: u32::try_from(shape.runtime_arity()).expect("arity fits"),
            expr: Expr::Local(Slot::try_from(slot).expect("slot fits")),
        })
    }

    /// The native operation that replaces `id`, if any.
    fn native_op(&self, id: DefId) -> Option<PrimOp> {
        if let Some(prim) = self.g.env.builtins().primitive(id) {
            return Some(PrimOp::Delay(prim));
        }
        if let Some(op) = self.repr.kernel_native(self.g, id) {
            return Some(PrimOp::Nat(op));
        }
        if let Some(op) = self.repr.text_natives.get(&id) {
            return Some(PrimOp::Text(*op));
        }
        if let Some(op) = self.repr.float_natives.get(&id) {
            return Some(PrimOp::Float(*op));
        }
        if let Some(op) = self.array_natives.get(&id) {
            return Some(PrimOp::Array(*op));
        }
        if let Some(op) = self.bytes_natives.get(&id) {
            return Some(PrimOp::Bytes(*op));
        }
        if let Some(op) = self.effect.as_ref().and_then(|e| e.native(id)) {
            return Some(PrimOp::Effect(op));
        }
        self.repr.int_natives.get(&id).map(|op| PrimOp::Int(*op))
    }

    fn type_id(&mut self, d: DataId) -> TypeId {
        if let Some(t) = self.type_of.get(&d) {
            return *t;
        }
        let data = self.g.data(d);
        let ctors = data
            .ctors()
            .iter()
            .enumerate()
            .map(|(c, ctor)| CtorInfo {
                name: ctor.name.clone(),
                fields: (ctor.fields.iter())
                    .zip(stored_fields(self.g, d, c))
                    .filter(|(_, stored)| *stored)
                    .map(|((name, _), _)| name.clone())
                    .collect(),
                #[cfg(feature = "value-census")]
                enum_fields: (ctor.fields.iter())
                    .zip(stored_fields(self.g, d, c))
                    .filter(|(_, stored)| *stored)
                    .map(|((_, ty), _)| is_enum_type(self.g, ty))
                    .collect(),
            })
            .collect();
        let t = TypeId(u32::try_from(self.types.len()).expect("types fit"));
        self.types.push(TypeInfo {
            data: d,
            name: data.name().clone(),
            record: data.record(),
            ctors,
        });
        self.type_of.insert(d, t);
        t
    }

    // ------------------------------------------------------------ frames

    /// Lowers a body in a new frame whose parameters are `params` (whether
    /// each is erased), bound at the next levels, in slots `0..`.
    fn frame_body(
        &mut self,
        params: &[bool],
        lower: impl FnOnce(&mut Self) -> Result<Expr>,
    ) -> Result<Body> {
        let level = self.env.len();
        self.frames.push(Frame {
            next: 0,
            size: 0,
            used: Vec::new(),
            captures: Vec::new(),
        });
        for erased in params {
            if *erased {
                self.env.push(Bind::Erased);
            } else {
                self.bind_slot();
            }
        }
        let expr = lower(self);
        self.env.truncate(level);
        let frame = self.frames.pop().expect("pushed above");
        Ok(Body {
            frame: frame.size,
            expr: expr?,
        })
    }

    fn frame(&mut self) -> &mut Frame {
        self.frames.last_mut().expect("lowering happens in a frame")
    }

    /// Binds the next level to a fresh slot of the current frame.
    fn bind_slot(&mut self) -> Slot {
        let slot = self.reserve_slot();
        self.env.push(Bind::Slot {
            frame: self.frames.len() - 1,
            slot,
        });
        slot
    }

    /// A fresh slot of the current frame, not yet bound to a level.
    fn reserve_slot(&mut self) -> Slot {
        let frame = self.frame();
        let slot = frame.next;
        frame.next += 1;
        frame.size = frame.size.max(frame.next);
        let i = slot as usize;
        if frame.used.len() <= i {
            frame.used.resize(i + 1, false);
        }
        frame.used[i] = false;
        slot
    }

    /// The scope as it is, to return to with [`Lowerer::leave`].
    fn mark(&mut self) -> (usize, Slot) {
        let next = self.frame().next;
        (self.env.len(), next)
    }

    fn leave(&mut self, (level, next): (usize, Slot)) {
        self.env.truncate(level);
        self.frame().next = next;
    }

    fn slot_used(&mut self, slot: Slot) -> bool {
        self.frame()
            .used
            .get(slot as usize)
            .copied()
            .unwrap_or(false)
    }

    /// The variable at de Bruijn `level`, read in the current frame: a slot
    /// of its own, or a value it captures.
    fn level(&mut self, level: usize) -> Expr {
        let current = self.frames.len() - 1;
        match self.env[level] {
            Bind::Erased => Expr::Erased,
            Bind::Alias(original) => self.level(original),
            Bind::Slot { frame, slot } if frame == current => {
                self.frames[current].used[slot as usize] = true;
                Expr::Local(slot)
            }
            Bind::Slot { .. } => {
                let captures = &mut self.frames[current].captures;
                let index = match captures.iter().position(|l| *l == level) {
                    Some(i) => i,
                    None => {
                        captures.push(level);
                        captures.len() - 1
                    }
                };
                Expr::Captured(u32::try_from(index).expect("captures fit"))
            }
        }
    }

    fn var(&mut self, ix: usize) -> Expr {
        self.level(self.env.len() - 1 - ix)
    }

    // -------------------------------------------------------- definitions

    /// A definition's body: its parameters (up to its arity) are the
    /// frame's first slots, the erased ones left out.
    fn def_body(&mut self, id: DefId) -> Result<Body> {
        let def = self.g.def(id);
        let body = def.run_body().expect("checked by lower_program").clone();
        let mask = self.shape(id)?.mask().to_vec();
        let params: Vec<bool> = (0..def.arity())
            .map(|i| mask.get(i).copied().unwrap_or(false))
            .collect();
        let arity = def.arity();
        // Its calls of row eliminators with `Empty` inlined, if it has any.
        let simplified = self.spec.generic_body(id)?;
        let tree = simplified
            .as_deref()
            .unwrap_or_else(|| body.peel_lams(arity));
        self.in_tree(id, Vec::new(), |cx| {
            cx.frame_body(&params, |cx| cx.expr(tree))
        })
    }

    /// Runs `lower` on `id`'s case tree, with `assumed` the row parameters
    /// its body has fixed.
    fn in_tree<T>(
        &mut self,
        id: DefId,
        assumed: Vec<RowConstant>,
        lower: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let outer = self.tree.replace(Tree {
            def: id,
            assumed,
            steps: Vec::new(),
        });
        let out = lower(self);
        self.tree = outer;
        out
    }

    /// Lowers `lower` one step further down the case tree.
    fn step<T>(&mut self, step: TreeStep, lower: impl FnOnce(&mut Self) -> T) -> T {
        if let Some(tree) = &mut self.tree {
            tree.steps.push(step);
        }
        let out = lower(self);
        if let Some(tree) = &mut self.tree {
            tree.steps.pop();
        }
        out
    }

    /// The rebuild of each determined field in the branch lowering is in
    /// (the last step down the tree), found by replaying the kernel's
    /// refinements from the root of the tree.
    fn replay_branch(&self) -> Result<Vec<Option<Rebuild>>> {
        let g = self.g;
        let tree = (self.tree.as_ref())
            .ok_or_else(|| internal("a field to rebuild outside a case tree"))?;
        let mut replay = Replay::of_def(g, tree.def)?;
        for (x, row) in &tree.assumed {
            replay.assume_constant(g, *x, row)?;
        }
        let Some((last, path)) = tree.steps.split_last() else {
            return Err(internal("a field to rebuild outside a branch"));
        };
        let branch = |replay: &mut Replay, step: &TreeStep| match step {
            TreeStep::Branch { x, d, c, level } => {
                if replay.level() != *level {
                    return Err(internal(format!(
                        "replaying `{}`'s case tree, a match has {} variables in scope, not {level}",
                        g.def(tree.def).name(),
                        replay.level(),
                    )));
                }
                replay
                    .branch(g, *x, *d, *c)?
                    .ok_or_else(|| internal("a branch the kernel found impossible has a body"))
            }
            TreeStep::NumArm { x, k } => replay.num_arm(g, *x, k).map(|()| Vec::new()),
            TreeStep::NumDefault { x, arms } => {
                replay.num_default(g, *x, arms).map(|()| Vec::new())
            }
        };
        for step in path {
            branch(&mut replay, step)?;
        }
        match last {
            TreeStep::Branch { .. } => branch(&mut replay, last),
            _ => Err(internal("a field to rebuild outside a branch")),
        }
    }

    /// The body of `id`'s `variant`: its row parameters are erased.
    fn variant_body(&mut self, id: DefId, variant: Variant) -> Result<Body> {
        let body = self
            .spec
            .body(id, variant)?
            .ok_or_else(|| internal("a variant that can't be made"))?;
        let mask = self.variant_of[&(id, variant)].2.clone();
        let params: Vec<bool> = (0..self.g.def(id).arity())
            .map(|i| mask.get(i).copied().unwrap_or(false))
            .collect();
        let assumed = self.spec.row_constants(id, variant)?;
        self.in_tree(id, assumed, |cx| {
            cx.frame_body(&params, |cx| cx.expr(&body))
        })
    }

    // -------------------------------------------------------- expressions

    fn expr(&mut self, term: &Term) -> Result<Expr> {
        self.g.machine.budget.nesting(PASS)?;
        Ok(match term {
            Term::Loc(_, t) | Term::Ann(t, _) => self.expr(t)?,
            Term::Var(ix) => self.var(*ix),
            Term::Def(id) => self.apply_def(*id, &[])?,
            Term::Nat(n) => Expr::Lit(Lit::Nat((**n).clone())),
            Term::Chars(chars) => Expr::Lit(Lit::Chars(
                chars.as_slice().iter().collect::<String>().into(),
            )),
            Term::App(..) => {
                let (head, args) = term.spine();
                self.application(head, &args)?
            }
            Term::Lam(..) => self.lambda(term)?,
            Term::Let(_, _, value, body, erased, _) => self.let_(value, body, *erased)?,
            Term::Ctor(d, c, args) => self.ctor(term, *d, *c, args)?,
            // Proofs are erased, and transport along an equality does
            // nothing, except along a proof that relies on an open goal,
            // which may be false: there the run stops (D3820).
            Term::J(_, base, _, _) => match self.cast_stop(term) {
                Some(hole) => self.goal_stop(hole),
                None => self.expr(base)?,
            },
            Term::Proj(d, i, t) => {
                let fields = self.g.data(*d).ctors()[0].fields.len();
                self.expr(&Term::proj_as_match(*d, *i, fields, t.clone()))?
            }
            Term::Data(..)
            | Term::Sort(_)
            | Term::Pi(..)
            | Term::Eq(..)
            | Term::Refl
            | Term::Quot(QuotForm::Type, ..) => Expr::Erased,
            // Quotients (docs/proposals/map-equality.md §7.4.1, D921): there
            // is no wrapper, so `Quot.mk a` is `a`, or the placeholder when
            // the carrier's elements are erased (the checker's flag); a lift
            // whose result isn't erased is the application `f q`, through
            // the usual path, so `f`'s own type decides which arguments it
            // takes (§7.4.2). Erased-result lifts, `Quot.ind` and
            // `Quot.sound` are proofs or types.
            Term::Quot(QuotForm::Mk, args, false, _) => self.expr(&args[2])?,
            Term::Quot(QuotForm::Lift, args, false, _) => {
                let f_q = Term::App(args[3].clone(), args[5].clone(), Icit::Explicit);
                self.expr(&f_q)?
            }
            Term::Quot(QuotForm::Mk | QuotForm::Lift | QuotForm::Ind | QuotForm::Sound, ..) => {
                Expr::Erased
            }
            Term::Case(ix, d, branches) => self.case(*ix, *d, branches)?,
            Term::NumCase(ix, arms, default) => self.num_case(*ix, arms, default)?,
            Term::Meta(_) => {
                return Err(internal("an unsolved metavariable in a checked definition"));
            }
        })
    }

    /// The open goal cast `j` stops at (`cast_stops.rs`), if any.
    fn cast_stop(&self, j: &Term) -> Option<DefId> {
        let stops = self.g.machine.erasure.cast_stops()?;
        stops.stop(self.g, j)
    }

    /// A constant that stops the run when it's computed, as reaching open
    /// goal `hole` does: named after it, with its message
    /// ([`crate::host::goal_message`]), so the run says which `?` it was.
    fn goal_stop(&mut self, hole: DefId) -> Expr {
        let key = format!("stop at {}", hole.0);
        if let Some(gid) = self.hoisted_of.get(&key) {
            return Expr::Global(*gid);
        }
        let index = self.hoisted_base + self.hoisted.len();
        let gid = GlobalId(u32::try_from(index).expect("globals fit"));
        let path = self.g.def(hole).path();
        let name = match crate::host::goal_message(path) {
            Some(message) => format!("{path}{}{message}", crate::host::GOAL_MESSAGE_SEPARATOR),
            None => path.to_string(),
        };
        self.hoisted.push(Global {
            name: name.into(),
            def: hole,
            kind: GlobalKind::Constant {
                body: Body {
                    frame: 0,
                    expr: Expr::Unreachable,
                },
            },
            reuse: Reuse::None,
        });
        self.hoisted_of.insert(key, gid);
        Expr::Global(gid)
    }

    fn exprs(&mut self, terms: &[&Term]) -> Result<Vec<Expr>> {
        terms.iter().map(|t| self.expr(t)).collect()
    }

    fn application(&mut self, head: &Term, args: &[&Term]) -> Result<Expr> {
        match strip(head) {
            Term::Def(id) => self.apply_def(*id, args),
            Term::Lam(..) => {
                if let Some(reduced) = crate::erasure::beta_variable(self.g, head, args)? {
                    return self.expr(&reduced);
                }
                self.beta(head, args)
            }
            _ => {
                let f = self.expr(head)?;
                // An erased function (a proof of a `∀`, or a type-level
                // function) applied to anything is erased too: the
                // `[decreasing := shrinks x h]` of a definition whose
                // `shrinks` is a proof parameter.
                if matches!(f, Expr::Erased) {
                    return Ok(Expr::Erased);
                }
                let args = self.exprs(args)?;
                Ok(apply(f, args))
            }
        }
    }

    /// `(x y => body) a b` as `let x = a; let y = b; body`: no closure is
    /// made. The arguments are in the outer scope, so each is lowered before
    /// any parameter is bound; but `b` is computed after `x` has its slot,
    /// so the slots of the parameters before it are reserved while it's
    /// lowered, so that `b`'s own variables don't overwrite them.
    fn beta(&mut self, head: &Term, args: &[&Term]) -> Result<Expr> {
        let mark = self.mark();
        let mut body = strip(head);
        let mut lets = Vec::new();
        let mut params = Vec::new();
        let mut rest = Vec::new();
        for arg in args {
            // (An error ends lowering, so the scope needn't be restored.)
            let value = self.expr(arg)?;
            let Term::Lam(_, _, inner, _) = body else {
                rest.push(value);
                continue;
            };
            if matches!(value, Expr::Erased) {
                params.push(Bind::Erased);
            } else {
                let slot = self.reserve_slot();
                params.push(Bind::Slot {
                    frame: self.frames.len() - 1,
                    slot,
                });
                lets.push((slot, value));
            }
            body = strip(inner);
        }
        self.env.extend(params);
        let out = self.expr(body);
        // An argument the body doesn't use needn't be computed: it's pure,
        // and total (a partial computation is a value until it's run).
        lets.retain(|(slot, _)| self.slot_used(*slot));
        self.leave(mark);
        let mut out = apply(out?, rest);
        for (slot, value) in lets.into_iter().rev() {
            out = Expr::Let(slot, Box::new(value), Box::new(out));
        }
        Ok(out)
    }

    /// A definition applied to `args`: erased arguments are left out, and
    /// with all its runtime arguments it's a saturated call.
    fn apply_def(&mut self, id: DefId, args: &[&Term]) -> Result<Expr> {
        if let Some(plain) = crate::erasure::bind_always_as_bind(self.g, id, args)? {
            return self.expr(&plain);
        }
        if let Some(dispatch) = &self.dispatch
            && id == dispatch.handle_plus
            && let Some(step) = dispatch.rewrite(self.g, args, false)?
        {
            return self.dispatch_step(step);
        }
        // A closed signature map (a `translate`'s, say): a constant,
        // computed when first used and kept, not built again on every call
        // (crate::hoist). It reads no variable, so it's lowered in a frame
        // of its own.
        if !self.hoisting
            && let Some(sig_maps) = &self.sig_maps
            && sig_maps.closed_map(self.g, id, args)
        {
            self.hoisting = true;
            let body = self.frame_body(&[], |cx| cx.apply_def(id, args));
            self.hoisting = false;
            let body = body?;
            let key = format!("{:?}", body.expr);
            if let Some(gid) = self.hoisted_of.get(&key) {
                return Ok(Expr::Global(*gid));
            }
            let index = self.hoisted_base + self.hoisted.len();
            let gid = GlobalId(u32::try_from(index).expect("globals fit"));
            self.hoisted.push(Global {
                name: format!("{}[map {}]", self.g.def(id).path(), self.hoisted.len()).into(),
                def: id,
                kind: GlobalKind::Constant { body },
                reuse: Reuse::None,
            });
            self.hoisted_of.insert(key, gid);
            return Ok(Expr::Global(gid));
        }
        if Some(id) == self.if_then_else && args.len() >= 4 {
            return self.if_(args);
        }
        if Some(id) == self.to_bool
            && let [_, decision] = args
        {
            // `a == b` on native values: `holds (Int.decEq a b)` is the
            // native equality, and likewise for `Text`.
            let decision = self.expr(decision)?;
            let fused = match decision {
                Expr::Prim(PrimOp::Int(IntNative::DecEqInt), operands) => {
                    Ok((PrimOp::IntEqual, operands))
                }
                Expr::Prim(PrimOp::Text(TextNative::DecEqText), operands) => {
                    Ok((PrimOp::TextEqual, operands))
                }
                other => Err(other),
            };
            let decision = match fused {
                Ok((op, operands)) => return Ok(Expr::Prim(op, operands)),
                Err(decision) => decision,
            };
            let (gid, params, native) = self.global(id)?;
            debug_assert!(native.is_none() && params == 1);
            return Ok(Expr::Call(gid, vec![decision]));
        }
        let shape = self.shape(id)?;
        if shape.result_erased {
            return Ok(Expr::Erased);
        }
        // A state-passing handler at the empty row: its fold runs as a loop
        // with the state in a variable (docs/proposals/effect-runtime.md
        // §9.1.5, stage 4d).
        if self.effect.as_ref().is_some_and(|e| e.is_fold(id))
            && let Some(fusion) = &self.fusion
            && let Some(fused) =
                fusion.fuse(self.g, args, Some(&|id, args| self.match_body(id, args)))?
        {
            let fold = self.state_fold(&fused, args[6])?;
            let rest = self.exprs(&args[7..])?;
            return Ok(apply(fold, rest));
        }
        // One at a row whose operations never resume, given its state at
        // once: a loop too, whose result is a computation
        // ([`crate::final_rows`]).
        if let Some(finals) = self.spec.finals()
            && id == finals.bind
            && let Some(fusion) = &self.fusion
            && let Some(site) = finals.site(self.g, args)?
            && let Some(fused) = fusion.fuse_final(
                self.g,
                &site.fold,
                finals.bind,
                Some(&|id, args| self.match_body(id, args)),
            )?
        {
            // The state is under the binder of the continuation, which it
            // doesn't use.
            let state = site.state.instantiate_var(self.g, 0)?;
            let fold = self.state_fold(&fused, site.fold[6])?;
            let state = self.expr(&state)?;
            let run = Expr::Prim(PrimOp::Effect(EffectOp::RunPure), vec![fold]);
            let run = apply(run, vec![state]);
            let Some(rest) = &site.rest else {
                return Ok(run);
            };
            let mark = self.mark();
            let slot = self.bind_slot();
            let rest = self.expr(rest);
            self.leave(mark);
            return Ok(Expr::Let(slot, Box::new(run), Box::new(rest?)));
        }
        // A call at the empty row, or a failure row, calls the variant, which
        // takes no row.
        let variant = (self.spec.variant(id, args)?).and_then(|v| self.variant_of.get(&(id, v)));
        let mask = match variant {
            Some((_, _, mask)) => mask.clone(),
            None => shape.mask().to_vec(),
        };
        let variant = variant.map(|(gid, params, _)| (*gid, *params));
        // A definition used as a value while an erased parameter is still
        // unsupplied: whoever receives it knows only its type, so it passes
        // the type and proof arguments too. Eta-expand over all the
        // remaining parameters; the saturated call inside drops the erased
        // ones as usual (D922). The supplied run-time arguments are
        // computed once, in `let`s outside the closure, not on every call.
        if args.len() < mask.len() && mask[args.len()..].iter().any(|erased| *erased) {
            let missing = mask.len() - args.len();
            let bound: Vec<usize> = (0..args.len())
                .filter(|i| !mask[*i] && !matches!(strip(args[*i]), Term::Var(_) | Term::Nat(_)))
                .collect();
            let n = bound.len();
            let mut spine = Term::Def(id);
            for (i, a) in args.iter().enumerate() {
                let a = match bound.iter().position(|b| *b == i) {
                    Some(j) => Term::Var(missing + (n - 1 - j)),
                    None => a.shift(self.g, n + missing, 0)?,
                };
                spine = Term::App(Rc::new(spine), Rc::new(a), Icit::Explicit);
            }
            for k in (0..missing).rev() {
                spine = Term::App(Rc::new(spine), Rc::new(Term::Var(k)), Icit::Explicit);
            }
            for _ in 0..missing {
                spine = Term::Lam(
                    "x".into(),
                    Icit::Explicit,
                    Rc::new(spine),
                    ProofMark::Unknown,
                );
            }
            for (j, i) in bound.iter().enumerate().rev() {
                let value = args[*i].shift(self.g, j, 0)?;
                spine = Term::Let(
                    "s".into(),
                    Rc::new(Term::Refl),
                    Rc::new(value),
                    Rc::new(spine),
                    false,
                    ProofMark::Unknown,
                );
            }
            return self.expr(&spine);
        }
        let runtime: Vec<&Term> = args
            .iter()
            .enumerate()
            .filter(|(i, _)| !mask.get(*i).copied().unwrap_or(false))
            .map(|(_, a)| *a)
            .collect();
        let mut runtime = self.exprs(&runtime)?;
        let (gid, params, native) = match variant {
            Some((gid, params)) => (gid, params, None),
            None => self.global(id)?,
        };
        let params = params as usize;
        if runtime.len() < params {
            return Ok(if runtime.is_empty() {
                Expr::Global(gid)
            } else {
                Expr::PartialApp(gid, runtime)
            });
        }
        let rest = runtime.split_off(params);
        let call = match native {
            Some(PrimOp::Effect(EffectOp::Fold)) => self.fold(args, runtime)?,
            Some(op) => Expr::Prim(op, runtime),
            None if params == 0 => Expr::Global(gid),
            None => Expr::Call(gid, runtime),
        };
        Ok(apply(call, rest))
    }

    /// The loop of state handler `fused` ([`crate::fusion`]) on computation
    /// `c`: a function of the state.
    fn state_fold(&mut self, fused: &Fused, c: &Term) -> Result<Expr> {
        let op = if fused.comp {
            EffectOp::FoldStateComp
        } else {
            EffectOp::FoldState
        };
        let done = self.expr(&fused.done)?;
        let call = match &self.dispatch {
            Some(dispatch) => match dispatch.rewrite_term(self.g, &fused.call, true)? {
                Some(step) => self.dispatch_step(step)?,
                None => self.expr(&fused.call)?,
            },
            None => self.expr(&fused.call)?,
        };
        let c = self.expr(c)?;
        Ok(Expr::Prim(PrimOp::Effect(op), vec![done, call, c]))
    }

    /// `foldComp done call c` with its runtime arguments `runtime`: a
    /// `handle`'s fold, which resumes lazily where its carrier (the fourth
    /// argument, erased) is a computation (docs/proposals/effect-runtime.md
    /// §9.2): `EffectFoldLazy` for a `Comp`, `EffectFoldIn` testing the row
    /// at run time for `CompIn e t`, and the eager fold otherwise (a fold
    /// used as a value, too, is eager).
    fn fold(&mut self, args: &[&Term], mut runtime: Vec<Expr>) -> Result<Expr> {
        let effect = self.effect.as_ref().expect("`foldComp` is native");
        let carrier = args.get(3).map(|c| effect.carrier(c));
        let op = match carrier {
            Some(Carrier::Tree) => EffectOp::FoldLazy,
            Some(Carrier::Row(row)) => match self.expr(row)? {
                Expr::Erased => EffectOp::Fold,
                row => {
                    runtime.insert(0, row);
                    EffectOp::FoldIn
                }
            },
            Some(Carrier::Value) | None => EffectOp::Fold,
        };
        // A lazy fold some of whose clauses only forward their operation:
        // the loop skips those (`FoldIn` with the clauses' text, its row
        // `Erased` for a fold that is always lazy).
        let forwards = match op {
            EffectOp::FoldLazy | EffectOp::FoldIn => self
                .classifier
                .as_ref()
                .and_then(|c| c.reperforms(self.g, args))
                .and_then(|skips| Forwards::encode(&skips)),
            _ => None,
        };
        if let Some(table) = forwards {
            if op == EffectOp::FoldLazy {
                runtime.insert(0, Expr::Erased);
            }
            runtime.insert(3, Expr::Lit(Lit::Text(table.into())));
            return Ok(Expr::Prim(
                PrimOp::Effect(EffectOp::FoldForwarding),
                runtime,
            ));
        }
        Ok(Expr::Prim(PrimOp::Effect(op), runtime))
    }

    /// The case tree of lifted `match` `id` for a call with `args`, under
    /// its parameters, for a state-passing handler's clause to inline: the
    /// body its call would run (its variant's, if the call is at the empty
    /// row or a failure row).
    fn match_body(&self, id: DefId, args: &[&Term]) -> Option<Rc<Term>> {
        if let Some(variant) = self.spec.variant(id, args).ok()? {
            return self.spec.body(id, variant).ok()?;
        }
        if let Some(body) = self.spec.generic_body(id).ok()? {
            return Some(body);
        }
        let def = self.g.def(id);
        Some(Term::peel_lams_rc(def.run_body()?, def.arity()))
    }

    fn global(&self, id: DefId) -> Result<(GlobalId, u32, Option<PrimOp>)> {
        self.global_of.get(&id).copied().ok_or_else(|| {
            internal(format!(
                "`{}` is used but wasn't found to be reachable",
                self.g.def(id).name()
            ))
        })
    }

    /// `Bool.ifThenElse [a] c (_ => t) (_ => e)` as a test with two
    /// branches, no closures. A branch's parameter is a proof of `Unit`, so
    /// it's erased.
    fn if_(&mut self, args: &[&Term]) -> Result<Expr> {
        let cond = self.expr(args[1])?;
        let then = self.branch(args[2])?;
        let otherwise = self.branch(args[3])?;
        let rest = self.exprs(&args[4..])?;
        Ok(apply(
            Expr::If(Box::new(cond), Box::new(then), Box::new(otherwise)),
            rest,
        ))
    }

    fn branch(&mut self, term: &Term) -> Result<Expr> {
        if let Term::Lam(_, _, body, _) = strip(term) {
            self.env.push(Bind::Erased);
            let out = self.expr(body);
            self.env.pop();
            return out;
        }
        let f = self.expr(term)?;
        Ok(apply(f, vec![Expr::Erased]))
    }

    /// A handler's step rewritten as a dispatch: its bound clauses, each
    /// computed once, then the dispatch's closure.
    fn dispatch_step(&mut self, step: Step) -> Result<Expr> {
        let mark = self.mark();
        let mut lets = Vec::with_capacity(step.bound.len());
        for value in &step.bound {
            let value = self.expr(value);
            let slot = self.bind_slot();
            lets.push((slot, value));
        }
        let closure = self.closure(&step.closure, true);
        self.leave(mark);
        let mut out = closure?;
        for (slot, value) in lets.into_iter().rev() {
            out = Expr::Let(slot, Box::new(value?), Box::new(out));
        }
        Ok(out)
    }

    /// Consecutive lambdas, as one closure capturing the outer variables
    /// its body reads.
    fn lambda(&mut self, term: &Term) -> Result<Expr> {
        self.closure(term, false)
    }

    /// [`Self::lambda`], marked as a handler's dispatch if `dispatch`.
    fn closure(&mut self, term: &Term, dispatch: bool) -> Result<Expr> {
        if let Term::Lam(_, _, body, _) = strip(term)
            && is_done_continuation(self.g, body)
        {
            return Ok(Expr::DoneK);
        }
        let mut params = 0;
        let mut body = strip(term);
        while let Term::Lam(_, _, inner, _) = body {
            params += 1;
            body = strip(inner);
        }
        let mut captures = Vec::new();
        let code = self.frame_body(&vec![false; params], |cx| {
            let out = cx.expr(body);
            captures = cx.frame().captures.clone();
            out
        })?;
        // What it captures, read in the frame that makes it (which may
        // capture them in turn).
        let sources = captures.iter().map(|level| self.level(*level)).collect();
        let id = LambdaId(u32::try_from(self.lambdas.len()).expect("lambdas fit"));
        self.lambdas.push(Lambda {
            params: u32::try_from(params).expect("params fit"),
            captures: u32::try_from(captures.len()).expect("captures fit"),
            body: code,
            dispatch,
            origin: self
                .tree
                .as_ref()
                .map(|tree| (tree.def, self.g.def(tree.def).path().clone())),
        });
        Ok(Expr::Closure(id, sources))
    }

    /// A `let` the kernel marked skipped (a proof, a type, or unused) is
    /// nothing; otherwise its value is computed once, before the body.
    fn let_(&mut self, value: &Term, body: &Term, erased: bool) -> Result<Expr> {
        let value = if erased {
            Expr::Erased
        } else {
            self.expr(value)?
        };
        let mark = self.mark();
        if matches!(value, Expr::Erased) {
            self.env.push(Bind::Erased);
            let out = self.expr(body);
            self.leave(mark);
            return out;
        }
        let slot = self.bind_slot();
        let out = self.expr(body);
        self.leave(mark);
        Ok(Expr::Let(slot, Box::new(value), Box::new(out?)))
    }

    fn ctor(&mut self, term: &Term, d: DataId, c: usize, args: &[Rc<Term>]) -> Result<Expr> {
        let data = self.g.data(d);
        if data.sort() == Sort::Prop {
            return Ok(Expr::Erased);
        }
        if Some(d) == self.repr.text {
            // A string: a literal if the characters are, otherwise made from
            // the list.
            return Ok(match text_literal(&args[0]) {
                Some(text) => Expr::Lit(Lit::Text(text.into())),
                None => Expr::Prim(
                    PrimOp::Text(TextNative::TextFromList),
                    vec![self.expr(&args[0])?],
                ),
            });
        }
        if Some(d) == self.repr.nat {
            // Count the `Succ`s: `Succ (Succ x)` is `x + 2`, and a literal is
            // just a number.
            let mut count = 0u64;
            let mut inner = term;
            while let Term::Ctor(_, 1, succ) = inner.strip_loc() {
                count += 1;
                inner = &succ[0];
            }
            return Ok(match (inner.strip_loc(), count) {
                (Term::Ctor(_, 0, _), n) => Expr::Lit(Lit::Nat(BigUint::from(n))),
                (Term::Nat(k), n) => Expr::Lit(Lit::Nat(&**k + n)),
                (_, n) => Expr::Prim(
                    PrimOp::Nat(Native::Add),
                    vec![self.expr(inner)?, Expr::Lit(Lit::Nat(BigUint::from(n)))],
                ),
            });
        }
        if Some(d) == self.array {
            // `{ toList = xs }`: the buffer of the list's elements.
            let field = data
                .unboxed_field()
                .expect("an array is a record of one field");
            return Ok(Expr::Prim(
                PrimOp::Array(ArrayNative::FromList),
                vec![self.expr(&args[field])?],
            ));
        }
        if Some(d) == self.bytes {
            // `{ toList = bytes }`: a buffer of the list's bytes.
            let field = data
                .unboxed_field()
                .expect("a `Bytes` is a record of one field");
            return Ok(Expr::Prim(
                PrimOp::Bytes(BytesNative::FromList),
                vec![self.expr(&args[field])?],
            ));
        }
        if Some(d) == self.repr.float {
            // `{ bits = b, valid = _ }`: a literal if `b` is a number,
            // otherwise the double made from the bits.
            return Ok(
                match self
                    .nat_literal(&args[0])
                    .and_then(|b| u64::try_from(b).ok())
                {
                    Some(bits) => Expr::Lit(Lit::Float(bits)),
                    None => Expr::Prim(
                        PrimOp::Float(FloatPrim::FromBits),
                        vec![self.expr(&args[0])?],
                    ),
                },
            );
        }
        if Some(d) == self.repr.int {
            // `OfNat n` is `n`, and `NegSucc n` is `-n - 1`.
            return Ok(match (c, self.nat_literal(&args[0])) {
                (0, Some(n)) => Expr::Lit(Lit::Int(BigInt::from(n))),
                (_, Some(n)) => Expr::Lit(Lit::Int(-BigInt::from(n + 1u32))),
                (0, None) => {
                    Expr::Prim(PrimOp::Int(IntNative::NatToInt), vec![self.expr(&args[0])?])
                }
                (_, None) => Expr::Prim(PrimOp::NegSucc, vec![self.expr(&args[0])?]),
            });
        }
        if let Some(shape) = nat_shape(self.g, d) {
            // A number, as for `Nat`: successors around the zero are a
            // literal, and around anything else an addition.
            let mut count = 0u64;
            let (mut c, mut args) = (c, args);
            while c == shape.succ {
                count += 1;
                let inner = &args[shape.field];
                match strip(inner) {
                    Term::Ctor(e, ic, inner_args) if *e == d => {
                        (c, args) = (*ic, inner_args);
                    }
                    _ => {
                        return Ok(Expr::Prim(
                            PrimOp::Nat(Native::Add),
                            vec![self.expr(inner)?, Expr::Lit(Lit::Nat(BigUint::from(count)))],
                        ));
                    }
                }
            }
            return Ok(Expr::Lit(Lit::Nat(BigUint::from(count))));
        }
        // A record with one run-time field is that field (D866).
        if let Some(i) = data.unboxed_field() {
            return self.expr(&args[i]);
        }
        let t = self.type_id(d);
        let mut fields = Vec::new();
        for (stored, arg) in stored_fields(self.g, d, c).into_iter().zip(args) {
            if stored {
                fields.push(self.expr(arg)?);
            }
        }
        Ok(Expr::Ctor(t, u32::try_from(c).expect("ctors fit"), fields))
    }

    /// The number a `Nat` term is, if it's written out: `Succ`s around
    /// `Zero` or a compact number.
    fn nat_literal(&self, term: &Term) -> Option<BigUint> {
        let mut count = 0u64;
        let mut term = term.strip_loc();
        loop {
            match term {
                Term::Nat(k) => return Some(&**k + count),
                Term::Ctor(d, 0, _) if Some(*d) == self.repr.nat => {
                    return Some(BigUint::from(count));
                }
                Term::Ctor(d, 1, succ) if Some(*d) == self.repr.nat => {
                    count += 1;
                    term = succ[0].strip_loc();
                }
                _ => return None,
            }
        }
    }

    fn case(&mut self, ix: usize, d: DataId, branches: &[Branch]) -> Result<Expr> {
        let data = self.g.data(d);
        if data.sort() == Sort::Prop {
            // The proof doesn't exist at runtime. Matching on it into data is
            // only allowed for at most one constructor with only proof
            // fields, so that branch is taken.
            let Some(branch) = branches.first() else {
                return Ok(Expr::Unreachable);
            };
            // With indices, the match is a cast along the proof, which may
            // rely on an open goal: there the run stops (D3820).
            let stops = self.g.machine.erasure.cast_stops();
            if let Some(hole) = stops.and_then(|s| s.stop_match(self.g, d, branches)) {
                return Ok(self.goal_stop(hole));
            }
            let mark = self.mark();
            for _ in &data.ctors()[0].fields {
                self.env.push(Bind::Erased);
            }
            let out = self.step(self.branch_step(ix, d, 0, mark.0), |cx| {
                match &branch.body {
                    Some(body) => cx.expr(body),
                    None => Ok(Expr::Unreachable),
                }
            });
            self.leave(mark);
            return out;
        }
        if let Some(field) = data.unboxed_field()
            && Some(d) != self.repr.float
            && Some(d) != self.array
            && Some(d) != self.bytes
        {
            // A record stored as its one run-time field (D866): the field is
            // the value matched, so its level stands for the scrutinee's own
            // variable, and nothing is taken apart.
            let Some(branch) = branches.first() else {
                return Ok(Expr::Unreachable);
            };
            let level = self.env.len() - 1 - ix;
            let bound = match self.env[level] {
                Bind::Slot { .. } => Bind::Alias(level),
                other => other,
            };
            let mark = self.mark();
            for i in 0..data.ctors()[0].fields.len() {
                self.env.push(if i == field { bound } else { Bind::Erased });
            }
            let out = self.step(self.branch_step(ix, d, 0, mark.0), |cx| {
                match &branch.body {
                    Some(body) => cx.expr(body),
                    None => Ok(Expr::Unreachable),
                }
            });
            self.leave(mark);
            return out;
        }
        let scrutinee = self.var(ix);
        if Some(d) == self.array || Some(d) == self.bytes {
            let to_list = if Some(d) == self.array {
                PrimOp::Array(ArrayNative::ToList)
            } else {
                PrimOp::Bytes(BytesNative::ToList)
            };
            // Matching an array's record (or a `Bytes`'s) gives its list,
            // built from the buffer only if the branch reads it.
            let Some(branch) = branches.first() else {
                return Ok(Expr::Unreachable);
            };
            let mark = self.mark();
            let slot = self.bind_slot();
            let body = self.step(self.branch_step(ix, d, 0, mark.0), |cx| {
                match &branch.body {
                    Some(body) => cx.expr(body),
                    None => Ok(Expr::Unreachable),
                }
            });
            let used = self.slot_used(slot);
            self.leave(mark);
            let body = body?;
            return Ok(if used {
                Expr::Let(
                    slot,
                    Box::new(Expr::Prim(to_list, vec![scrutinee])),
                    Box::new(body),
                )
            } else {
                body
            });
        }
        if Some(d) == self.repr.float {
            // A `Float` is a double: matching its record gives its bits
            // (the proof field is erased).
            let Some(branch) = branches.first() else {
                return Ok(Expr::Unreachable);
            };
            let mark = self.mark();
            let slot = self.bind_slot();
            self.env.push(Bind::Erased);
            let body = self.step(self.branch_step(ix, d, 0, mark.0), |cx| {
                match &branch.body {
                    Some(body) => cx.expr(body),
                    None => Ok(Expr::Unreachable),
                }
            });
            let used = self.slot_used(slot);
            self.leave(mark);
            let body = body?;
            return Ok(if used {
                Expr::Let(
                    slot,
                    Box::new(Expr::Prim(PrimOp::Float(FloatPrim::Bits), vec![scrutinee])),
                    Box::new(body),
                )
            } else {
                body
            });
        }
        let nat_shape = nat_shape(self.g, d).filter(|_| Some(d) != self.repr.nat);
        let kind = if Some(d) == self.repr.nat || nat_shape.is_some() {
            MatchKind::Nat
        } else if Some(d) == self.repr.int {
            MatchKind::Int
        } else if Some(d) == self.repr.text {
            MatchKind::Text
        } else {
            MatchKind::Data(self.type_id(d))
        };
        // `MatchKind::Nat`'s arms are the zero's then the successor's,
        // whichever order a Nat-shaped type declares them in.
        let order: Vec<usize> = match nat_shape {
            Some(shape) => vec![shape.zero, shape.succ],
            None => (0..branches.len()).collect(),
        };
        let mut arms = Vec::new();
        for (arm, c) in order.into_iter().enumerate() {
            let branch = branches.get(c).ok_or_else(|| {
                internal(format!("a match on `{}` without an arm {c}", data.name()))
            })?;
            let mark = self.mark();
            let erased = &data.ctors()[c].field_erased;
            let stored = stored_fields(self.g, d, c);
            let determined = ctor_determined(self.g, d, c);
            let mut fields = Vec::new();
            // The determined fields: each one's index and slot, and
            // whether it's stored as well (to check its rebuild).
            let mut rebuilt = Vec::new();
            let mut runtime = 0u32;
            for (i, stored) in stored.into_iter().enumerate() {
                if erased[i] {
                    self.env.push(Bind::Erased);
                } else if stored {
                    let slot = self.bind_slot();
                    fields.push((runtime, slot));
                    runtime += 1;
                    if determined[i] {
                        rebuilt.push((i, slot, true));
                    }
                } else {
                    rebuilt.push((i, self.bind_slot(), false));
                }
            }
            let body = self.step(self.branch_step(ix, d, c, mark.0), |cx| {
                let Some(body) = &branch.body else {
                    // An impossible branch (docs/proposals/indexed-families.md
                    // §6.8): never reached by a well-typed value.
                    return Ok(Expr::Unreachable);
                };
                let body = cx.expr(body)?;
                cx.rebuild_fields(body, mark.0, &rebuilt)
            });
            fields.retain(|(_, slot)| self.slot_used(*slot));
            self.leave(mark);
            arms.push(Arm {
                ctor: u32::try_from(arm).expect("ctors fit"),
                fields,
                body: body?,
            });
        }
        Ok(Expr::Match(Box::new(scrutinee), kind, arms))
    }

    /// How the census of rebuilds shows the rebuild of field `i` in the
    /// branch lowering is in: the definition, the constructor and field,
    /// and the rebuild's source term.
    fn census_line(&self, i: usize, rebuild: &Rebuild) -> String {
        let Some(tree) = &self.tree else {
            return format!("field {i}: {:?}", rebuild.source);
        };
        let ctor = match tree.steps.last() {
            Some(TreeStep::Branch { d, c, .. }) => Some(&self.g.data(*d).ctors()[*c]),
            _ => None,
        };
        let field = ctor.map_or_else(
            || format!("field {i}"),
            |c| format!("{}.{}", c.name, c.fields[i].0),
        );
        let names: Vec<stitchwort_core::term::Name> = (0..self.env.len())
            .map(|l| format!("x{l}").into())
            .collect();
        let source = stitchwort_core::pretty::term(self.g, &names, &rebuild.source);
        format!(
            "{}: {field} := {source} - {}",
            self.g.def(tree.def).name(),
            rebuild.minus
        )
    }

    /// The step into the branch for constructor `c` of a case on variable
    /// `ix` of type `d`, with `level` variables in scope before its fields.
    fn branch_step(&self, ix: usize, d: DataId, c: usize, level: usize) -> TreeStep {
        TreeStep::Branch {
            x: level - 1 - ix,
            d,
            c,
            level,
        }
    }

    /// `body`, a branch's whose fields are bound from level `base`, with the
    /// determined fields it uses rebuilt around it. Each of `rebuilt` is a
    /// field's index, its slot and whether the cell stores it as well
    /// ([`crate::erasure::check_rebuilds`]). A field that isn't stored is
    /// bound by a `let` of its rebuild if the body (or another rebuild)
    /// reads its slot, outside the rebuilds that read it. A stored one is
    /// compared with its rebuild, and the run stops as at unreachable code
    /// unless they're equal.
    fn rebuild_fields(
        &mut self,
        body: Expr,
        base: usize,
        rebuilt: &[(usize, Slot, bool)],
    ) -> Result<Expr> {
        let checked = rebuilt.iter().any(|(_, _, stored)| *stored);
        if !checked && !rebuilt.iter().any(|(_, slot, _)| self.slot_used(*slot)) {
            return Ok(body);
        }
        let rebuilds = self.replay_branch()?;
        let level = self.env.len();
        let rebuild = |cx: &mut Self, i: usize| -> Result<(Expr, Vec<usize>)> {
            let Some(rebuild) = &rebuilds[i] else {
                return Err(internal("a determined field without a rebuild"));
            };
            if !rebuild.is_trivial() {
                crate::erasure::note_rebuild(|| cx.census_line(i, rebuild));
            }
            let source = cx.expr(&rebuild.source)?;
            let reads = free_levels(&rebuild.source, level);
            Ok(if rebuild.minus == BigUint::ZERO {
                (source, reads)
            } else {
                let minus = Expr::Lit(Lit::Nat(rebuild.minus.clone()));
                (
                    Expr::Prim(PrimOp::Nat(Native::Sub), vec![source, minus]),
                    reads,
                )
            })
        };
        let mut body = body;
        if checked {
            for (i, slot, _) in rebuilt.iter().filter(|(_, _, stored)| *stored) {
                let (value, _) = rebuild(self, *i)?;
                self.frame().used[*slot as usize] = true;
                let same = Expr::Prim(PrimOp::Nat(Native::EqNat), vec![value, Expr::Local(*slot)]);
                body = Expr::If(Box::new(same), Box::new(body), Box::new(Expr::Unreachable));
            }
            return Ok(body);
        }
        // The rebuilds whose slots are read, found until no rebuild reads
        // another's slot that isn't among them, each with the levels it
        // reads.
        let mut lets: Vec<(usize, Slot, Expr, Vec<usize>)> = Vec::new();
        loop {
            let next = rebuilt
                .iter()
                .find(|(i, slot, _)| self.slot_used(*slot) && !lets.iter().any(|(j, ..)| j == i));
            let Some((i, slot, _)) = next else { break };
            let (value, reads) = rebuild(self, *i)?;
            lets.push((*i, *slot, value, reads));
        }
        // Innermost first: a rebuild that no other one left reads.
        while !lets.is_empty() {
            let inner = (0..lets.len())
                .find(|&k| {
                    let at = base + lets[k].0;
                    !lets.iter().any(|(_, _, _, reads)| reads.contains(&at))
                })
                .ok_or_else(|| internal("rebuilt fields that read each other"))?;
            let (_, slot, value, _) = lets.swap_remove(inner);
            body = Expr::Let(slot, Box::new(value), Box::new(body));
        }
        Ok(body)
    }

    fn num_case(&mut self, ix: usize, all_arms: &Rc<[NumArm]>, default: &Term) -> Result<Expr> {
        let scrutinee = self.var(ix);
        let x = self.env.len() - 1 - ix;
        let arms = all_arms
            .iter()
            .map(|arm| {
                let step = TreeStep::NumArm {
                    x,
                    k: arm.value.clone(),
                };
                Ok((
                    (*arm.value).clone(),
                    self.step(step, |cx| cx.expr(&arm.body))?,
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        let step = TreeStep::NumDefault {
            x,
            arms: all_arms.clone(),
        };
        let default = self.step(step, |cx| cx.expr(default))?;
        Ok(Expr::NumSwitch(
            Box::new(scrutinee),
            arms,
            Box::new(default),
        ))
    }
}

/// A term without its locations and annotations.
fn strip(term: &Term) -> &Term {
    let mut term = term;
    while let Term::Loc(_, t) | Term::Ann(t, _) = term {
        term = t;
    }
    term
}

/// `f` applied to `args`, if there are any.
fn apply(f: Expr, args: Vec<Expr>) -> Expr {
    if args.is_empty() {
        f
    } else {
        Expr::Apply(Box::new(f), args)
    }
}

/// The levels of the free variables of `term`, with `level` variables in
/// scope.
fn free_levels(term: &Term, level: usize) -> Vec<usize> {
    term.subterms()
        .filter_map(|(t, binders)| match t {
            Term::Var(ix) | Term::Case(ix, ..) | Term::NumCase(ix, ..) => {
                let ix = ix.checked_sub(binders)?;
                level.checked_sub(ix + 1)
            }
            _ => None,
        })
        .collect()
}

/// Whether a field of type `ty` holds an enum: a data type none of whose
/// constructors has a runtime field, other than the number types.
#[cfg(feature = "value-census")]
fn is_enum_type(g: &Ev, ty: &Term) -> bool {
    let Term::Data(e, _) = ty.spine().0.strip_loc() else {
        return false;
    };
    let ctors = g.data(*e).ctors().len();
    ctors > 0 && nat_shape(g, *e).is_none() && (0..ctors).all(|c| stored_count(g, *e, c) == 0)
}

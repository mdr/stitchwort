//! Simplifying the lowered IR before it runs (fast-runtime.md, "As built
//! (stage 4)"). Lowering keeps the program's own structure, so a comparison
//! `a < b` on `Nat` is a call of `Decidable.holds` on a call of
//! `Nat.decLessThan`, which calls `Bool.decTrue`; `==` on `Char` goes
//! through `Char.decEq`; and an `Ord` method is a projection out of a
//! dictionary, then a closure call. This pass removes that overhead, the
//! way GHC's simplifier or Lean's compiler do, but only the few rules that
//! pay here:
//!
//! - **Inlining** a call of a small, non-recursive global function (its
//!   arguments bound by `let`s, or substituted when they're variables or
//!   constants), and **beta** for a closure applied where it's made.
//!   Somewhat bigger ones are inlined where the call's context pays for it
//!   ([`Context`]): a function returning one of a few constructors where
//!   its result is taken apart at once, and a function taking an argument
//!   apart where that argument's constructor is known or so selected.
//! - **Known constructors**: a `match` on a value whose constructor is known
//!   (built by a `let` in scope, matched by an enclosing arm, a constant
//!   whose value is a constructor such as an instance dictionary, or a
//!   literal) takes its arm, with no test. A constant built by a function
//!   (`Ord.byKey key inj`) is one too: the dictionaries and functions its
//!   inlined body binds become globals of their own ([`Cx::lift`]).
//! - **Case of case**: a `match` (or `if`) on the result of a branching
//!   expression is pushed into the branches, when it's small, so that each
//!   branch's constructor meets it: `holds (decTrue b)` is `b`. Where
//!   every branch ends in a constructor, only the arm each takes is copied,
//!   so the size allowed counts those arms.
//! - A `match` on a `Bool` is an `if`; `if c then True else False` is `c`.
//!   A decision is stored as its test, a `Bool`, so this covers matches on
//!   decisions too.
//! - **Calls of known functions**: applying a global, a partial application
//!   or a closure literal is a direct call; a closure capturing constants
//!   (`sortBy Nat.compare`'s comparison) gets its own lambda with them
//!   substituted, which the rules above can then simplify; one too big to
//!   inline is a call of the lambda made a function ([`Simp::lifted`]).
//!   A recursive function called with known functions or known instance
//!   dictionaries (`Map.insertWith` at `Nat.instOrd`) gets a copy with them
//!   substituted, and so does one that isn't recursive and isn't inlined,
//!   such as a loop's entry (`Map.get`). As in Lean's `specialize`, a
//!   function is known by its shape ([`Simp::shape`]): a closure that
//!   captures variables, a partial application of them, or a dictionary
//!   built from them is put in the copy with those variables as more
//!   parameters, so `xs.foldLeft 0 (acc x => acc + x * k)` calls a loop
//!   that adds `x * k` with no closure. Copies are bounded by their size
//!   ([`COPY_BUDGET`]).
//! - **Taking records apart first**: an expression that reads a record's
//!   fields more than once (a record update) matches it once, before it
//!   starts, so a record nothing else holds gives up its fields unshared
//!   and its cell can be reused ([`Simp::take_apart`]).
//! - **The monad laws for `bind`**: `bind (Done v) k` is `k v`, `bind c
//!   Done` is `c`, and a bind of a bind is reassociated to the right, so
//!   that a continuation ending in `Done` meets the next one and is
//!   applied, with no `Bind` node or pending continuation at run time
//!   ([`Simp::bind`]).
//!
//! Everything here is pure and total (a partial computation is a value until
//! the runner runs it), so a binding nothing reads is dropped and work may
//! be duplicated across branches without changing what a program prints.
//! Each body's slots are renamed apart first, so that copies can't clash,
//! and packed again at the end.

use std::rc::Rc;

use num_bigint::BigUint;
use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::native::Native;

use crate::effect::EffectOp;
use crate::ir::{
    Arm, Body, Expr, Global, GlobalId, GlobalKind, Lambda, LambdaId, Lit, MatchKind, PrimOp,
    Program, Slot, TypeId,
};
use crate::natives::{ArrayNative, IntNative, TextNative};

/// The largest body (in [`size`]) that is inlined at a call.
const INLINE_SIZE: usize = 24;
/// The largest lambda body applied where it's made that's inlined.
const BETA_SIZE: usize = 48;
/// How much code case of case may copy at once.
const PUSH_SIZE: usize = 48;
/// The largest body inlined for its context: where its result, one of a
/// few constructors, is taken apart at once, or where it takes apart an
/// argument whose constructor is known there ([`Context`]).
pub(crate) const CONTEXT_SIZE: usize = 80;
/// How much code case of case may copy when each leaf is a constructor:
/// only the arm that leaf takes is copied, so this counts those arms.
const KNOWN_PUSH_SIZE: usize = 96;
/// Inlining and case of case per body, so that nothing runs away.
const FUEL: u32 = 200;
/// How deeply inlined code may inline in turn.
const DEPTH: u32 = 12;
/// The most leaves a computation may have for a bind of it to go into
/// them, each with its own copy of the continuation's call.
const BIND_LEAVES: usize = 8;
/// The largest function copied for known arguments.
const COPY_SIZE: usize = 200;
/// The largest twin copied for known arguments ([`optimize_twins`]).
const TWIN_COPY_SIZE: usize = 800;
/// How many copies may be made of one function (counting copies of its
/// copies as its own), so that one generic loop called from everywhere
/// can't spend the whole budget.
const COPIES_PER_FUNCTION: u32 = 64;
/// The code copies may add in all (in [`size`]), at least: a program
/// may also grow by its own size ([`Cx::budget`]). Every copy spends its
/// size, so copies of copies come to an end.
const COPY_BUDGET: usize = 32_768;
/// How many lambdas deep the specialiser's analyses follow closures a
/// function builds ([`Reads`], [`Redirect`]): a continuation inside a
/// continuation.
const LAMBDA_DEPTH: u32 = 4;
/// How many copies may be simplified as they're made, one inside another.
const EARLY_DEPTH: u32 = 8;
/// How deeply shapes of known arguments nest ([`Simp::shape`]): a closure
/// capturing a closure capturing a partial application is three deep, as
/// in a grid's `map` given a lambda that counts neighbours with a lookup.
const SHAPE_DEPTH: u32 = 3;
/// The most constructors of one type a known argument may chain for a
/// copy unrolled over it ([`Simp::spine`]): a literal list of seven
/// alternatives and its end. Also the largest `Nat` literal that a loop is
/// inlined over ([`Simp::counts`]).
const UNROLL_CELLS: usize = 8;
/// The largest value a call with every argument known is folded to
/// ([`Simp::folded_call`]), in nodes with the constants it reads
/// ([`Simp::data_size`]): a literal list of twenty words.
pub const FOLD_SIZE: usize = 64;
/// How many calls of one function (with its copies) with every argument
/// known are tried as constants ([`Simp::folded_call`]): each try
/// simplifies a copy of its body.
const FOLDS_PER_FUNCTION: u32 = 32;
/// The deepest body the passes here take on.
pub(crate) const MAX_NESTING: usize = 1000;

/// The data types the rules need to recognise.
#[derive(Clone, Copy, Debug)]
pub struct Types {
    pub bool_: Option<TypeId>,
    /// `Effect.Comp`, whose `Done` the rules for `bind` take apart; `None`
    /// if the program builds no computation.
    pub comp: Option<TypeId>,
    /// `Char`, the type of a character list literal's elements; `None` if
    /// the program takes no character apart.
    pub char_: Option<TypeId>,
}

/// Simplifies every body of `p`.
pub fn optimize(p: &mut Program, types: Types) {
    let mut cx = Cx::new(p, types, None);
    // Globals first (in dependency order, so that a callee is simplified
    // before it's inlined), then lambdas, then the entry; each may make
    // copies of globals and lambdas, which are simplified in turn.
    let (mut g, mut l) = (0, 0);
    cx.drain(&mut g, &mut l);
    let entry = std::mem::replace(
        &mut p.entry,
        Body {
            frame: 0,
            expr: Expr::Erased,
        },
    );
    p.entry = cx.body(entry, 0, None);
    cx.drain(&mut g, &mut l);
    p.globals = cx.globals;
    p.lambdas = cx.lambdas;
}

/// Simplifies the handler twins of `p`, globals `first..`, which
/// `crate::direct` made after [`optimize`] ran (docs/proposals/
/// handler-removal.md §7, stage 5): every other body is read as it is, to
/// inline and copy from, and isn't changed. The twins are as pure and
/// total as the rest; this runs before the `{Partial}` twins, which
/// aren't, exist. Copies spend `allowance`, what is left of the twins'
/// own (§4).
///
/// Two rules differ from the first run. A known closure's captures are not
/// substituted into a closure of a new lambda ([`Simp::closure`]), and
/// [`Redirect`] makes no copy of a lambda: a direct entry finds a
/// closure's twin by its lambda, and a new one would have none. Other
/// rules still make lambdas (reassociating binds, [`Simp::reassociated`]);
/// a closure of one has no entry, so a direct entry of it answers
/// `NoEntry` and takes the residual fold, which is correct, only slower.
/// And a direct entry of a known closure or function is looked up now
/// ([`Simp::direct_entry`]), so a twin copied for a known closure calls
/// that closure's twin.
///
/// `step` is the `Direct.Step` type the direct pass added.
pub fn optimize_twins(p: &mut Program, types: Types, step: TypeId, first: usize, allowance: usize) {
    let mut cx = Cx::new(p, types, Some((step, allowance)));
    for i in 0..cx.globals.len() {
        // The twins of a handler around partial code tick and may not
        // finish: they are neither simplified nor inlined, since the rules
        // here assume code that is pure and total ([`crate::direct`],
        // "Nothing may drop a tick").
        if crate::direct::is_twin(&cx.globals[i].name) {
            cx.early.insert(i);
        } else {
            cx.note(i);
        }
    }
    let (mut g, mut l) = (first, cx.lambdas.len());
    cx.drain(&mut g, &mut l);
    p.globals = cx.globals;
    p.lambdas = cx.lambdas;
}

/// Makes each constructor that a function or lambda body builds from
/// constants alone a constant global, loaded where it was built (SW-7433):
/// a parser's `("do()", Do)`, or the `Expected "a number"` it fails with,
/// was built on every call. Through `let`s too: a variable bound to such a
/// value, or to any global, counts as a constant in a constructor built
/// from it. Equal values
/// share one constant (the [`Simp::element_constants`] key), and a constant
/// the program already has is reused. Returns how many constants it made.
///
/// Run after [`crate::direct`], so its twins are covered, and before
/// [`crate::trmc`] makes cells with holes. Sharing is unobservable: these
/// values are immutable, a cell is updated in place only when nothing else
/// holds it and a constant always does, and an array is never built by a
/// constructor (`%ArrayFromList` is a `Prim`). An `Erased` field (a proof)
/// is data like any other. TRMC's holes are `Erased` too, but it only
/// makes them in a constructor with a call in a field, which is not closed
/// data, so no constant holds one. Entries and constants' bodies run once
/// and are left alone.
pub fn share_closed_data(p: &mut Program) -> usize {
    let mut shared = SharedData {
        made: 0,
        keys: HashMap::default(),
        added: Vec::new(),
        first: p.globals.len(),
    };
    for (i, g) in p.globals.iter().enumerate() {
        if let GlobalKind::Constant { body } = &g.kind
            && let Expr::Ctor(_, _, fields) = &body.expr
            && !fields.is_empty()
            && fields
                .iter()
                .all(|f| shared.data(f, &HashMap::default()).is_some())
        {
            let key = format!("{:?}", body.expr);
            shared.keys.entry(key).or_insert(GlobalId(i as u32));
        }
    }
    for i in 0..p.globals.len() {
        let (name, def) = (p.globals[i].name.clone(), p.globals[i].def);
        if let GlobalKind::Function { body, .. } = &mut p.globals[i].kind {
            shared.body(&mut body.expr, &name, def, &mut HashMap::default());
        }
    }
    for l in &mut p.lambdas {
        if let Some((def, name)) = &l.origin {
            shared.body(&mut l.body.expr, name, *def, &mut HashMap::default());
        }
    }
    p.globals.append(&mut shared.added);
    shared.made
}

/// [`share_closed_data`]'s state.
struct SharedData {
    made: usize,
    /// The constant holding each value, by the value's `Debug` form.
    keys: HashMap<String, GlobalId>,
    added: Vec<Global>,
    /// The id of the first global in `added`.
    first: usize,
}

impl SharedData {
    /// `e` as a field of a shared constant: a literal, a global, a
    /// constructor of such fields, `Erased` or a variable `env` binds to a
    /// global.
    fn data(&self, e: &Expr, env: &HashMap<Slot, GlobalId>) -> Option<Expr> {
        match e {
            Expr::Lit(_) | Expr::Global(_) | Expr::Erased => Some(e.clone()),
            Expr::Local(s) => env.get(s).map(|g| Expr::Global(*g)),
            Expr::Ctor(t, c, a) => Some(Expr::Ctor(
                *t,
                *c,
                a.iter().map(|x| self.data(x, env)).collect::<Option<_>>()?,
            )),
            _ => None,
        }
    }

    /// The constant holding `value`, made (named after `name`, of `def`)
    /// if there is none.
    fn constant(&mut self, value: Expr, name: &str, def: stitchwort_core::DefId) -> GlobalId {
        let key = format!("{value:?}");
        if let Some(g) = self.keys.get(&key) {
            return *g;
        }
        let id = self.first + self.added.len();
        let g = GlobalId(u32::try_from(id).expect("fits"));
        self.added.push(Global {
            name: format!("{name}.%{id}").into(),
            def,
            kind: GlobalKind::Constant {
                body: Body {
                    frame: 0,
                    expr: value,
                },
            },
            reuse: crate::ir::Reuse::None,
        });
        self.keys.insert(key, g);
        self.made += 1;
        g
    }

    /// Replaces the shareable constructors in `e`, a body named `name`;
    /// `env` holds the variables in scope bound to shared constants.
    fn body(
        &mut self,
        e: &mut Expr,
        name: &str,
        def: stitchwort_core::DefId,
        env: &mut HashMap<Slot, GlobalId>,
    ) {
        if let Expr::Ctor(_, _, fields) = e
            && !fields.is_empty()
            && let Some(value) = self.data(e, env)
        {
            *e = Expr::Global(self.constant(value, name, def));
            return;
        }
        match e {
            Expr::Let(s, v, b) => {
                self.body(v, name, def, env);
                let before = match **v {
                    Expr::Global(g) => env.insert(*s, g),
                    _ => env.remove(s),
                };
                self.body(b, name, def, env);
                match before {
                    Some(g) => env.insert(*s, g),
                    None => env.remove(s),
                };
            }
            Expr::Match(x, _, arms) => {
                self.body(x, name, def, env);
                for arm in arms {
                    let saved: Vec<_> = (arm.fields.iter())
                        .filter_map(|(_, s)| env.remove(s).map(|g| (*s, g)))
                        .collect();
                    self.body(&mut arm.body, name, def, env);
                    env.extend(saved);
                }
            }
            _ => {
                for x in children_mut(e) {
                    self.body(x, name, def, env);
                }
            }
        }
    }
}

/// The expressions directly inside `e`, to change.
pub(crate) fn children_mut(e: &mut Expr) -> Vec<&mut Expr> {
    match e {
        Expr::Local(_)
        | Expr::Captured(_)
        | Expr::Global(_)
        | Expr::Erased
        | Expr::Lit(_)
        | Expr::DoneK
        | Expr::Unreachable => Vec::new(),
        Expr::Call(_, a)
        | Expr::Prim(_, a)
        | Expr::PartialApp(_, a)
        | Expr::Closure(_, a)
        | Expr::Ctor(_, _, a) => a.iter_mut().collect(),
        Expr::Apply(f, a) => std::iter::once(&mut **f).chain(a.iter_mut()).collect(),
        Expr::Let(_, v, b) => vec![&mut **v, &mut **b],
        Expr::Match(x, _, arms) => std::iter::once(&mut **x)
            .chain(arms.iter_mut().map(|a| &mut a.body))
            .collect(),
        Expr::NumSwitch(x, arms, d) => std::iter::once(&mut **x)
            .chain(arms.iter_mut().map(|(_, b)| b))
            .chain(std::iter::once(&mut **d))
            .collect(),
        Expr::If(c, t, f) => vec![&mut **c, &mut **t, &mut **f],
    }
}

impl Cx {
    /// The optimiser's state for `p`, whose globals and lambdas it takes;
    /// `twins` for the run over handler twins: `Direct.Step` and the
    /// allowance.
    fn new(p: &mut Program, types: Types, twins: Option<(TypeId, usize)>) -> Cx {
        let n = p.globals.len();
        let program_size: usize = p
            .globals
            .iter()
            .map(|g| match &g.kind {
                GlobalKind::Function { body, .. } | GlobalKind::Constant { body } => {
                    size(&body.expr)
                }
                GlobalKind::Native(_) => 0,
            })
            .chain(p.lambdas.iter().map(|l| size(&l.body.expr)))
            .chain([size(&p.entry.expr)])
            .sum();
        Cx {
            inline: vec![None; n],
            context: vec![None; n],
            consts: vec![None; n],
            aliases: vec![None; n],
            natives: p
                .globals
                .iter()
                .map(|g| match g.kind {
                    GlobalKind::Native(op) => Some(op),
                    _ => None,
                })
                .collect(),
            params: p.globals.iter().map(|g| g.kind.params()).collect(),
            unread: vec![Vec::new(); n],
            types,
            true_: p.shapes.true_,
            false_: p.shapes.false_,
            done: p.shapes.done,
            nil: p.shapes.nil,
            cons: p.shapes.cons,
            mk_char: p.shapes.char_,
            reassociated: HashMap::default(),
            lambdas: std::mem::take(&mut p.lambdas),
            specialised: HashMap::default(),
            ctor_arity: p
                .types
                .iter()
                .map(|t| t.ctors.iter().map(|c| c.fields.len()).collect())
                .collect(),
            names: p.globals.iter().map(|g| g.name.clone()).collect(),
            globals: std::mem::take(&mut p.globals),
            busy: None,
            copies: HashMap::default(),
            budget: match twins {
                Some((_, allowance)) => allowance,
                None => COPY_BUDGET.max(program_size),
            },
            copies_of: HashMap::default(),
            sizes: HashMap::default(),
            given_back: HashSet::default(),
            origin: HashMap::default(),
            lifted: HashMap::default(),
            open_copies: HashMap::default(),
            early: HashSet::default(),
            worse: HashSet::default(),
            nested: 0,
            twins: twins.is_some(),
            step: twins.map(|(step, _)| step),
            unroll: unroll_enabled(),
            unroll_chars: unroll_enabled() && unroll_chars_enabled(),
            unrolled: HashMap::default(),
            chains_of: HashMap::default(),
            data_constants: HashMap::default(),
            folded: HashMap::default(),
            fold_tries: HashMap::default(),
        }
    }
}

struct Cx {
    /// Each global function small enough to inline: its parameters and its
    /// (simplified) body.
    inline: Vec<Option<Rc<(u32, Expr)>>>,
    /// Each global function too big for that but worth inlining in the
    /// right context.
    context: Vec<Option<Rc<Context>>>,
    /// Each constant whose value is a constructor of closed expressions.
    consts: Vec<Option<Rc<Expr>>>,
    /// Each constant whose value is a global function, as `Nat.instDecEq`
    /// is `Nat.decEq`: read as that function, so that applying it is a
    /// call ([`Simp::simp`]). (Not a partial application or a closure:
    /// read where it's used, it would be built there each time.)
    aliases: Vec<Option<GlobalId>>,
    natives: Vec<Option<PrimOp>>,
    params: Vec<u32>,
    /// Each simplified function's parameters that its body doesn't read;
    /// empty for one not simplified yet.
    unread: Vec<Vec<bool>>,
    types: Types,
    true_: u32,
    false_: u32,
    /// `Done`'s tag in [`Types::comp`].
    done: u32,
    /// `Nil`'s and `Cons`'s tags, and `MkChar`'s: what a character list
    /// literal ([`Lit::Chars`]) is made of ([`Simp::chars_ctor`]).
    nil: u32,
    cons: u32,
    mk_char: u32,
    /// The continuations made by reassociating binds ([`Simp::bind`]), by
    /// the inner continuation's lambda and the outer one's (`None` when the
    /// outer one is captured as a value).
    reassociated: HashMap<(u32, Option<u32>), LambdaId>,
    lambdas: Vec<Lambda>,
    /// Lambdas made by substituting constants for captures, by the lambda
    /// and the constants.
    specialised: HashMap<(u32, String), (LambdaId, Vec<usize>)>,
    ctor_arity: Vec<Vec<usize>>,
    globals: Vec<Global>,
    /// The global being simplified: its body isn't available meanwhile.
    busy: Option<usize>,
    /// Copies of recursive functions with known arguments substituted, by
    /// the function and the arguments.
    copies: HashMap<String, GlobalId>,
    /// The names of the globals, which copies' names keep apart from.
    names: HashSet<Rc<str>>,
    /// The code copies may still add, in [`size`]: the program's own size
    /// or [`COPY_BUDGET`], whichever is more, to begin with.
    budget: usize,
    /// How many copies each function has, by the function copied first
    /// ([`Cx::origin`]).
    /// Those for a record bound first ([`Simp::records_out`], `true`) are
    /// counted apart, up to as many again: a loop with no such record then
    /// keeps the copy it would have if those had not been tried.
    copies_of: HashMap<(usize, bool), u32>,
    /// The size each copy took from `budget`, and which count it is in.
    sizes: HashMap<usize, (usize, bool)>,
    /// Copies nothing calls, since copies of them took their place, which
    /// `copies_of` and `budget` don't count ([`Cx::give_back`]).
    given_back: HashSet<usize>,
    /// The function each copy was made from in the end: a copy of a copy
    /// counts against the first one's [`COPIES_PER_FUNCTION`].
    origin: HashMap<usize, usize>,
    /// Lambdas made into global functions taking their captures as more
    /// parameters, last ([`Simp::lifted`]).
    lifted: HashMap<u32, GlobalId>,
    /// Each copy that takes values its shapes leave open: the function it
    /// was made from, the positions and shapes put in, and how many of the
    /// original's parameters it kept ([`Simp::respecialise`]).
    open_copies: HashMap<usize, Rc<OpenCopy>>,
    /// Globals simplified as they were made, which the drain skips.
    early: HashSet<usize>,
    /// Copies left unused because they cost more than the original
    /// ([`Simp::specialise`]).
    worse: HashSet<usize>,
    /// How many copies are being simplified as they're made, one inside
    /// another.
    nested: u32,
    /// The run over handler twins ([`optimize_twins`]): no closure is made
    /// a closure of a new lambda.
    twins: bool,
    /// `Direct.Step`, whose `Entry` and `NoEntry` a direct entry looked up
    /// at compile time gives ([`Simp::direct_entry`]).
    step: Option<TypeId>,
    /// Whether copies are unrolled over known constructors
    /// ([`Simp::spine`], [`unroll_enabled`]).
    unroll: bool,
    /// Whether character list literals are taken apart and unrolled over
    /// ([`unroll_chars_enabled`]).
    unroll_chars: bool,
    /// The copies made for a known constructor chain ([`Simp::spine`]),
    /// with the chains' types: their calls of what they were copied from
    /// may pass a chain's end.
    unrolled: HashMap<usize, Vec<TypeId>>,
    /// The copies made for chains ([`Simp::spine`], [`Simp::short_chars`]),
    /// with each chain's position among the original's parameters and its
    /// length ([`chain_cells`]): within the function, a copy is unrolled
    /// only over the rest of its own chain ([`Simp::restarts`]).
    chains_of: HashMap<usize, Vec<(usize, usize)>>,
    /// The constants made for closed records among a chain's elements
    /// ([`Simp::element_constants`]), by the record's value, so that
    /// every copy for the same element reads the same constant.
    data_constants: HashMap<String, GlobalId>,
    /// The copies made for calls whose every argument is known with
    /// nothing open, whose bodies came to closed data, with the constant
    /// each call is: a load of it, or its value if that is a literal
    /// ([`Simp::folded_call`]).
    folded: HashMap<usize, Expr>,
    /// How many calls of each function (by [`Cx::origin`]) have been
    /// tried as constants ([`FOLDS_PER_FUNCTION`]).
    fold_tries: HashMap<usize, u32>,
}

thread_local! {
    static UNROLL: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
    static UNROLL_CHARS: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

/// Whether a character list literal ([`Lit::Chars`]) is a known
/// constructor to a match and a chain to unroll a copy over
/// ([`Simp::chars_ctor`]): on unless `STITCHWORT_UNROLL_CHARS=0`, and
/// only where [`unroll_enabled`].
pub fn unroll_chars_enabled() -> bool {
    UNROLL_CHARS
        .get()
        .unwrap_or_else(|| std::env::var_os("STITCHWORT_UNROLL_CHARS").is_none_or(|v| v != "0"))
}

/// `f`, with character list literals taken apart ([`unroll_chars_enabled`])
/// or not on this thread.
pub fn with_unroll_chars<R>(on: bool, f: impl FnOnce() -> R) -> R {
    let old = UNROLL_CHARS.replace(Some(on));
    let out = f();
    UNROLL_CHARS.set(old);
    out
}

/// Whether the specialiser unrolls a recursive function over a literal
/// list of its argument ([`Simp::spine`]), and reads a twin's parameters
/// through the names it binds them to ([`unaliased`]): on unless
/// `STITCHWORT_UNROLL=0` (docs/proposals/handler-removal.md §7, stage 5,
/// step 2).
pub fn unroll_enabled() -> bool {
    UNROLL
        .get()
        .unwrap_or_else(|| std::env::var_os("STITCHWORT_UNROLL").is_none_or(|v| v != "0"))
}

/// `f`, with unrolling over literal lists on or off on this thread.
pub fn with_unroll<R>(on: bool, f: impl FnOnce() -> R) -> R {
    let old = UNROLL.replace(Some(on));
    let out = f();
    UNROLL.set(old);
    out
}

/// What [`Cx::open_copies`] records of a copy.
struct OpenCopy {
    of: GlobalId,
    params: u32,
    known: Vec<(usize, Expr)>,
    kept: u32,
}

/// A function inlined only where that lets [`Simp::match_`] pick an arm
/// with no test, as `Map.Tree.balance`'s `rebuild (shape l r) l k v r`:
/// `shape` returns one of five constants, which `rebuild` takes apart at
/// once. Inlined, each of `shape`'s leaves meets `rebuild`'s match and
/// takes its arm, so no `Shape` is made or tested, and the node `rebuild`
/// builds is in the same body as what it's built from (where a reuse
/// token for it may be).
struct Context {
    params: u32,
    body: Expr,
    kind: ContextKind,
}

enum ContextKind {
    /// Every leaf of the body is a constructor of trivial fields, these:
    /// inlined where the result is taken apart at once.
    Selects(Vec<(TypeId, u32)>),
    /// The body is a match on this parameter: inlined where the argument's
    /// constructor is known, or is a call of a function that selects.
    Dispatches(u32),
}

impl Context {
    fn of(params: u32, body: &Expr) -> Option<Context> {
        let kind = match body {
            Expr::Match(x, MatchKind::Data(_), _) => match **x {
                Expr::Local(p) if p < params => ContextKind::Dispatches(p),
                _ => return None,
            },
            _ if branching(body) => ContextKind::Selects(ctor_leaves(body)?),
            _ => return None,
        };
        Some(Context {
            params,
            body: body.clone(),
            kind,
        })
    }
}

/// The constructors `e`'s leaves are, if each is one of trivial fields
/// (unreachable leaves left out).
fn ctor_leaves(e: &Expr) -> Option<Vec<(TypeId, u32)>> {
    fn go(e: &Expr, out: &mut Vec<(TypeId, u32)>) -> bool {
        match e {
            Expr::If(_, t, e) => go(t, out) && go(e, out),
            Expr::Match(_, _, arms) => arms.iter().all(|a| go(&a.body, out)),
            Expr::NumSwitch(_, arms, d) => arms.iter().all(|(_, b)| go(b, out)) && go(d, out),
            Expr::Let(_, _, b) => go(b, out),
            Expr::Unreachable => true,
            Expr::Ctor(t, c, fields) if fields.iter().all(trivial) => {
                out.push((*t, *c));
                true
            }
            _ => false,
        }
    }
    let mut out = Vec::new();
    go(e, &mut out).then_some(out)
}

/// The code case of case copies when a match of type `t` with `arms` is
/// pushed into leaves that are `leaves`: the arm each takes.
fn pushed(arms: &[Arm], t: TypeId, leaves: &[(TypeId, u32)]) -> Option<usize> {
    leaves.iter().try_fold(0, |n, &(u, c)| {
        let arm = arms.iter().find(|a| a.ctor == c).filter(|_| u == t)?;
        Some(n + size(&arm.body))
    })
}

impl Cx {
    /// Simplifies the globals from `g` and the lambdas from `l`, including
    /// those made on the way, until there are none left.
    fn drain(&mut self, g: &mut usize, l: &mut usize) {
        loop {
            if *g < self.globals.len() {
                if !self.early.contains(g) {
                    self.global(*g);
                }
                *g += 1;
            } else if *l < self.lambdas.len() {
                // A lambda's body stays readable while it's simplified:
                // inlining may bring a closure of the same lambda into it.
                let params = self.lambdas[*l].params;
                let body = self.lambdas[*l].body.clone();
                self.lambdas[*l].body = self.body(body, params, None);
                *l += 1;
            } else {
                return;
            }
        }
    }

    /// Simplifies global `i`, and notes whether it's worth inlining or a
    /// known constructor.
    /// Whether copy `h` calls itself, directly or through other copies of
    /// the same function (a ring, which inlining would unroll once per
    /// inline rather than leave a loop). Following at most 64 of them;
    /// past that, taken as yes.
    fn reaches_itself(&self, h: usize) -> bool {
        let origin = |x: usize| self.origin.get(&x).copied().unwrap_or(x);
        let family = origin(h);
        let mut seen: HashSet<usize> = HashSet::default();
        let mut work = vec![h];
        while let Some(x) = work.pop() {
            if seen.len() > 64 {
                return true;
            }
            let body = match &self.globals[x].kind {
                GlobalKind::Function { body, .. } => &body.expr,
                // Being simplified: its calls aren't known yet.
                _ => return true,
            };
            let mut found = false;
            crate::trmc::each(body, &mut |e| {
                if let Expr::Call(g, _) = e {
                    let g = g.0 as usize;
                    if g == h {
                        found = true;
                    } else if origin(g) == family && seen.insert(g) {
                        work.push(g);
                    }
                }
            });
            if found {
                return true;
            }
        }
        false
    }

    /// Whether inlining a call of global `i` could go on for ever: through the
    /// functions that are inlined and the closures in its body, a function or
    /// lambda is reached again from itself. Each function of such a ring may
    /// be small and not call itself, as a loop's lifted matches and the
    /// continuations between them are (SW-9255); once they are inlined into
    /// one another only the continuations are left. Following at most 64
    /// functions and lambdas; past that, taken as yes.
    fn in_a_ring(&self, i: usize) -> bool {
        #[derive(Clone, Copy, PartialEq, Eq, Hash)]
        enum Node {
            Function(usize),
            Lambda(LambdaId),
        }
        let next = |node: Node| {
            let body = match node {
                Node::Function(g) => match (&self.inline[g], &self.context[g]) {
                    (Some(inline), _) => &inline.1,
                    (None, Some(context)) => &context.body,
                    (None, None) => return Vec::new(),
                },
                Node::Lambda(l) => &self.lambdas[l.0 as usize].body.expr,
            };
            let mut out = Vec::new();
            crate::trmc::each(body, &mut |e| match e {
                Expr::Call(g, _) | Expr::PartialApp(g, _) | Expr::Global(g) => {
                    out.push(Node::Function(g.0 as usize));
                }
                Expr::Closure(l, _) => out.push(Node::Lambda(*l)),
                _ => {}
            });
            out
        };
        let start = Node::Function(i);
        // The nodes met, and the path to the one looked at, each with those
        // after it still to follow.
        let mut seen: HashSet<Node> = HashSet::from_iter([start]);
        let mut path = vec![(start, next(start))];
        while let Some((_, rest)) = path.last_mut() {
            let Some(node) = rest.pop() else {
                path.pop();
                continue;
            };
            if path.iter().any(|(on, _)| *on == node) {
                return true;
            }
            if seen.insert(node) {
                if seen.len() > 64 {
                    return true;
                }
                path.push((node, next(node)));
            }
        }
        false
    }

    /// Whether global `from` calls `to` or a copy of it where `trmc` makes
    /// the call a turn ([`tail_calls`]), directly or through functions it
    /// calls so, closely enough for `trmc` to loop them together: in at
    /// most [`crate::trmc::MAX_GROUP`] calls. A global being simplified is
    /// taken as calling it.
    fn calls_back(&self, from: usize, to: usize) -> bool {
        let origin = |x: usize| self.origin.get(&x).copied().unwrap_or(x);
        let family = origin(to);
        let mut seen: HashSet<usize> = HashSet::default();
        let mut frontier = vec![from];
        for _ in 1..crate::trmc::MAX_GROUP {
            let mut next = Vec::new();
            for x in frontier {
                if self.busy == Some(x) {
                    return true;
                }
                let GlobalKind::Function { body, .. } = &self.globals[x].kind else {
                    continue;
                };
                let mut found = false;
                tail_calls(&body.expr, &mut |g| {
                    if origin(g) == family {
                        found = true;
                    } else if seen.insert(g) {
                        next.push(g);
                    }
                    false
                });
                if found {
                    return true;
                }
            }
            frontier = next;
        }
        false
    }

    fn global(&mut self, i: usize) {
        let kind = std::mem::replace(
            &mut self.globals[i].kind,
            GlobalKind::Constant {
                body: Body {
                    frame: 0,
                    expr: Expr::Erased,
                },
            },
        );
        self.busy = Some(i);
        let kind = match kind {
            GlobalKind::Function { params, body } => {
                let body = self.body(body, params, Some(i));
                self.note_function(i, params, &body.expr);
                GlobalKind::Function { params, body }
            }
            GlobalKind::Constant { body } => {
                let mut body = self.body(body, 0, Some(i));
                if let Expr::Let(..) = &body.expr
                    && liftable(&body.expr, &mut Vec::new())
                    && let Some(expr) = self.lift(i, &body.expr, &mut HashMap::default())
                {
                    body = self.body(Body { frame: 0, expr }, 0, Some(i));
                }
                self.note_constant(i, &body.expr);
                GlobalKind::Constant { body }
            }
            native => native,
        };
        self.globals[i].kind = kind;
        self.busy = None;
    }

    /// Notes what global `i` is worth to the rules, from its body as it
    /// stands, without simplifying it: for a body another run simplified.
    fn note(&mut self, i: usize) {
        let kind = std::mem::replace(&mut self.globals[i].kind, GlobalKind::Native(PrimOp::Tick));
        match &kind {
            GlobalKind::Function { params, body } => self.note_function(i, *params, &body.expr),
            GlobalKind::Constant { body } => self.note_constant(i, &body.expr),
            GlobalKind::Native(_) => {}
        }
        self.globals[i].kind = kind;
    }

    /// Notes whether function `i`, of body `body`, is worth inlining, and
    /// which of its parameters it doesn't read.
    fn note_function(&mut self, i: usize, params: u32, body: &Expr) {
        self.unread[i] = vec![true; params as usize];
        crate::trmc::each(body, &mut |e| {
            if let Expr::Local(s) = e
                && let Some(unread) = self.unread[i].get_mut(*s as usize)
            {
                *unread = false;
            }
        });
        let n = size(body);
        if n <= CONTEXT_SIZE && !self.recursive(body, i) {
            if n <= INLINE_SIZE {
                self.inline[i] = Some(Rc::new((params, body.clone())));
            } else {
                self.context[i] = Context::of(params, body).map(Rc::new);
            }
        }
    }

    /// Copy `h`, in whose place a call takes a copy made from it, no longer
    /// counts as one of its function's copies or against the budget. That
    /// copy counts, so there are at most twice as many in all. It may still
    /// call `h`, where a call in its body passes something else, which
    /// leaves at most one live copy uncounted each time.
    fn give_back(&mut self, h: usize) {
        if let (Some((size, bound)), Some(origin)) = (self.sizes.get(&h), self.origin.get(&h))
            && let Some(made) = self.copies_of.get_mut(&(*origin, *bound))
            && self.given_back.insert(h)
        {
            *made -= 1;
            self.budget += size;
        }
    }

    /// Copy `h` is called after all, and counts again.
    fn take_again(&mut self, h: usize) {
        if self.given_back.remove(&h) {
            let (size, bound) = self.sizes[&h];
            *self.copies_of.entry((self.origin[&h], bound)).or_insert(0) += 1;
            self.budget = self.budget.saturating_sub(size);
        }
    }

    /// Notes whether constant `i`, of body `body`, is a known constructor
    /// or another name for a function.
    fn note_constant(&mut self, i: usize, body: &Expr) {
        if let Expr::Ctor(..) = body
            && closed(body)
        {
            self.consts[i] = Some(Rc::new(body.clone()));
        }
        if let Expr::Global(h) = *body
            && self.params[h.0 as usize] > 0
        {
            self.aliases[i] = Some(h);
        }
    }

    /// The value of constant `i`'s body `e`, a nest of `let`s of closed
    /// values around a closed value, as one closed value (SW-5164). An
    /// instance built by a function, as `Ord.byKey (point => (point.x,
    /// point.y))` is, inlines to `let`s binding the dictionaries and
    /// functions it's built from, and its methods' closures capture them;
    /// a constant read through `let`s isn't a known constructor, so
    /// `compare` is a closure call that builds two pairs. Here each `let`'s
    /// dictionary becomes a constant of its own and each closure that
    /// captures nothing a function, both globals, which a closure's
    /// constant captures are substituted with ([`Simp::closure`]); other
    /// values (partial applications) are substituted where they're read,
    /// which only repeats work done once, when the constant is made. `None`
    /// if `e` isn't of that shape.
    fn lift(&mut self, i: usize, e: &Expr, map: &mut HashMap<Slot, Expr>) -> Option<Expr> {
        let all = |s: &mut Self, a: &[Expr], map: &mut HashMap<Slot, Expr>| {
            a.iter()
                .map(|x| s.lift(i, x, map))
                .collect::<Option<Vec<_>>>()
        };
        Some(match e {
            Expr::Local(s) => map.get(s)?.clone(),
            Expr::Global(_) | Expr::Erased | Expr::Lit(_) | Expr::DoneK => e.clone(),
            Expr::Ctor(t, c, a) => Expr::Ctor(*t, *c, all(self, a, map)?),
            Expr::PartialApp(g, a) => Expr::PartialApp(*g, all(self, a, map)?),
            Expr::Closure(l, a) => Expr::Closure(*l, all(self, a, map)?),
            Expr::Let(s, v, b) => {
                let v = self.lift(i, v, map)?;
                let v = match v {
                    Expr::Ctor(_, _, ref fields) if !fields.is_empty() => {
                        let id = self.add_global(
                            i,
                            GlobalKind::Constant {
                                body: Body {
                                    frame: 0,
                                    expr: v.clone(),
                                },
                            },
                        );
                        self.consts[id] = Some(Rc::new(v));
                        Expr::Global(GlobalId(u32::try_from(id).expect("fits")))
                    }
                    Expr::Closure(l, ref caps)
                        if caps.is_empty() && !self.lambdas[l.0 as usize].dispatch =>
                    {
                        let lambda = &self.lambdas[l.0 as usize];
                        let id = self.add_global(
                            i,
                            GlobalKind::Function {
                                params: lambda.params,
                                body: lambda.body.clone(),
                            },
                        );
                        // Simplified now, so that it may be inlined into
                        // bodies simplified before the drain reaches it.
                        let busy = self.busy;
                        self.global(id);
                        self.busy = busy;
                        Expr::Global(GlobalId(u32::try_from(id).expect("fits")))
                    }
                    v => v,
                };
                map.insert(*s, v);
                self.lift(i, b, map)?
            }
            _ => return None,
        })
    }

    /// A new global with `kind`, made from constant `i`, named after it.
    fn add_global(&mut self, i: usize, kind: GlobalKind) -> usize {
        let id = self.globals.len();
        let original = &self.globals[i];
        let params = kind.params();
        self.globals.push(Global {
            name: format!("{}.%{}", original.name, id).into(),
            def: original.def,
            kind,
            reuse: crate::ir::Reuse::None,
        });
        self.inline.push(None);
        self.context.push(None);
        self.consts.push(None);
        self.aliases.push(None);
        self.natives.push(None);
        self.params.push(params);
        self.unread.push(Vec::new());
        id
    }

    /// Whether `e` refers to global `g` directly or from the body of a
    /// closure it makes (SW-253): a function that only recurses inside a
    /// lambda (`accFuel k n h = AccIntro (m => accFuel k' m ..)`) is
    /// recursive, and inlining it would unroll that recursion once per
    /// constant it's called with, as far as the constant goes.
    fn recursive(&self, e: &Expr, g: usize) -> bool {
        let mut seen = HashSet::default();
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if calls(e, g) {
                return true;
            }
            closures(e, &mut |l| {
                if seen.insert(l.0) {
                    todo.push(&self.lambdas[l.0 as usize].body.expr);
                }
            });
        }
        false
    }

    /// A body simplified, its slots packed again. `global` is the global it
    /// belongs to, which it doesn't inline into itself.
    fn body(&mut self, body: Body, params: u32, global: Option<usize>) -> Body {
        // The passes here recurse over the body: one nested more deeply
        // than this (a long list literal, say) is left as lowered.
        if nesting(&body.expr) > MAX_NESTING {
            return body;
        }
        let mut next = params;
        let expr = Renamer::new(&mut next, None).expr(&body.expr);
        let mut s = Simp {
            cx: self,
            next,
            env: HashMap::default(),
            fuel: FUEL,
            depth: 0,
            global,
            spine_end: Vec::new(),
            records: HashSet::default(),
            once: HashSet::default(),
        };
        let expr = s.simp(expr);
        let expr = s.take_apart(expr);
        let mut packer = Packer {
            map: HashMap::default(),
            depth: params,
            max: params,
        };
        let expr = packer.expr(expr);
        Body {
            frame: packer.max,
            expr,
        }
    }
}

// ------------------------------------------------------------- measuring

/// How deeply `e` nests, found without recursing.
pub(crate) fn nesting<'a>(e: &'a Expr) -> usize {
    let mut max = 0;
    let mut stack = vec![(e, 1)];
    while let Some((e, d)) = stack.pop() {
        max = max.max(d);
        let mut push = |x: &'a Expr| stack.push((x, d + 1));
        match e {
            Expr::Local(_)
            | Expr::Captured(_)
            | Expr::Global(_)
            | Expr::Erased
            | Expr::Lit(_)
            | Expr::DoneK
            | Expr::Unreachable => {}
            Expr::Call(_, a)
            | Expr::Prim(_, a)
            | Expr::PartialApp(_, a)
            | Expr::Closure(_, a)
            | Expr::Ctor(_, _, a) => a.iter().for_each(&mut push),
            Expr::Apply(f, a) => {
                push(f);
                a.iter().for_each(&mut push);
            }
            Expr::Let(_, v, b) => {
                push(v);
                push(b);
            }
            Expr::Match(x, _, arms) => {
                push(x);
                arms.iter().for_each(|arm| push(&arm.body));
            }
            Expr::NumSwitch(x, arms, d) => {
                push(x);
                arms.iter().for_each(|(_, b)| push(b));
                push(d);
            }
            Expr::If(c, t, f) => {
                push(c);
                push(t);
                push(f);
            }
        }
    }
    max
}

/// How big `e` is: its nodes.
pub(crate) fn size(e: &Expr) -> usize {
    1 + match e {
        Expr::Local(_)
        | Expr::Captured(_)
        | Expr::Global(_)
        | Expr::Erased
        | Expr::Lit(_)
        | Expr::DoneK
        | Expr::Unreachable => 0,
        Expr::Call(_, a)
        | Expr::Prim(_, a)
        | Expr::PartialApp(_, a)
        | Expr::Closure(_, a)
        | Expr::Ctor(_, _, a) => a.iter().map(size).sum(),
        Expr::Apply(f, a) => size(f) + a.iter().map(size).sum::<usize>(),
        Expr::Let(_, v, b) => size(v) + size(b),
        Expr::Match(s, _, arms) => size(s) + arms.iter().map(|a| size(&a.body)).sum::<usize>(),
        Expr::NumSwitch(s, arms, d) => {
            size(s) + arms.iter().map(|(_, b)| size(b)).sum::<usize>() + size(d)
        }
        Expr::If(c, t, e) => size(c) + size(t) + size(e),
    }
}

/// Whether `e` refers to global `g` (calls it, or makes a function of it).
fn calls(e: &Expr, g: usize) -> bool {
    let any = |a: &[Expr]| a.iter().any(|x| calls(x, g));
    match e {
        Expr::Global(h) => h.0 as usize == g,
        Expr::Call(h, a) | Expr::PartialApp(h, a) => h.0 as usize == g || any(a),
        Expr::Local(_)
        | Expr::Captured(_)
        | Expr::Erased
        | Expr::Lit(_)
        | Expr::DoneK
        | Expr::Unreachable => false,
        Expr::Prim(_, a) | Expr::Closure(_, a) | Expr::Ctor(_, _, a) => any(a),
        Expr::Apply(f, a) => calls(f, g) || any(a),
        Expr::Let(_, v, b) => calls(v, g) || calls(b, g),
        Expr::Match(s, _, arms) => calls(s, g) || arms.iter().any(|a| calls(&a.body, g)),
        Expr::NumSwitch(s, arms, d) => {
            calls(s, g) || arms.iter().any(|(_, b)| calls(b, g)) || calls(d, g)
        }
        Expr::If(c, t, e) => calls(c, g) || calls(t, g) || calls(e, g),
    }
}

/// Calls `f` on each lambda that `e` makes a closure of.
fn closures(e: &Expr, f: &mut impl FnMut(LambdaId)) {
    match e {
        Expr::Closure(l, a) => {
            f(*l);
            a.iter().for_each(|x| closures(x, f));
        }
        Expr::Local(_)
        | Expr::Captured(_)
        | Expr::Global(_)
        | Expr::Erased
        | Expr::Lit(_)
        | Expr::DoneK
        | Expr::Unreachable => {}
        Expr::Call(_, a) | Expr::PartialApp(_, a) | Expr::Prim(_, a) | Expr::Ctor(_, _, a) => {
            a.iter().for_each(|x| closures(x, f));
        }
        Expr::Apply(h, a) => {
            closures(h, f);
            a.iter().for_each(|x| closures(x, f));
        }
        Expr::Let(_, v, b) => {
            closures(v, f);
            closures(b, f);
        }
        Expr::Match(s, _, arms) => {
            closures(s, f);
            arms.iter().for_each(|a| closures(&a.body, f));
        }
        Expr::NumSwitch(s, arms, d) => {
            closures(s, f);
            arms.iter().for_each(|(_, b)| closures(b, f));
            closures(d, f);
        }
        Expr::If(c, t, e) => {
            closures(c, f);
            closures(t, f);
            closures(e, f);
        }
    }
}

/// How many times `e` reads slot `s`.
pub(crate) fn reads(e: &Expr, s: Slot) -> usize {
    let all = |a: &[Expr]| a.iter().map(|x| reads(x, s)).sum::<usize>();
    match e {
        Expr::Local(t) => usize::from(*t == s),
        Expr::Captured(_)
        | Expr::Global(_)
        | Expr::Erased
        | Expr::Lit(_)
        | Expr::DoneK
        | Expr::Unreachable => 0,
        Expr::Call(_, a)
        | Expr::Prim(_, a)
        | Expr::PartialApp(_, a)
        | Expr::Closure(_, a)
        | Expr::Ctor(_, _, a) => all(a),
        Expr::Apply(f, a) => reads(f, s) + all(a),
        Expr::Let(_, v, b) => reads(v, s) + reads(b, s),
        Expr::Match(x, _, arms) => {
            reads(x, s) + arms.iter().map(|a| reads(&a.body, s)).sum::<usize>()
        }
        Expr::NumSwitch(x, arms, d) => {
            reads(x, s) + arms.iter().map(|(_, b)| reads(b, s)).sum::<usize>() + reads(d, s)
        }
        Expr::If(c, t, e) => reads(c, s) + reads(t, s) + reads(e, s),
    }
}

/// Whether `e` reads `s` other than as the scrutinee of a one-arm match,
/// the form a field read takes.
fn read_whole(e: &Expr, s: Slot) -> bool {
    let any = |a: &[Expr]| a.iter().any(|x| read_whole(x, s));
    match e {
        Expr::Local(t) => *t == s,
        Expr::Captured(_)
        | Expr::Global(_)
        | Expr::Erased
        | Expr::Lit(_)
        | Expr::DoneK
        | Expr::Unreachable => false,
        Expr::Match(x, MatchKind::Data(_), arms)
            if matches!(**x, Expr::Local(y) if y == s) && arms.len() == 1 =>
        {
            read_whole(&arms[0].body, s)
        }
        Expr::Call(_, a)
        | Expr::Prim(_, a)
        | Expr::PartialApp(_, a)
        | Expr::Closure(_, a)
        | Expr::Ctor(_, _, a) => any(a),
        Expr::Apply(f, a) => read_whole(f, s) || any(a),
        Expr::Let(_, v, b) => read_whole(v, s) || read_whole(b, s),
        Expr::Match(x, _, arms) => read_whole(x, s) || arms.iter().any(|a| read_whole(&a.body, s)),
        Expr::NumSwitch(x, arms, d) => {
            read_whole(x, s) || arms.iter().any(|(_, b)| read_whole(b, s)) || read_whole(d, s)
        }
        Expr::If(c, t, f) => read_whole(c, s) || read_whole(t, s) || read_whole(f, s),
    }
}

/// Whether `x`'s value is `v` or a field of it at any depth: `v`, or a
/// one-arm match of such a value that gives one of the fields it binds.
fn part_of(x: &Expr, v: Slot) -> bool {
    match x {
        Expr::Local(y) => *y == v,
        Expr::Match(s, MatchKind::Data(_), arms) if arms.len() == 1 && part_of(s, v) => arms[0]
            .fields
            .iter()
            .any(|(_, f)| part_of(&arms[0].body, *f)),
        _ => false,
    }
}

/// Whether `e` hands `v`, or a field of it at any depth (read through
/// one-arm matches), to something that may change it in place: an array
/// change (`set`, `push`, `pop`) or a call.
fn hands_on(e: &Expr, v: Slot) -> bool {
    let is_v = |x: &Expr| matches!(x, Expr::Local(y) if *y == v);
    let passes = |a: &[Expr]| a.iter().any(|x| part_of(x, v) || hands_on(x, v));
    let any = |a: &[Expr]| a.iter().any(|x| hands_on(x, v));
    match e {
        Expr::Local(_)
        | Expr::Captured(_)
        | Expr::Global(_)
        | Expr::Erased
        | Expr::Lit(_)
        | Expr::DoneK
        | Expr::Unreachable => false,
        Expr::Prim(op, a) => (op.consumes() && a.first().is_some_and(|x| part_of(x, v))) || any(a),
        Expr::Call(_, a) | Expr::PartialApp(_, a) => passes(a),
        Expr::Apply(f, a) => hands_on(f, v) || passes(a),
        Expr::Closure(_, a) | Expr::Ctor(_, _, a) => any(a),
        Expr::Match(x, MatchKind::Data(_), arms) if is_v(x) && arms.len() == 1 => {
            let arm = &arms[0];
            arm.fields.iter().any(|(_, f)| hands_on(&arm.body, *f)) || hands_on(&arm.body, v)
        }
        Expr::Let(_, x, b) => hands_on(x, v) || hands_on(b, v),
        Expr::Match(x, _, arms) => hands_on(x, v) || arms.iter().any(|a| hands_on(&a.body, v)),
        Expr::NumSwitch(x, arms, d) => {
            hands_on(x, v) || arms.iter().any(|(_, b)| hands_on(b, v)) || hands_on(d, v)
        }
        Expr::If(c, t, f) => hands_on(c, v) || hands_on(t, v) || hands_on(f, v),
    }
}

/// `e` with each match of `s` (a variable whose type has one constructor)
/// replaced by its arm, whose fields are to be read from `fields`: `map`
/// gets what each slot the arms bound stands for.
fn without_projections(e: Expr, s: Slot, fields: &[Slot], map: &mut HashMap<Slot, Expr>) -> Expr {
    let all = |a: Vec<Expr>, map: &mut HashMap<Slot, Expr>| -> Vec<Expr> {
        a.into_iter()
            .map(|x| without_projections(x, s, fields, map))
            .collect()
    };
    match e {
        Expr::Match(x, MatchKind::Data(_), mut arms)
            if matches!(*x, Expr::Local(y) if y == s) && arms.len() == 1 =>
        {
            let arm = arms.pop().expect("one arm");
            for (i, slot) in arm.fields {
                map.insert(slot, Expr::Local(fields[i as usize]));
            }
            without_projections(arm.body, s, fields, map)
        }
        Expr::Local(_)
        | Expr::Captured(_)
        | Expr::Global(_)
        | Expr::Erased
        | Expr::Lit(_)
        | Expr::DoneK
        | Expr::Unreachable => e,
        Expr::Call(g, a) => Expr::Call(g, all(a, map)),
        Expr::Prim(op, a) => Expr::Prim(op, all(a, map)),
        Expr::PartialApp(g, a) => Expr::PartialApp(g, all(a, map)),
        Expr::Closure(l, a) => Expr::Closure(l, all(a, map)),
        Expr::Ctor(t, c, a) => Expr::Ctor(t, c, all(a, map)),
        Expr::Apply(f, a) => {
            let f = without_projections(*f, s, fields, map);
            Expr::Apply(Box::new(f), all(a, map))
        }
        Expr::Let(x, v, b) => {
            let v = without_projections(*v, s, fields, map);
            let b = without_projections(*b, s, fields, map);
            Expr::Let(x, Box::new(v), Box::new(b))
        }
        Expr::Match(x, k, arms) => {
            let x = without_projections(*x, s, fields, map);
            let arms = arms
                .into_iter()
                .map(|a| Arm {
                    body: without_projections(a.body, s, fields, map),
                    ..a
                })
                .collect();
            Expr::Match(Box::new(x), k, arms)
        }
        Expr::NumSwitch(x, arms, d) => {
            let x = without_projections(*x, s, fields, map);
            let arms = arms
                .into_iter()
                .map(|(n, b)| (n, without_projections(b, s, fields, map)))
                .collect();
            let d = without_projections(*d, s, fields, map);
            Expr::NumSwitch(Box::new(x), arms, Box::new(d))
        }
        Expr::If(c, t, f) => {
            let c = without_projections(*c, s, fields, map);
            let t = without_projections(*t, s, fields, map);
            let f = without_projections(*f, s, fields, map);
            Expr::If(Box::new(c), Box::new(t), Box::new(f))
        }
    }
}

/// A value that's free to copy: reading it does no work worth sharing.
pub(crate) fn trivial(e: &Expr) -> bool {
    match e {
        Expr::Local(_)
        | Expr::Captured(_)
        | Expr::Global(_)
        | Expr::Erased
        | Expr::Lit(_)
        | Expr::DoneK => true,
        Expr::Ctor(_, _, fields) => fields.is_empty(),
        _ => false,
    }
}

/// An expression that reads no variables: it means the same anywhere.
fn closed(e: &Expr) -> bool {
    match e {
        Expr::Global(_) | Expr::Erased | Expr::Lit(_) | Expr::DoneK => true,
        Expr::PartialApp(_, a) | Expr::Closure(_, a) | Expr::Ctor(_, _, a) => a.iter().all(closed),
        _ => false,
    }
}

/// Whether [`Cx::lift`] takes `e` apart: closed but for the variables
/// `bound` by its own `let`s.
fn liftable(e: &Expr, bound: &mut Vec<Slot>) -> bool {
    match e {
        Expr::Local(s) => bound.contains(s),
        Expr::Global(_) | Expr::Erased | Expr::Lit(_) | Expr::DoneK => true,
        Expr::Ctor(_, _, a) | Expr::PartialApp(_, a) | Expr::Closure(_, a) => {
            a.iter().all(|x| liftable(x, bound))
        }
        Expr::Let(s, v, b) => {
            if !liftable(v, bound) {
                return false;
            }
            bound.push(*s);
            let ok = liftable(b, bound);
            bound.pop();
            ok
        }
        _ => false,
    }
}

/// A constant that's cheap to copy into a lambda: no allocation to repeat.
fn constant(e: &Expr) -> bool {
    match e {
        Expr::Global(_) | Expr::Erased | Expr::Lit(_) | Expr::DoneK => true,
        Expr::Ctor(_, _, a) => a.is_empty(),
        _ => false,
    }
}

/// Whether `e` branches: its value is one of several leaves.
fn branching(e: &Expr) -> bool {
    match e {
        Expr::If(..) | Expr::Match(..) | Expr::NumSwitch(..) => true,
        Expr::Let(_, _, b) => branching(b),
        _ => false,
    }
}

/// Whether `e` makes a function: a closure or a partial application.
fn builds_function(e: &Expr) -> bool {
    matches!(e, Expr::Closure(..) | Expr::PartialApp(..)) || children(e).any(builds_function)
}

/// Whether `e` applies variable `s` to exactly `n` arguments.
fn applies(e: &Expr, s: Slot, n: usize) -> bool {
    matches!(e, Expr::Apply(f, args) if args.len() == n && matches!(**f, Expr::Local(t) if t == s))
        || children(e).any(|x| applies(x, s, n))
}

/// Whether `f` holds of one of `e`'s leaves.
fn some_leaf(e: &Expr, f: &mut dyn FnMut(&Expr) -> bool) -> bool {
    match e {
        Expr::If(_, t, e) => some_leaf(t, f) || some_leaf(e, f),
        Expr::Match(_, _, arms) => arms.iter().any(|a| some_leaf(&a.body, f)),
        Expr::NumSwitch(_, arms, d) => arms.iter().any(|(_, b)| some_leaf(b, f)) || some_leaf(d, f),
        Expr::Let(_, _, b) => some_leaf(b, f),
        Expr::Unreachable => false,
        leaf => f(leaf),
    }
}

/// How many leaves `e` has (unreachable ones don't count).
fn leaves(e: &Expr) -> usize {
    match e {
        Expr::If(_, t, e) => leaves(t) + leaves(e),
        Expr::Match(_, _, arms) => arms.iter().map(|a| leaves(&a.body)).sum(),
        Expr::NumSwitch(_, arms, d) => {
            arms.iter().map(|(_, b)| leaves(b)).sum::<usize>() + leaves(d)
        }
        Expr::Let(_, _, b) => leaves(b),
        Expr::Unreachable => 0,
        _ => 1,
    }
}

// --------------------------------------------------------------- renaming

/// Copies an expression with each variable it binds given a fresh slot,
/// and the free ones replaced as `map` says (a callee's parameters by its
/// arguments, say), and what a lambda captured by `captures`.
struct Renamer<'a> {
    map: HashMap<Slot, Expr>,
    next: &'a mut Slot,
    captures: Option<&'a [Expr]>,
}

impl<'a> Renamer<'a> {
    fn new(next: &'a mut Slot, captures: Option<&'a [Expr]>) -> Self {
        Renamer {
            map: HashMap::default(),
            next,
            captures,
        }
    }

    fn fresh(&mut self, s: Slot) -> (Slot, Option<Expr>) {
        let n = *self.next;
        *self.next += 1;
        (n, self.map.insert(s, Expr::Local(n)))
    }

    fn restore(&mut self, s: Slot, old: Option<Expr>) {
        match old {
            Some(e) => self.map.insert(s, e),
            None => self.map.remove(&s),
        };
    }

    fn all(&mut self, es: &[Expr]) -> Vec<Expr> {
        es.iter().map(|e| self.expr(e)).collect()
    }

    fn expr(&mut self, e: &Expr) -> Expr {
        match e {
            Expr::Local(s) => self.map.get(s).cloned().unwrap_or(Expr::Local(*s)),
            Expr::Captured(i) => match self.captures {
                Some(c) => c[*i as usize].clone(),
                None => Expr::Captured(*i),
            },
            Expr::Global(_) | Expr::Erased | Expr::Lit(_) | Expr::DoneK | Expr::Unreachable => {
                e.clone()
            }
            Expr::Call(g, a) => Expr::Call(*g, self.all(a)),
            Expr::Prim(op, a) => Expr::Prim(*op, self.all(a)),
            Expr::PartialApp(g, a) => Expr::PartialApp(*g, self.all(a)),
            Expr::Apply(f, a) => Expr::Apply(Box::new(self.expr(f)), self.all(a)),
            Expr::Closure(l, a) => Expr::Closure(*l, self.all(a)),
            Expr::Ctor(t, c, a) => Expr::Ctor(*t, *c, self.all(a)),
            Expr::Let(s, v, b) => {
                let v = self.expr(v);
                let (n, old) = self.fresh(*s);
                let b = self.expr(b);
                self.restore(*s, old);
                Expr::Let(n, Box::new(v), Box::new(b))
            }
            Expr::Match(x, k, arms) => {
                let x = self.expr(x);
                let arms = arms
                    .iter()
                    .map(|arm| {
                        let mut saved = Vec::new();
                        let fields = arm
                            .fields
                            .iter()
                            .map(|(i, s)| {
                                let (n, old) = self.fresh(*s);
                                saved.push((*s, old));
                                (*i, n)
                            })
                            .collect();
                        let body = self.expr(&arm.body);
                        for (s, old) in saved.into_iter().rev() {
                            self.restore(s, old);
                        }
                        Arm {
                            ctor: arm.ctor,
                            fields,
                            body,
                        }
                    })
                    .collect();
                Expr::Match(Box::new(x), *k, arms)
            }
            Expr::NumSwitch(x, arms, d) => Expr::NumSwitch(
                Box::new(self.expr(x)),
                arms.iter()
                    .map(|(n, b)| (n.clone(), self.expr(b)))
                    .collect(),
                Box::new(self.expr(d)),
            ),
            Expr::If(c, t, e) => Expr::If(
                Box::new(self.expr(c)),
                Box::new(self.expr(t)),
                Box::new(self.expr(e)),
            ),
        }
    }
}

/// `e` with a slot from `next` on for each variable it binds.
pub(crate) fn renamed(e: &Expr, next: &mut Slot) -> Expr {
    Renamer::new(next, None).expr(e)
}

/// Function body `body` given `args` (trivial expressions) in place of its parameters, with fresh slots from `next` on.
pub(crate) fn applied(body: &Expr, args: Vec<Expr>, next: &mut Slot) -> Expr {
    let mut renamer = Renamer::new(next, None);
    renamer.map = (0..).zip(args).collect();
    renamer.expr(body)
}

/// Packs a body's slots again after simplifying: each variable gets the
/// lowest slot free in its scope, and sibling scopes share slots, as
/// lowering gives them out.
struct Packer {
    map: HashMap<Slot, Slot>,
    depth: Slot,
    max: Slot,
}

impl Packer {
    fn bind(&mut self, s: Slot) -> (Slot, Option<Slot>) {
        let n = self.depth;
        self.depth += 1;
        self.max = self.max.max(self.depth);
        (n, self.map.insert(s, n))
    }

    fn unbind(&mut self, s: Slot, old: Option<Slot>) {
        match old {
            Some(o) => self.map.insert(s, o),
            None => self.map.remove(&s),
        };
        self.depth -= 1;
    }

    fn all(&mut self, es: Vec<Expr>) -> Vec<Expr> {
        es.into_iter().map(|e| self.expr(e)).collect()
    }

    fn expr(&mut self, e: Expr) -> Expr {
        match e {
            Expr::Local(s) => Expr::Local(self.map.get(&s).copied().unwrap_or(s)),
            Expr::Captured(_)
            | Expr::Global(_)
            | Expr::Erased
            | Expr::Lit(_)
            | Expr::DoneK
            | Expr::Unreachable => e,
            Expr::Call(g, a) => Expr::Call(g, self.all(a)),
            Expr::Prim(op, a) => Expr::Prim(op, self.all(a)),
            Expr::PartialApp(g, a) => Expr::PartialApp(g, self.all(a)),
            Expr::Apply(f, a) => {
                let f = self.expr(*f);
                Expr::Apply(Box::new(f), self.all(a))
            }
            Expr::Closure(l, a) => Expr::Closure(l, self.all(a)),
            Expr::Ctor(t, c, a) => Expr::Ctor(t, c, self.all(a)),
            Expr::Let(s, v, b) => {
                let v = self.expr(*v);
                let (n, old) = self.bind(s);
                let b = self.expr(*b);
                self.unbind(s, old);
                Expr::Let(n, Box::new(v), Box::new(b))
            }
            Expr::Match(x, k, arms) => {
                let x = self.expr(*x);
                let arms = arms
                    .into_iter()
                    .map(|arm| {
                        let mut saved = Vec::new();
                        let fields = arm
                            .fields
                            .iter()
                            .map(|(i, s)| {
                                let (n, old) = self.bind(*s);
                                saved.push((*s, old));
                                (*i, n)
                            })
                            .collect();
                        let body = self.expr(arm.body);
                        for (s, old) in saved.into_iter().rev() {
                            self.unbind(s, old);
                        }
                        Arm {
                            ctor: arm.ctor,
                            fields,
                            body,
                        }
                    })
                    .collect();
                Expr::Match(Box::new(x), k, arms)
            }
            Expr::NumSwitch(x, arms, d) => {
                let x = self.expr(*x);
                let arms = arms.into_iter().map(|(n, b)| (n, self.expr(b))).collect();
                let d = self.expr(*d);
                Expr::NumSwitch(Box::new(x), arms, Box::new(d))
            }
            Expr::If(c, t, e) => {
                let c = self.expr(*c);
                let t = self.expr(*t);
                let e = self.expr(*e);
                Expr::If(Box::new(c), Box::new(t), Box::new(e))
            }
        }
    }
}

// ------------------------------------------------------------- simplifying

/// What's known about a slot's value.
#[derive(Clone)]
enum Known {
    /// It's this expression, free to copy: read it instead.
    Alias(Expr),
    /// A constructor of this type with these fields (trivial expressions).
    Ctor(TypeId, u32, Vec<Expr>),
    /// A closure or partial application of trivial values: applying it
    /// is a call.
    Fun(Expr),
    /// A closure or partial application of such values and trivial ones,
    /// nested (`List.decEq (x y => d x y)` partly applied): not applied
    /// where it's read, which would build the inner ones again, but a
    /// shape a copy can be made for ([`Simp::shape`]).
    Nested(Expr),
    /// A constructor of such values and of constructors of the same kind
    /// (a literal list of closures): not read where it's used, which would
    /// build it again, but a shape a copy can be unrolled over
    /// ([`Simp::spine`]).
    Data(Expr),
}

struct Simp<'a> {
    cx: &'a mut Cx,
    /// The next fresh slot.
    next: Slot,
    env: HashMap<Slot, Known>,
    fuel: u32,
    depth: u32,
    global: Option<usize>,
    /// The types whose single constructor (a list's end) [`Simp::spine`]
    /// takes as a chain: in a call an unrolled copy makes of what it was
    /// copied from, the types of the chains it was copied for.
    spine_end: Vec<TypeId>,
    /// The variables bound to records built inside a function value
    /// ([`Simp::records_out`]).
    records: HashSet<Slot>,
    /// The variables bound to a closure whose only use is the one
    /// application of it ([`Simp::used_up`]).
    once: HashSet<Slot>,
}

impl Simp<'_> {
    fn fresh(&mut self) -> Slot {
        let n = self.next;
        self.next += 1;
        n
    }

    /// A copy of `e` with fresh slots for what it binds, and `map` for
    /// what it reads.
    fn copy(&mut self, e: &Expr, map: HashMap<Slot, Expr>, captures: Option<&[Expr]>) -> Expr {
        let mut r = Renamer {
            map,
            next: &mut self.next,
            captures,
        };
        r.expr(e)
    }

    /// The truth value of `e`, if it's known.
    fn truth(&self, e: &Expr) -> Option<bool> {
        let bool_ = self.cx.types.bool_?;
        let tag = match e {
            Expr::Ctor(t, c, f) if *t == bool_ && f.is_empty() => *c,
            // Only a `Bool`: another type's constructor can have the same tag.
            Expr::Local(s) => match self.env.get(s) {
                Some(Known::Ctor(t, c, _)) if *t == bool_ => *c,
                _ => return None,
            },
            _ => return None,
        };
        Some(tag == self.cx.true_)
    }

    /// Records what's known about `slot`, bound to `value`.
    fn learn(&mut self, slot: Slot, value: &Expr) {
        match value {
            Expr::Ctor(t, c, fields) if fields.iter().all(trivial) => {
                self.env.insert(slot, Known::Ctor(*t, *c, fields.clone()));
            }
            Expr::Closure(_, caps) | Expr::PartialApp(_, caps) if caps.iter().all(trivial) => {
                self.env.insert(slot, Known::Fun(value.clone()));
            }
            Expr::Closure(..) | Expr::PartialApp(..) if function_value(value) => {
                self.env.insert(slot, Known::Nested(value.clone()));
            }
            Expr::Ctor(..) if self.cx.unroll && data_value(value) => {
                self.env.insert(slot, Known::Data(value.clone()));
            }
            _ => {}
        }
    }

    /// Binds every field of `arm` (a constructor of type `t`) to a slot,
    /// fresh ones for those it didn't bind, and returns them in order.
    fn complete_fields(&mut self, t: TypeId, arm: &mut Arm) -> Vec<Expr> {
        let n = self.cx.ctor_arity[t.0 as usize][arm.ctor as usize];
        let mut fields = Vec::with_capacity(n);
        for i in 0..n {
            let i = u32::try_from(i).expect("fields fit");
            let slot = match arm.fields.iter().find(|(j, _)| *j == i) {
                Some((_, slot)) => *slot,
                None => {
                    let slot = self.fresh();
                    arm.fields.push((i, slot));
                    slot
                }
            };
            fields.push(Expr::Local(slot));
        }
        arm.fields.sort_by_key(|(i, _)| *i);
        fields
    }

    /// A `Nat` operation on literals, or an `Int` operation, comparison or
    /// `Text.length`, computed now.
    fn fold(&self, e: Expr) -> Expr {
        let truth = |b: bool| match self.cx.types.bool_ {
            Some(t) => Expr::Ctor(
                t,
                if b { self.cx.true_ } else { self.cx.false_ },
                Vec::new(),
            ),
            None => e.clone(),
        };
        match &e {
            Expr::Prim(PrimOp::Nat(op), args) => {
                let [Expr::Lit(Lit::Nat(a)), Expr::Lit(Lit::Nat(b))] = &args[..] else {
                    return e;
                };
                match op {
                    Native::Add => Expr::Lit(Lit::Nat(a + b)),
                    Native::Mul => Expr::Lit(Lit::Nat(a * b)),
                    // `Nat` subtraction stops at zero.
                    Native::Sub => Expr::Lit(Lit::Nat(if a >= b { a - b } else { BigUint::ZERO })),
                    Native::Leq => truth(a <= b),
                    Native::EqNat => truth(a == b),
                    _ => e.clone(),
                }
            }
            Expr::Prim(PrimOp::Int(op), args) => {
                use IntNative::*;
                match (op, &args[..]) {
                    (IntAdd, [Expr::Lit(Lit::Int(a)), Expr::Lit(Lit::Int(b))]) => {
                        Expr::Lit(Lit::Int(a + b))
                    }
                    (IntSub, [Expr::Lit(Lit::Int(a)), Expr::Lit(Lit::Int(b))]) => {
                        Expr::Lit(Lit::Int(a - b))
                    }
                    (IntMul, [Expr::Lit(Lit::Int(a)), Expr::Lit(Lit::Int(b))]) => {
                        Expr::Lit(Lit::Int(a * b))
                    }
                    (IntNeg, [Expr::Lit(Lit::Int(a))]) => Expr::Lit(Lit::Int(-a)),
                    (IntLeq, [Expr::Lit(Lit::Int(a)), Expr::Lit(Lit::Int(b))]) => truth(a <= b),
                    (IntLess, [Expr::Lit(Lit::Int(a)), Expr::Lit(Lit::Int(b))]) => truth(a < b),
                    (DecEqInt, [Expr::Lit(Lit::Int(a)), Expr::Lit(Lit::Int(b))]) => truth(a == b),
                    _ => e.clone(),
                }
            }
            Expr::Prim(PrimOp::IntEqual, args) => {
                let [Expr::Lit(Lit::Int(a)), Expr::Lit(Lit::Int(b))] = &args[..] else {
                    return e;
                };
                truth(a == b)
            }
            Expr::Prim(PrimOp::Text(TextNative::TextLength), args) => {
                let [Expr::Lit(Lit::Text(t))] = &args[..] else {
                    return e;
                };
                // A text's length counts Unicode scalar values, not bytes.
                Expr::Lit(Lit::Nat(BigUint::from(t.chars().count() as u64)))
            }
            _ => e.clone(),
        }
    }

    /// `let slot = value; body`, `value` simplified already, `body` not.
    fn let_(&mut self, slot: Slot, value: Expr, body: Expr) -> Expr {
        self.let_with(slot, value, |s| s.simp(body))
    }

    /// `let slot = value; body`, `value` simplified already, and `body`
    /// what `simp_body` makes in the scope of what's known about it.
    fn let_with(
        &mut self,
        slot: Slot,
        value: Expr,
        simp_body: impl FnOnce(&mut Self) -> Expr,
    ) -> Expr {
        if trivial(&value) {
            self.env.insert(slot, Known::Alias(value));
            let out = simp_body(self);
            self.env.remove(&slot);
            return out;
        }
        // `let f = (let a = e; closure of a); body` is `let a = e; let f =
        // closure of a; body`, so that `f` is known to be the closure
        // ([`Simp::learn`]) and can be applied directly or specialised on.
        // So too for a record of such functions, as an instance built
        // where it's used (`Pair.instOrd Nat.instOrd Position.instOrd`
        // inlined). Slots are renamed apart, so `a` captures nothing in
        // `body`.
        if let Expr::Let(..) = &value
            && (makes_function(&value) || makes_record(&value))
        {
            let Expr::Let(inner, v, b) = value else {
                unreachable!("matched above")
            };
            let rest: Box<dyn FnOnce(&mut Self) -> Expr + '_> =
                Box::new(move |s| s.let_with(slot, *b, simp_body));
            return self.let_with(inner, *v, rest);
        }
        // A function holding a record built there, likewise.
        if self.holds_record(&value) {
            let mut lets = Vec::new();
            let value = self.records_out(value, &mut lets);
            lets.reverse();
            return self.with_lets(lets, |s| s.let_with(slot, value, simp_body));
        }
        // `let r = C(…, closure, …); body` is `let f = closure; let r =
        // C(…, f, …); body`: the same functions built, in the same order,
        // but `r` is now known to be `C` of trivial fields, so a match on
        // it takes its arm and a method read from it is known
        // ([`Simp::learn`]).
        // So too for a small literal of such values (`[p, q, r]`), so that
        // a copy unrolled over it takes its arms ([`Simp::spine`]), and for
        // a record with a known function among other fields (`Parse.Literal`
        // of characters read at run time and `Text.sameChar`), so that the
        // function read from it is known. Not a request (`Call(L(op),
        // done-k)`), whose operation's argument (`%literal(%mk(chars"do()",
        // …))`) stays in place: with it split into `let`s, handler removal
        // made no twin of scan's `instruction` and its operations went
        // back to the effect runtime (SW-7388).
        if let Expr::Ctor(t, _, fields) = &value
            && Some(*t) != self.cx.types.comp
            && (makes_record(&value)
                || (self.cx.unroll && small_data(&value))
                || fields.iter().any(|f| self.known_function(f).is_some()))
            && !fields.iter().all(trivial)
        {
            let Expr::Ctor(t, c, fields) = value else {
                unreachable!("matched above")
            };
            let mut lets = Vec::new();
            let fields = fields
                .into_iter()
                .map(|f| {
                    if trivial(&f) {
                        f
                    } else {
                        let n = self.fresh();
                        lets.push((n, f));
                        Expr::Local(n)
                    }
                })
                .collect();
            return self.let_all(lets, slot, Expr::Ctor(t, c, fields), Box::new(simp_body));
        }
        // `let a = (match s { C(f…) => e }); body`, with one arm that can
        // happen (a projection out of a record or pair): the body moves into
        // the arm, where `s` is known to be `C(f…)`, so that a later match on
        // `s` (the other projection) needs no test.
        if let Expr::Match(x, MatchKind::Data(t), arms) = &value
            && let Expr::Local(s) = **x
            && arms
                .iter()
                .filter(|a| !matches!(a.body, Expr::Unreachable))
                .count()
                == 1
        {
            let t = *t;
            let Expr::Match(x, k, mut arms) = value else {
                unreachable!("matched above")
            };
            let at = arms
                .iter()
                .position(|a| !matches!(a.body, Expr::Unreachable))
                .expect("one arm");
            let arm_body = std::mem::replace(&mut arms[at].body, Expr::Unreachable);
            let fields = self.complete_fields(t, &mut arms[at]);
            let old = self.env.insert(s, Known::Ctor(t, arms[at].ctor, fields));
            let body = self.let_with(slot, arm_body, simp_body);
            match old {
                Some(o) => self.env.insert(s, o),
                None => self.env.remove(&s),
            };
            arms[at].fields.retain(|(_, f)| reads(&body, *f) > 0);
            arms[at].body = body;
            return Expr::Match(x, k, arms);
        }
        self.learn(slot, &value);
        let body = simp_body(self);
        self.env.remove(&slot);
        let mut value = value;
        // A call whose result, one of a few constructors, is taken apart at
        // once: inlined, so that case of case below meets each constructor
        // with its arm.
        if let Expr::Match(x, MatchKind::Data(t), arms) = &body
            && matches!(**x, Expr::Local(s) if s == slot)
            && let Expr::Call(h, _) = &value
            && reads(&body, slot) == 1
            && let Some(context) = self.selector(*h, *t, arms)
        {
            self.fuel -= 1;
            let Expr::Call(_, args) = value else {
                unreachable!("matched above")
            };
            debug_assert_eq!(context.params as usize, args.len());
            value = self.instantiate(&context.body, args, None, &[]);
            if let Expr::Ctor(..) = value {
                return self.let_(slot, value, body);
            }
        }
        match reads(&body, slot) {
            // Nothing reads it: it needn't be computed.
            0 => return body,
            // Read once, first thing: no need for the variable.
            1 if matches!(body, Expr::Local(s) if s == slot) => return value,
            1 if !branching(&value)
                && matches!(&body, Expr::If(c, ..) if matches!(**c, Expr::Local(s) if s == slot)) =>
            {
                let Expr::If(_, t, e) = body else {
                    unreachable!()
                };
                return Expr::If(Box::new(value), t, e);
            }
            // Case of case: the body only takes it apart.
            1 if self.fuel > 0 && branching(&value) && leaves(&value) >= 2 => {
                let scrutinised = match &body {
                    Expr::Match(x, ..) | Expr::If(x, ..) => {
                        matches!(**x, Expr::Local(s) if s == slot)
                    }
                    _ => false,
                };
                // Each leaf a constructor: the match takes one arm there.
                let known = match &body {
                    Expr::Match(_, MatchKind::Data(t), arms) => ctor_leaves(&value)
                        .and_then(|leaves| pushed(arms, *t, &leaves))
                        .is_some_and(|n| n <= KNOWN_PUSH_SIZE),
                    _ => false,
                };
                if scrutinised && (known || size(&body) * (leaves(&value) - 1) <= PUSH_SIZE) {
                    self.fuel -= 1;
                    return self.map_leaves(value, &mut |s, leaf| {
                        let n = s.fresh();
                        let copy =
                            s.copy(&body, HashMap::from_iter([(slot, Expr::Local(n))]), None);
                        let value = leaf;
                        s.let_(n, value, copy)
                    });
                }
            }
            _ => {}
        }
        Expr::Let(slot, Box::new(value), Box::new(body))
    }

    /// `let`s of `lets` in order, then `let slot = value; body`, each value
    /// simplified already ([`Simp::let_with`]). `value` names the `lets`'
    /// slots, so it's read again where they're bound: a `let` that became
    /// an alias is gone, and its slot reads as what it's an alias of.
    fn let_all(
        &mut self,
        mut lets: Vec<(Slot, Expr)>,
        slot: Slot,
        value: Expr,
        simp_body: Box<dyn FnOnce(&mut Self) -> Expr + '_>,
    ) -> Expr {
        if lets.is_empty() {
            let value = self.simp(value);
            return self.let_with(slot, value, simp_body);
        }
        let (n, v) = lets.remove(0);
        self.let_with(n, v, move |s| s.let_all(lets, slot, value, simp_body))
    }

    /// `e` with each of its leaves replaced by `f` of it.
    fn map_leaves(&mut self, e: Expr, f: &mut dyn FnMut(&mut Self, Expr) -> Expr) -> Expr {
        match e {
            Expr::If(c, t, e) => {
                let t = self.map_leaves(*t, f);
                let e = self.map_leaves(*e, f);
                if self.truth(&t) == Some(true) && self.truth(&e) == Some(false) {
                    return *c;
                }
                Expr::If(c, Box::new(t), Box::new(e))
            }
            Expr::Match(x, k, arms) => Expr::Match(
                x,
                k,
                arms.into_iter()
                    .map(|arm| Arm {
                        ctor: arm.ctor,
                        fields: arm.fields,
                        body: self.map_leaves(arm.body, f),
                    })
                    .collect(),
            ),
            Expr::NumSwitch(x, arms, d) => {
                let arms = arms
                    .into_iter()
                    .map(|(n, b)| (n, self.map_leaves(b, f)))
                    .collect();
                let d = self.map_leaves(*d, f);
                Expr::NumSwitch(x, arms, Box::new(d))
            }
            Expr::Let(s, v, b) => Expr::Let(s, v, Box::new(self.map_leaves(*b, f))),
            Expr::Unreachable => Expr::Unreachable,
            leaf => f(self, leaf),
        }
    }

    fn all(&mut self, es: Vec<Expr>) -> Vec<Expr> {
        es.into_iter().map(|e| self.simp(e)).collect()
    }

    fn simp(&mut self, e: Expr) -> Expr {
        match e {
            Expr::Local(s) => match self.env.get(&s) {
                Some(Known::Alias(e)) => e.clone(),
                _ => Expr::Local(s),
            },
            Expr::Global(g) => match self.cx.aliases[g.0 as usize] {
                Some(f) => Expr::Global(f),
                None => e,
            },
            Expr::Captured(_) | Expr::Erased | Expr::Lit(_) | Expr::DoneK | Expr::Unreachable => e,
            Expr::Let(s, v, b) => {
                let v = self.simp(*v);
                self.let_(s, v, *b)
            }
            Expr::Call(g, args) => {
                let args = self.all(args);
                self.call(g, args)
            }
            Expr::Prim(op, args) => {
                let args = self.all(args);
                self.native(op, args)
            }
            Expr::PartialApp(g, args) => Expr::PartialApp(g, self.all(args)),
            Expr::Ctor(t, c, args) => Expr::Ctor(t, c, self.all(args)),
            Expr::Closure(l, caps) => {
                let caps = self.all(caps);
                self.closure(l, caps)
            }
            Expr::Apply(f, args) => {
                let f = self.simp(*f);
                let args = self.all(args);
                self.apply(f, args)
            }
            Expr::If(c, t, e) => {
                let c = self.simp(*c);
                self.if_(c, *t, *e)
            }
            Expr::NumSwitch(x, arms, d) => {
                let x = self.simp(*x);
                if let Expr::Lit(Lit::Nat(n)) = &x {
                    let body = arms
                        .into_iter()
                        .find(|(m, _)| m == n)
                        .map_or(*d, |(_, b)| b);
                    return self.simp(body);
                }
                let arms = arms.into_iter().map(|(n, b)| (n, self.simp(b))).collect();
                let d = self.simp(*d);
                Expr::NumSwitch(Box::new(x), arms, Box::new(d))
            }
            Expr::Match(x, k, arms) => {
                let x = self.simp(*x);
                self.match_(x, k, arms)
            }
        }
    }

    /// Takes records apart before the expressions that read their fields
    /// more than once, in simplified code. `{ w | map = w.map.insert k v }`
    /// builds its constructor from `insert`'s result and `w.check`, so `w`
    /// would stay alive while `insert` runs and the map be shared; taken
    /// apart first, `w`'s cell (if nothing else holds it) gives up its
    /// fields, the map is passed on unshared, and the cell is reused for
    /// the new record, as in `match w with | { map, seed, check } => …`.
    ///
    /// An expression qualifies if it reads a field of a variable wherever
    /// it's evaluated (not only in a branch) and reads the variable again,
    /// a field or the whole: a constructor, a call, a native, a closure,
    /// a `let` whose value reads the field, or an `if`, number switch or
    /// `match` whose condition or scrutinee hands the field to an array
    /// change or a call, with the variable read again (perhaps in a
    /// branch) but never whole: `if (d.left.push 1).size > 3 then
    /// d.right.size else 0` pushes onto an unshared `left`. Only a type
    /// with one constructor is taken apart, so the match can't fail
    /// wherever it's put. Everything here is pure, so reading the fields
    /// earlier changes no result; a field read early is held a little
    /// longer, until its last use.
    ///
    /// The elaborator's cost model relies on this pass: its in-place
    /// verdict for a change to one field of an unshared record
    /// (`last_use` in crates/elab/src/consume.rs, and the `time` it
    /// charges) assumes the runtime takes each field out on its own
    /// wherever this pass does. A shape this pass leaves whole while
    /// another field is read later makes the change copy, and `f.time`
    /// undercount it.
    fn take_apart(&mut self, e: Expr) -> Expr {
        let e = match self.taken_apart_first(&e) {
            Some((s, t)) => {
                let n = self.cx.ctor_arity[t.0 as usize][0];
                let fields: Vec<Slot> = (0..n).map(|_| self.fresh()).collect();
                let mut map = HashMap::default();
                let body = without_projections(e, s, &fields, &mut map);
                let body = self.copy(&body, map, None);
                let fields = fields
                    .into_iter()
                    .enumerate()
                    .filter(|(_, f)| reads(&body, *f) > 0)
                    .map(|(i, f)| (u32::try_from(i).expect("fields fit"), f))
                    .collect();
                let arm = Arm {
                    ctor: 0,
                    fields,
                    body,
                };
                Expr::Match(Box::new(Expr::Local(s)), MatchKind::Data(t), vec![arm])
            }
            None => e,
        };
        match e {
            Expr::Local(_)
            | Expr::Captured(_)
            | Expr::Global(_)
            | Expr::Erased
            | Expr::Lit(_)
            | Expr::DoneK
            | Expr::Unreachable => e,
            Expr::Call(g, a) => Expr::Call(g, self.take_apart_all(a)),
            Expr::Prim(op, a) => Expr::Prim(op, self.take_apart_all(a)),
            Expr::PartialApp(g, a) => Expr::PartialApp(g, self.take_apart_all(a)),
            Expr::Closure(l, a) => Expr::Closure(l, self.take_apart_all(a)),
            Expr::Ctor(t, c, a) => Expr::Ctor(t, c, self.take_apart_all(a)),
            Expr::Apply(f, a) => Expr::Apply(Box::new(self.take_apart(*f)), self.take_apart_all(a)),
            Expr::Let(s, v, b) => Expr::Let(
                s,
                Box::new(self.take_apart(*v)),
                Box::new(self.take_apart(*b)),
            ),
            Expr::Match(x, k, arms) => Expr::Match(
                Box::new(self.take_apart(*x)),
                k,
                arms.into_iter()
                    .map(|a| Arm {
                        body: self.take_apart(a.body),
                        ..a
                    })
                    .collect(),
            ),
            Expr::NumSwitch(x, arms, d) => Expr::NumSwitch(
                Box::new(self.take_apart(*x)),
                arms.into_iter()
                    .map(|(n, b)| (n, self.take_apart(b)))
                    .collect(),
                Box::new(self.take_apart(*d)),
            ),
            Expr::If(c, t, f) => Expr::If(
                Box::new(self.take_apart(*c)),
                Box::new(self.take_apart(*t)),
                Box::new(self.take_apart(*f)),
            ),
        }
    }

    fn take_apart_all(&mut self, es: Vec<Expr>) -> Vec<Expr> {
        es.into_iter().map(|e| self.take_apart(e)).collect()
    }

    /// A variable [`Simp::take_apart`] takes apart before `e`, and its
    /// type.
    fn taken_apart_first(&self, e: &Expr) -> Option<(Slot, TypeId)> {
        let mut found = Vec::new();
        match e {
            Expr::Let(_, v, _) => self.projections(v, &mut found),
            Expr::Call(_, a)
            | Expr::Prim(_, a)
            | Expr::PartialApp(_, a)
            | Expr::Closure(_, a)
            | Expr::Ctor(_, _, a) => a.iter().for_each(|x| self.projections(x, &mut found)),
            Expr::Apply(f, a) => {
                self.projections(f, &mut found);
                a.iter().for_each(|x| self.projections(x, &mut found));
            }
            // Only a variable whose field the condition may change, and
            // that nothing reads whole. Taken apart before the branches, a
            // cell that a branch would have found unshared (another holder
            // dropped as the branch starts) is unpacked while still shared,
            // so its branch can't reuse it: worth it only to save the
            // change's copy, and only if the record dies there anyway.
            Expr::If(x, ..) | Expr::NumSwitch(x, ..) | Expr::Match(x, ..) => {
                self.projections(x, &mut found);
                found.retain(|(s, _)| hands_on(x, *s) && !read_whole(e, *s));
            }
            _ => return None,
        }
        found.into_iter().find(|(s, _)| reads(e, *s) >= 2)
    }

    /// The variables of types with one constructor whose fields `e` reads
    /// wherever it's evaluated (not in a branch), and their types.
    fn projections(&self, e: &Expr, found: &mut Vec<(Slot, TypeId)>) {
        match e {
            Expr::Match(x, k, arms) => {
                if let Some(s) = self.projection(x, *k, arms)
                    && !found.iter().any(|(f, _)| *f == s.0)
                {
                    found.push(s);
                }
                self.projections(x, found);
            }
            Expr::Call(_, a)
            | Expr::Prim(_, a)
            | Expr::PartialApp(_, a)
            | Expr::Closure(_, a)
            | Expr::Ctor(_, _, a) => a.iter().for_each(|x| self.projections(x, found)),
            Expr::Apply(f, a) => {
                self.projections(f, found);
                a.iter().for_each(|x| self.projections(x, found));
            }
            Expr::Let(x, v, b) => {
                self.projections(v, found);
                self.projections(b, found);
                // Bound here, so it can't be taken apart before.
                found.retain(|(f, _)| f != x);
            }
            Expr::If(x, ..) | Expr::NumSwitch(x, ..) => self.projections(x, found),
            Expr::Local(_)
            | Expr::Captured(_)
            | Expr::Global(_)
            | Expr::Erased
            | Expr::Lit(_)
            | Expr::DoneK
            | Expr::Unreachable => {}
        }
    }

    /// The variable and type of a match of a variable whose type has one
    /// constructor.
    fn projection(&self, x: &Expr, k: MatchKind, arms: &[Arm]) -> Option<(Slot, TypeId)> {
        match (x, k, arms) {
            (Expr::Local(s), MatchKind::Data(t), [arm])
                if arm.ctor == 0 && self.cx.ctor_arity[t.0 as usize].len() == 1 =>
            {
                Some((*s, t))
            }
            _ => None,
        }
    }

    /// `if c then t else e`, `c` simplified already.
    fn if_(&mut self, c: Expr, t: Expr, e: Expr) -> Expr {
        if let Some(b) = self.truth(&c) {
            return self.simp(if b { t } else { e });
        }
        if self.fuel > 0
            && branching(&c)
            && leaves(&c) >= 2
            && (size(&t) + size(&e)) * (leaves(&c) - 1) <= PUSH_SIZE
        {
            self.fuel -= 1;
            return self.map_leaves(c, &mut |s, leaf| {
                let t = s.copy(&t, HashMap::default(), None);
                let e = s.copy(&e, HashMap::default(), None);
                s.if_(leaf, t, e)
            });
        }
        let known = |s: &mut Self, b: bool, body: Expr| {
            if let Expr::Local(slot) = &c
                && let Some(bool_) = s.cx.types.bool_
            {
                let tag = if b { s.cx.true_ } else { s.cx.false_ };
                let old = s.env.insert(*slot, Known::Ctor(bool_, tag, Vec::new()));
                let out = s.simp(body);
                match old {
                    Some(o) => s.env.insert(*slot, o),
                    None => s.env.remove(slot),
                };
                out
            } else {
                s.simp(body)
            }
        };
        let t = known(self, true, t);
        let e = known(self, false, e);
        if self.truth(&t) == Some(true) && self.truth(&e) == Some(false) {
            return c;
        }
        Expr::If(Box::new(c), Box::new(t), Box::new(e))
    }

    /// A match on `x` (simplified already).
    /// A character list literal's constructor and fields: `Nil`, or `Cons`
    /// of its first character and a literal of the rest, which stays a
    /// constant of the pool, shared and never built
    /// ([`unroll_chars_enabled`]).
    fn chars_ctor(&self, s: &str) -> Option<(u32, Vec<Expr>)> {
        if !self.cx.unroll_chars {
            return None;
        }
        let char_ = self.cx.types.char_?;
        let mut rest = s.chars();
        Some(match rest.next() {
            None => (self.cx.nil, Vec::new()),
            Some(c) => (
                self.cx.cons,
                vec![
                    Expr::Ctor(
                        char_,
                        self.cx.mk_char,
                        vec![Expr::Lit(Lit::Nat(u32::from(c).into()))],
                    ),
                    Expr::Lit(Lit::Chars(rest.as_str().into())),
                ],
            ),
        })
    }

    /// A character list literal ([`Lit::Chars`]) short enough to unroll a
    /// copy over, as [`Simp::spine`] does a literal list of constructors:
    /// its characters and its end, [`UNROLL_CELLS`] at most.
    fn short_chars(&self, e: &Expr) -> bool {
        matches!(e, Expr::Lit(Lit::Chars(s))
            if self.cx.unroll_chars
                && self.cx.types.char_.is_some()
                && s.chars().count() < UNROLL_CELLS)
    }

    /// Whether a call of global `i` with chain `shape` as argument `k`,
    /// in the body being simplified, starts a chain again rather than
    /// passing on the rest of the one a copy was made for: in `i`'s own
    /// body, or in a copy of it for a chain at least as long (`build m
    /// "ab".toList k`, where the literal is run out). Unrolled there, the
    /// copies would call one another round a ring (or one would call
    /// itself through a `let` between its cells), a recursion `trmc`
    /// doesn't see, so a list built so would take a frame per round where
    /// the function's own loop takes none (SW-7392 review). Not unrolled:
    /// the call stays the function's own. The same for a call of a
    /// function that calls this one back (`evens` starting `odds` on a
    /// literal): `trmc` loops such a group only while it is small. Only in
    /// a function that builds its result around a call of itself or of
    /// such a function ([`builds_around`]); elsewhere a ring of copies
    /// costs what the function's own recursion does (a parser's levels of
    /// precedence, started again inside brackets).
    fn restarts(&self, i: usize, k: usize, shape: &Expr) -> bool {
        let Some(h) = self.global else {
            return false;
        };
        let origin = |x: usize| self.cx.origin.get(&x).copied().unwrap_or(x);
        let o = origin(i);
        let own = origin(h);
        // A call of a function that calls this one back (`evens` starting
        // `odds` on a literal, `odds` starting `evens`): `trmc` loops the
        // two together, and copies unrolled here would make a ring of them
        // too long to.
        let together = |g: usize| {
            let g = origin(g);
            g != own && (g == o || self.cx.calls_back(g, own))
        };
        if own != o && !self.cx.calls_back(o, own) {
            return false;
        }
        // Taken out while it's being simplified: refused, not looked at.
        let GlobalKind::Function { body, .. } = &self.cx.globals[own].kind else {
            return true;
        };
        // Started where it would be a turn of the group's loop, not, say,
        // in a `let` whose value a `match` takes apart.
        if own != o && !tail_calls(&body.expr, &mut |g| origin(g) == o) {
            return false;
        }
        if !builds_around(&body.expr, own, &together) {
            return false;
        }
        if own != o {
            return true;
        }
        let made_for =
            (self.cx.chains_of.get(&h)).and_then(|chains| chains.iter().find(|(p, _)| *p == k));
        match made_for {
            Some((_, cells)) => chain_cells(shape) >= *cells,
            None => true,
        }
    }

    fn match_(&mut self, x: Expr, k: MatchKind, arms: Vec<Arm>) -> Expr {
        // A known constructor takes its arm: one of the type matched on. In
        // code that runs it always is; a handler twin made for a lambda of
        // another handler's code (`crate::direct::handlers`, `T::table`),
        // which never runs, may match on an answer of another type.
        let known: Option<(u32, Vec<Expr>)> = match (&x, k) {
            (Expr::Local(s), MatchKind::Data(t)) => match self.env.get(s) {
                Some(Known::Ctor(u, c, fields)) if *u == t => Some((*c, fields.clone())),
                _ => None,
            },
            (Expr::Ctor(u, c, fields), MatchKind::Data(t)) if *u == t => Some((*c, fields.clone())),
            (Expr::Global(g), MatchKind::Data(t)) => self.cx.consts[g.0 as usize]
                .as_deref()
                .and_then(|e| match e {
                    Expr::Ctor(u, c, fields) if *u == t => Some((*c, fields.clone())),
                    _ => None,
                }),
            (Expr::Lit(Lit::Chars(s)), MatchKind::Data(_)) => self.chars_ctor(s),
            (Expr::Lit(Lit::Nat(n)), MatchKind::Nat) => Some(if *n == BigUint::ZERO {
                (0, Vec::new())
            } else {
                (1, vec![Expr::Lit(Lit::Nat(n - 1u32))])
            }),
            _ => None,
        };
        let mut arms = arms;
        if let Some((c, fields)) = known
            && let Some(at) = arms.iter().position(|a| a.ctor == c)
        {
            let arm = arms.swap_remove(at);
            let mut lets = Vec::new();
            for (i, slot) in &arm.fields {
                let v = fields[*i as usize].clone();
                if trivial(&v) {
                    self.env.insert(*slot, Known::Alias(v));
                } else {
                    lets.push((*slot, v));
                }
            }
            let mut out = arm.body;
            for (slot, v) in lets.into_iter().rev() {
                out = Expr::Let(slot, Box::new(v), Box::new(out));
            }
            let out = self.simp(out);
            for (_, slot) in &arm.fields {
                self.env.remove(slot);
            }
            return out;
        }
        if let MatchKind::Data(t) = k {
            // A match on a `Bool` is an `if`.
            if Some(t) == self.cx.types.bool_ {
                let (t, e) = self.two(arms, self.cx.true_, self.cx.false_);
                return self.if_(x, t, e);
            }
        }
        // Otherwise each arm knows the constructor.
        let arms = arms
            .into_iter()
            .map(|mut arm| {
                let mut old = None;
                let mut learned = None;
                if let (Expr::Local(s), MatchKind::Data(t)) = (&x, k) {
                    let n = self.cx.ctor_arity[t.0 as usize][arm.ctor as usize];
                    let mut fields = Vec::with_capacity(n);
                    for i in 0..n {
                        let i = u32::try_from(i).expect("fields fit");
                        let slot = match arm.fields.iter().find(|(j, _)| *j == i) {
                            Some((_, slot)) => *slot,
                            None => {
                                let slot = self.fresh();
                                arm.fields.push((i, slot));
                                slot
                            }
                        };
                        fields.push(Expr::Local(slot));
                    }
                    arm.fields.sort_by_key(|(i, _)| *i);
                    old = self.env.insert(*s, Known::Ctor(t, arm.ctor, fields));
                    learned = Some(*s);
                }
                let body = self.simp(arm.body);
                if let Some(s) = learned {
                    match old.take() {
                        Some(o) => self.env.insert(s, o),
                        None => self.env.remove(&s),
                    };
                }
                let fields = arm
                    .fields
                    .into_iter()
                    .filter(|(_, slot)| reads(&body, *slot) > 0)
                    .collect();
                Arm {
                    ctor: arm.ctor,
                    fields,
                    body,
                }
            })
            .collect();
        Expr::Match(Box::new(x), k, arms)
    }

    /// The bodies of the arms for constructors `a` and `b` of a type with
    /// two constructors and no fields.
    fn two(&mut self, arms: Vec<Arm>, a: u32, b: u32) -> (Expr, Expr) {
        let mut x = None;
        let mut y = None;
        for arm in arms {
            if arm.ctor == a {
                x = Some(arm.body);
            } else if arm.ctor == b {
                y = Some(arm.body);
            }
        }
        (
            x.unwrap_or(Expr::Unreachable),
            y.unwrap_or(Expr::Unreachable),
        )
    }

    /// A call of global `g` with all its arguments (simplified already).
    fn call(&mut self, g: GlobalId, args: Vec<Expr>) -> Expr {
        let i = g.0 as usize;
        // Inlining a turn of a loop that a number counts down would inline
        // the next too, as often as the number says.
        let turn = args.iter().any(Self::counts) && self.cx.in_a_ring(i);
        if Some(i) != self.global
            && !turn
            && let Some(inline) = self.cx.inline[i].clone()
            && args.iter().any(|a| matches!(a, Expr::Closure(..)))
        {
            let (params, body) = &*inline;
            debug_assert_eq!(*params as usize, args.len());
            let used_up = self.used_up(body, &args);
            if !used_up.is_empty() {
                return self.instantiate_with(body, args, &[], &used_up, 0);
            }
        }
        if Some(i) != self.global
            && !turn
            && self.fuel > 0
            && self.depth < DEPTH
            && let Some(inline) = self.cx.inline[i].clone()
        {
            self.fuel -= 1;
            let (params, body) = &*inline;
            debug_assert_eq!(*params as usize, args.len());
            return self.instantiate(body, args, None, &[]);
        }
        if Some(i) != self.global
            && !turn
            && self.fuel > 0
            && self.depth < DEPTH
            && let Some(context) = self.cx.context[i].clone()
            && let ContextKind::Dispatches(p) = context.kind
            && let Expr::Match(_, MatchKind::Data(t), arms) = &context.body
            && self.dispatched(&args[p as usize], *t, arms)
        {
            self.fuel -= 1;
            debug_assert_eq!(context.params as usize, args.len());
            return self.instantiate(&context.body, args, None, &[]);
        }
        if let Some(at) = args.iter().position(|a| self.holds_record(a)) {
            return self.call_with_records(g, args, at);
        }
        let made_before = self.cx.globals.len();
        match self.specialise(g, &args) {
            // A copy for a character list literal, simplified as it was
            // made, may be small enough to inline: unrolled over the
            // literal, it ends in a copy that returns its count
            // (`lengthOnto` of `chars"mul("` is 4), and each copy before
            // it is one step. So may the last copy for any other chain,
            // which builds none of it: the first element's code is often
            // inlined where the list is known, so an unrolled loop that
            // called its last copy would take a step more than the loop
            // (SW-7500). (Not every copy: one for a literal list of
            // constructors that inlined the next would build more than
            // the original does, and be refused as worse.)
            Some(Expr::Call(h, rest))
                if h != g
                    && (args.iter().any(|a| self.short_chars(a)) || self.ends_chain(h))
                    && Some(h.0 as usize) != self.global
                    && self.fuel > 0
                    && self.depth < DEPTH
                    && self.cx.inline[h.0 as usize].is_some()
                    && !self.cx.reaches_itself(h.0 as usize) =>
            {
                let inline = self.cx.inline[h.0 as usize].clone().expect("checked");
                self.fuel -= 1;
                let (params, body) = &*inline;
                debug_assert_eq!(*params as usize, rest.len());
                self.instantiate(body, rest, None, &[])
            }
            Some(Expr::Call(h, args)) => {
                // The copy may take a known dictionary as an open value,
                // where the function it's for captured it (`step f` at the
                // order of pairs): copied again for that. Nothing then calls
                // the first copy, if it was made just now, so it doesn't
                // count: two counted for each such fold would leave a later
                // loop without the copy it could have had.
                if h != g
                    && self.cx.open_copies.contains_key(&(h.0 as usize))
                    && args.iter().any(|a| self.known_record(a))
                {
                    let uncalled = h.0 as usize >= made_before;
                    if uncalled {
                        self.cx.give_back(h.0 as usize);
                    }
                    if let Some(Expr::Call(h, args)) = self.specialise(h, &args) {
                        let args = self.without_unread(h, args);
                        return Expr::Call(h, args);
                    }
                }
                self.cx.take_again(h.0 as usize);
                let args = self.without_unread(h, args);
                Expr::Call(h, args)
            }
            Some(call) => call,
            None => {
                let args = self.without_unread(g, args);
                Expr::Call(g, args)
            }
        }
    }

    /// Whether `e` is a `Nat` literal that would unroll a loop counting it
    /// down more than [`UNROLL_CELLS`] times.
    fn counts(e: &Expr) -> bool {
        matches!(e, Expr::Lit(Lit::Nat(n)) if *n > BigUint::from(UNROLL_CELLS))
    }

    /// The parameters of a function of body `body` that it applies in one
    /// place and doesn't otherwise read, where the argument is a closure
    /// made for the call (`Decidable.andThen p (_ => q)`): putting the
    /// function's body and the closure's in place of the call copies
    /// nothing and leaves no closure. So it costs no fuel or depth, however
    /// many such calls nest, as the parts of a long `∧` or `∨` do. (A
    /// function whose test has several ways to the application holds one for
    /// each, as its body is simplified already, so it isn't one of these.
    /// Case of case may copy the result, by its size with the closure's body
    /// in it.)
    ///
    /// It ends without them: each step removes a closure written in the
    /// program and copies none. The closure's own body may hold more such
    /// calls, but only those written there, and a function whose body makes a
    /// function itself is left to the ordinary rule.
    fn used_up(&self, body: &Expr, args: &[Expr]) -> Vec<usize> {
        if builds_function(body) {
            return Vec::new();
        }
        (args.iter().enumerate())
            .filter(|(p, a)| match a {
                Expr::Closure(l, caps) => {
                    let p = u32::try_from(*p).expect("params fit");
                    let n = self.cx.lambdas[l.0 as usize].params as usize;
                    caps.iter().all(trivial) && reads(body, p) == 1 && applies(body, p, n)
                }
                _ => false,
            })
            .map(|(p, _)| p)
            .collect()
    }

    /// Whether `e` is a variable bound to a record of functions, such as a
    /// dictionary built from others.
    fn known_record(&self, e: &Expr) -> bool {
        matches!(e, Expr::Local(s) if matches!(self.env.get(s), Some(Known::Ctor(..))))
            && matches!(self.shape(e, &mut Vec::new(), 0), Some(Expr::Ctor(..)))
    }

    /// Whether `e`, under its `let`s, is a record with a function among its
    /// fields, as an instance dictionary is.
    fn makes_dictionary(&self, e: &Expr) -> bool {
        match e {
            Expr::Let(_, _, b) => self.makes_dictionary(b),
            Expr::Ctor(_, _, a) => {
                makes_record(e)
                    && a.iter()
                        .any(|x| function_value(x) || self.known_function(x).is_some())
            }
            _ => false,
        }
    }

    /// Whether `e` is a function holding such a record, built there.
    fn holds_record(&self, e: &Expr) -> bool {
        matches!(e, Expr::Closure(_, held) | Expr::PartialApp(_, held)
            if held.iter().any(|x| self.makes_dictionary(x)))
    }

    /// A call of `g` whose argument `at` is a function holding a record
    /// built there (`foldLeft first (step f)`, `step` given the order of
    /// pairs): the record bound by a `let` first, so that it is known.
    fn call_with_records(&mut self, g: GlobalId, mut args: Vec<Expr>, at: usize) -> Expr {
        let mut lets = Vec::new();
        args[at] = self.records_out(std::mem::replace(&mut args[at], Expr::Erased), &mut lets);
        lets.reverse();
        self.with_lets(lets, |s| s.call(g, args))
    }

    /// Function value `f` with the records it holds that are built there
    /// ([`Simp::makes_dictionary`]) read from variables, added to `lets`.
    fn records_out(&mut self, f: Expr, lets: &mut Vec<(Slot, Expr)>) -> Expr {
        let mut out = |s: &mut Self, held: Vec<Expr>| {
            (held.into_iter())
                .map(|x| {
                    if !s.makes_dictionary(&x) {
                        return x;
                    }
                    let n = s.fresh();
                    s.records.insert(n);
                    lets.push((n, x));
                    Expr::Local(n)
                })
                .collect()
        };
        match f {
            Expr::Closure(l, held) => Expr::Closure(l, out(self, held)),
            Expr::PartialApp(h, held) => Expr::PartialApp(h, out(self, held)),
            f => f,
        }
    }

    /// `lets` (the first last) around what `body` makes.
    fn with_lets(
        &mut self,
        mut lets: Vec<(Slot, Expr)>,
        body: impl FnOnce(&mut Self) -> Expr,
    ) -> Expr {
        match lets.pop() {
            None => body(self),
            Some((n, v)) => {
                let rest: Box<dyn FnOnce(&mut Self) -> Expr + '_> =
                    Box::new(move |s| s.with_lets(lets, body));
                self.let_with(n, v, rest)
            }
        }
    }

    /// `args` of a call of `g` with `Erased` for those it doesn't read, as
    /// [`crate::dead_params`] does for the whole program at the end. A
    /// `match` lifted to a function of its own takes every variable in
    /// scope, so in a copy for a closure it would be given that closure,
    /// built each round for nothing to read, and the copy be refused
    /// ([`builds`]).
    ///
    /// Only an argument that does no more than read and build
    /// ([`Simp::only_builds`]): any other takes steps, which a limit counts,
    /// and may not end.
    fn without_unread(&self, g: GlobalId, mut args: Vec<Expr>) -> Vec<Expr> {
        for (arg, unread) in args.iter_mut().zip(&self.cx.unread[g.0 as usize]) {
            if *unread && self.only_builds(arg) {
                *arg = Expr::Erased;
            }
        }
        args
    }

    /// Whether function `h` is a copy for the end of a chain of
    /// constructors ([`Simp::spine`]), such as the empty list, that builds
    /// no function and none of the chain.
    fn ends_chain(&self, h: GlobalId) -> bool {
        let h = h.0 as usize;
        let Some(chains) = self.cx.unrolled.get(&h) else {
            return false;
        };
        let at_end = (self.cx.chains_of.get(&h))
            .is_some_and(|lengths| lengths.iter().all(|(_, cells)| *cells == 1));
        if !at_end {
            return false;
        }
        let GlobalKind::Function { body, .. } = &self.cx.globals[h].kind else {
            return false;
        };
        let mut links = false;
        crate::trmc::each(&body.expr, &mut |e| {
            links |= matches!(e, Expr::Ctor(t, _, fields)
                if !fields.is_empty() && chains.contains(t));
        });
        !links && builds(&body.expr) == 0
    }

    /// Whether evaluating `e` only reads values and builds functions and
    /// constructors of them, so that a result nothing reads can be left out.
    /// A constant is computed when it's first read, so only one whose body is
    /// such a value already counts. At most [`FOLD_SIZE`] nodes are read: a
    /// constant read twice by each of a chain of them would be walked a
    /// number of times that doubles with each.
    fn only_builds(&self, e: &Expr) -> bool {
        let mut seen = 0;
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            seen += 1;
            if seen > FOLD_SIZE {
                return false;
            }
            match e {
                Expr::PartialApp(_, a) | Expr::Closure(_, a) | Expr::Ctor(_, _, a) => {
                    todo.extend(a);
                }
                Expr::Global(g) => match &self.cx.globals[g.0 as usize].kind {
                    // `Erased` stands for one being simplified ([`Cx::global`]).
                    GlobalKind::Constant { body } if matches!(body.expr, Expr::Erased) => {
                        return false;
                    }
                    GlobalKind::Constant { body } => todo.push(&body.expr),
                    GlobalKind::Function { .. } | GlobalKind::Native(_) => {}
                },
                _ if trivial(e) => {}
                _ => return false,
            }
        }
        true
    }

    /// Whether a function whose body is a match of type `t` with `arms` on
    /// a parameter is worth inlining where that parameter's argument is
    /// `arg`: its constructor is known, so one arm is taken, or it selects
    /// one of a few (a branching expression whose leaves are constructors,
    /// or a call of a function that is one, [`Simp::selector`]), which
    /// case of case can then push the match into.
    fn dispatched(&self, arg: &Expr, t: TypeId, arms: &[Arm]) -> bool {
        match arg {
            Expr::Ctor(u, ..) => *u == t,
            Expr::Local(s) => matches!(self.env.get(s), Some(Known::Ctor(u, ..)) if *u == t),
            Expr::Global(g) => self.cx.consts[g.0 as usize].is_some(),
            Expr::Call(h, _) => self.selector(*h, t, arms).is_some(),
            // A selecting function inlined already.
            _ if branching(arg) => ctor_leaves(arg)
                .and_then(|leaves| pushed(arms, t, &leaves))
                .is_some_and(|n| n <= KNOWN_PUSH_SIZE),
            _ => false,
        }
    }

    /// Global `h` if it selects one of a few constructors, and a match of
    /// type `t` with `arms` on its result is worth inlining it for.
    fn selector(&self, h: GlobalId, t: TypeId, arms: &[Arm]) -> Option<Rc<Context>> {
        let h = h.0 as usize;
        if Some(h) == self.global || self.fuel == 0 || self.depth >= DEPTH {
            return None;
        }
        let context = self.cx.context.get(h)?.clone()?;
        let ContextKind::Selects(leaves) = &context.kind else {
            return None;
        };
        (pushed(arms, t, leaves)? <= KNOWN_PUSH_SIZE).then_some(context)
    }

    /// A function value that's the same wherever it's read: a global, a
    /// partial application of constants, or a closure that captures
    /// nothing. Through a variable bound to one, too.
    fn known_function(&self, e: &Expr) -> Option<Expr> {
        match e {
            Expr::Global(h) if self.cx.params[h.0 as usize] > 0 => Some(e.clone()),
            Expr::PartialApp(_, a) if a.iter().all(constant) => Some(e.clone()),
            Expr::Closure(_, a) if a.is_empty() => Some(e.clone()),
            Expr::Local(s) => match self.env.get(s) {
                Some(Known::Fun(f)) => self.known_function(&f.clone()),
                _ => None,
            },
            _ => None,
        }
    }

    /// An argument worth copying a recursive function for: a known
    /// function, or a constant whose value is a known constructor, such as
    /// an instance dictionary (`Nat.instOrd`), so that the copy's method
    /// calls are direct.
    fn known_argument(&self, e: &Expr) -> Option<Expr> {
        match e {
            Expr::Global(h) if self.cx.consts[h.0 as usize].is_some() => Some(e.clone()),
            _ => self.known_function(e),
        }
    }

    /// The shape of argument `e` that a copy of a function can be made
    /// for, with the values it leaves open added to `holes` (`Local(i)` in
    /// the shape reads `holes[i]`), or `None`. A known argument ([`Simp::known_argument`]) is its own shape.
    /// Otherwise, as Lean's `specialize` does: a closure, its captures
    /// other than constants open (`xs.map (x => a * x + b)`); a partial
    /// application, its arguments so (`leftAfterWith table.get`); a record
    /// with a function among its fields, each field a shape or open (an
    /// instance dictionary built from locals). Through a variable bound to
    /// one, too.
    fn shape(&self, e: &Expr, holes: &mut Vec<Expr>, depth: u32) -> Option<Expr> {
        if let Some(f) = self.known_argument(e) {
            return Some(f);
        }
        match e {
            Expr::Local(s) => match self.env.get(s) {
                Some(Known::Fun(f) | Known::Nested(f) | Known::Data(f)) => {
                    self.shape(&f.clone(), holes, depth)
                }
                Some(Known::Ctor(t, c, fields)) => {
                    let (t, c, fields) = (*t, *c, fields.clone());
                    self.record_shape(t, c, &fields, holes, depth)
                        .or_else(|| self.spine(t, c, &fields, holes, depth))
                }
                _ => None,
            },
            Expr::Closure(l, caps) if !self.cx.lambdas[l.0 as usize].dispatch => {
                Some(Expr::Closure(
                    *l,
                    caps.iter().map(|x| self.open(x, holes, depth)).collect(),
                ))
            }
            Expr::PartialApp(h, held) => Some(Expr::PartialApp(
                *h,
                held.iter().map(|x| self.open(x, holes, depth)).collect(),
            )),
            Expr::Ctor(t, c, fields) => self
                .record_shape(*t, *c, fields, holes, depth)
                .or_else(|| self.spine(*t, *c, fields, holes, depth)),
            _ => None,
        }
    }

    /// The shape of a chain of constructors of `t`, a type of several,
    /// starting with `c` of `fields`: a literal list, `[p, q, r]`. The
    /// fields of the same type are chained in, the others are records of
    /// constants, shapes of functions or open ([`Simp::open`]). A copy for
    /// it is unrolled: its
    /// match on the chain takes one arm, and the recursive call on the
    /// rest gets a copy of its own ([`Simp::specialise`]), so each
    /// element is known where it's used (`oneOf`'s alternatives called
    /// directly). At most [`UNROLL_CELLS`] constructors, and at least two
    /// (a list with an element) unless [`Simp::spine_end`].
    fn spine(
        &self,
        t: TypeId,
        c: u32,
        fields: &[Expr],
        holes: &mut Vec<Expr>,
        depth: u32,
    ) -> Option<Expr> {
        if !self.cx.unroll || self.cx.ctor_arity[t.0 as usize].len() < 2 {
            return None;
        }
        let start = holes.len();
        let mut cells = 0;
        let out = self.chain(t, c, fields, holes, depth, &mut cells);
        if out.is_none() || (cells < 2 && !self.spine_end.contains(&t)) {
            holes.truncate(start);
            return None;
        }
        out
    }

    /// [`Simp::spine`]'s chain from `c` of `fields`, counting its
    /// constructors in `cells`.
    fn chain(
        &self,
        t: TypeId,
        c: u32,
        fields: &[Expr],
        holes: &mut Vec<Expr>,
        depth: u32,
        cells: &mut usize,
    ) -> Option<Expr> {
        *cells += 1;
        if *cells > UNROLL_CELLS {
            return None;
        }
        let mut out = Vec::with_capacity(fields.len());
        for f in fields {
            let x = match self.same_type(f, t) {
                Some((c, fields)) => self.chain(t, c, &fields, holes, depth, cells)?,
                // A record of constants, as `pick`'s `("don't()", Dont)`:
                // kept, so the copy can take it apart (and `%TextToList`
                // of its text is a literal); [`Simp::element_constants`]
                // makes it a constant, so nothing builds it.
                None => match self.closed_data(f, 0) {
                    Some(v) if matches!(&v, Expr::Ctor(u, _, a) if *u != t && !a.is_empty()) => v,
                    _ => self.open(f, holes, depth),
                },
            };
            out.push(x);
        }
        Some(Expr::Ctor(t, c, out))
    }

    /// `e` as a value that reads no variables, if it is known to be one:
    /// literals, globals and constructors of them, through variables bound
    /// to such constructors, [`SHAPE_DEPTH`] constructors deep at most.
    fn closed_data(&self, e: &Expr, depth: u32) -> Option<Expr> {
        match e {
            Expr::Lit(_) | Expr::Global(_) | Expr::Erased => Some(e.clone()),
            Expr::Ctor(_, _, a) if a.is_empty() => Some(e.clone()),
            Expr::Ctor(t, c, a) if depth < SHAPE_DEPTH => Some(Expr::Ctor(
                *t,
                *c,
                a.iter()
                    .map(|x| self.closed_data(x, depth + 1))
                    .collect::<Option<_>>()?,
            )),
            Expr::Local(s) => match self.env.get(s)? {
                Known::Ctor(t, c, a) => self.closed_data(&Expr::Ctor(*t, *c, a.clone()), depth),
                Known::Data(x) | Known::Alias(x) => self.closed_data(&x.clone(), depth),
                _ => None,
            },
            _ => None,
        }
    }

    /// `shape` with each record of constants among a chain's elements
    /// (kept by [`Simp::chain`]) read from a constant made for it, one per
    /// value, named after global `i`: the copy takes it apart at compile
    /// time, and where it uses it whole it loads it, as the original read
    /// its parameter, rather than building it.
    fn element_constants(&mut self, i: usize, shape: Expr) -> Expr {
        let Expr::Ctor(t, c, fields) = shape else {
            return shape;
        };
        let chain = self.cx.ctor_arity[t.0 as usize].len() > 1;
        let fields = fields
            .into_iter()
            .map(|f| match f {
                Expr::Ctor(u, _, ref a) if chain && u != t && !a.is_empty() && closed(&f) => {
                    let key = format!("{f:?}");
                    let id = match self.cx.data_constants.get(&key) {
                        Some(id) => *id,
                        None => {
                            let body = Body {
                                frame: 0,
                                expr: f.clone(),
                            };
                            let id = self.cx.add_global(i, GlobalKind::Constant { body });
                            self.cx.consts[id] = Some(Rc::new(f));
                            let id = GlobalId(u32::try_from(id).expect("fits"));
                            self.cx.data_constants.insert(key, id);
                            id
                        }
                    };
                    Expr::Global(id)
                }
                f => self.element_constants(i, f),
            })
            .collect();
        Expr::Ctor(t, c, fields)
    }

    /// Adds the types of the chains in `shape` ([`Simp::has_spine`]) to
    /// `out`.
    fn spine_types(&self, shape: &Expr, out: &mut Vec<TypeId>) {
        if let Expr::Ctor(t, _, fields) = shape {
            if self.cx.ctor_arity[t.0 as usize].len() > 1 {
                if !out.contains(t) {
                    out.push(*t);
                }
            } else {
                for f in fields {
                    self.spine_types(f, out);
                }
            }
        }
    }

    /// `e`'s constructor and fields, if it's known to be one of type `t`.
    fn same_type(&self, e: &Expr, t: TypeId) -> Option<(u32, Vec<Expr>)> {
        match e {
            Expr::Ctor(u, c, fields) if *u == t => Some((*c, fields.clone())),
            Expr::Local(s) => match self.env.get(s)? {
                Known::Ctor(u, c, fields) if *u == t => Some((*c, fields.clone())),
                Known::Data(e) | Known::Alias(e) => self.same_type(&e.clone(), t),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether `shape` has a chain of constructors ([`Simp::spine`]) in
    /// it, at its top or in a record's field. (Below the top, a constant
    /// such as `False` is kept in a shape too, so a chain there has
    /// fields.)
    fn has_spine(&self, shape: &Expr) -> bool {
        let several = |t: &TypeId| self.cx.ctor_arity[t.0 as usize].len() > 1;
        fn inside(e: &Expr, several: &dyn Fn(&TypeId) -> bool) -> bool {
            match e {
                Expr::Ctor(t, _, fields) if several(t) => !fields.is_empty(),
                Expr::Ctor(_, _, fields) => fields.iter().any(|f| inside(f, several)),
                _ => false,
            }
        }
        match shape {
            Expr::Ctor(t, _, _) if several(t) => true,
            Expr::Lit(Lit::Chars(_)) => true,
            _ => inside(shape, &several),
        }
    }

    /// `x`, captured or held by a shape: a shape itself if it is a
    /// function, as a closure captured by a closure, nested [`SHAPE_DEPTH`]
    /// deep at most, else [`open`]. (A record stays open: put in a closure,
    /// it would be built again wherever the closure is.)
    fn open(&self, x: &Expr, holes: &mut Vec<Expr>, depth: u32) -> Expr {
        if !fixed_value(x) && depth < SHAPE_DEPTH {
            let start = holes.len();
            match self.shape(x, holes, depth + 1) {
                Some(shape) if !matches!(shape, Expr::Ctor(..)) => return shape,
                _ => holes.truncate(start),
            }
        }
        open(x, holes)
    }

    /// [`Simp::shape`] of a constructor `c` of `t` with `fields`: a shape
    /// if `t` has one constructor and some field is a shape itself, as in
    /// an instance dictionary.
    fn record_shape(
        &self,
        t: TypeId,
        c: u32,
        fields: &[Expr],
        holes: &mut Vec<Expr>,
        depth: u32,
    ) -> Option<Expr> {
        if depth >= SHAPE_DEPTH || fields.is_empty() || self.cx.ctor_arity[t.0 as usize].len() != 1
        {
            return None;
        }
        let start = holes.len();
        let mut any = false;
        let shaped = fields
            .iter()
            .map(|f| match self.shape(f, holes, depth + 1) {
                Some(x) => {
                    any = true;
                    x
                }
                None => open(f, holes),
            })
            .collect();
        if any {
            Some(Expr::Ctor(t, c, shaped))
        } else {
            holes.truncate(start);
            None
        }
    }

    /// A call of global `g` with some arguments of known shape
    /// ([`Simp::shape`]: `map scramble xs`, `merge less xs ys`, `insertWith
    /// Nat.instOrd f key value tree`, `xs.any (x => x > limit)`): a call of
    /// a copy of `g` with them substituted, whose own recursive calls that
    /// pass them on call the copy. Then applying them is a direct call,
    /// which can be inlined, and a method read from a dictionary is a known
    /// function. What a shape leaves open (a closure's captures, a partial
    /// application's arguments) the copy takes as more parameters, last.
    ///
    /// An argument with something open is copied for only if its parameter
    /// is fixed (every recursive call passes it on unchanged, Lean's rule)
    /// and the body only applies it, takes it apart or passes it to a call
    /// ([`only_applied`]), so that the copy never builds the closure again.
    /// A function that doesn't recurse is copied for a known function or
    /// dictionary it uses ([`exploited`]), and for anything else only
    /// where it passes it on ([`passed_on`]). A function that recurses
    /// only through a helper split off for a nested match
    /// (`Map.Tree.insertWith` and its `%match1`) is handled by the copies
    /// meeting in the cache: a copy of either calls the other's copy for
    /// the same shapes, which calls the first back. Copies are bounded by
    /// size ([`Cx::budget`], [`COPIES_PER_FUNCTION`]).
    /// One for an argument of these kinds that builds more functions than
    /// the original ([`builds`]), or builds the functions or records it was
    /// given ([`Own`]), is left unused, as is one too deep
    /// in copies of copies to be checked ([`EARLY_DEPTH`]); the call then
    /// gets the copy for its known functions and dictionaries alone, as
    /// before these kinds were copied for, so no call costs more steps
    /// than it did.
    fn specialise(&mut self, g: GlobalId, args: &[Expr]) -> Option<Expr> {
        let i = g.0 as usize;
        if self.cx.busy == Some(i) {
            return None;
        }
        if let Some(call) = self.respecialise(g, args) {
            return Some(call);
        }
        let GlobalKind::Function { body, .. } = &self.cx.globals[i].kind else {
            return None;
        };
        // A function that doesn't recurse is copied only where it isn't
        // inlined, as a library loop's entry (`Map.get` calling the loop
        // `Map.Tree.get`), and only for what it passes on ([`passed_on`])
        // or for known functions and dictionaries: one that only applies a
        // closure once would save an apply per call for a copy per call
        // site.
        let recursive = self.cx.recursive(&body.expr, i);
        let most = if self.cx.twins {
            TWIN_COPY_SIZE
        } else {
            COPY_SIZE
        };
        if size(&body.expr) > most || (!recursive && self.cx.inline[i].is_some()) {
            return None;
        }
        // A call an unrolled copy makes of what it was copied from passes
        // the next of the chain, which may be its end.
        let origin = |h: usize| self.cx.origin.get(&h).copied().unwrap_or(h);
        let ends = self
            .global
            .filter(|h| origin(*h) == origin(i))
            .and_then(|h| self.cx.unrolled.get(&h))
            .cloned();
        let unrolling = ends.is_some();
        self.spine_end = ends.unwrap_or_default();
        let shapes: Vec<Option<(Expr, Vec<Expr>)>> = args
            .iter()
            .map(|a| {
                // A short character list literal is a chain with nothing
                // open: the copy's match takes its arm ([`Simp::chars_ctor`]),
                // and its call on the rest passes a shorter literal.
                if self.short_chars(a) {
                    return Some((a.clone(), Vec::new()));
                }
                let mut holes = Vec::new();
                self.shape(a, &mut holes, 0).map(|s| (s, holes))
            })
            .collect();
        self.spine_end = Vec::new();
        let shapes: Vec<Option<(Expr, Vec<Expr>)>> = shapes
            .into_iter()
            .map(|s| s.map(|(shape, holes)| (self.element_constants(i, shape), holes)))
            .collect();
        let GlobalKind::Function { body, .. } = &self.cx.globals[i].kind else {
            return None;
        };
        // A twin is read before it's simplified, with its parameters bound
        // to other names.
        let unaliased_body = if self.cx.twins && self.cx.unroll {
            unaliased(&body.expr)
        } else {
            None
        };
        let analysed = unaliased_body.as_ref().unwrap_or(&body.expr);
        // Each known argument: its position, its shape, and the values the
        // shape leaves open.
        let mut known: Vec<(usize, Expr, Vec<Expr>)> = Vec::new();
        // A chain of constructors ([`Simp::spine`]) is copied for where the
        // body takes it apart, and reads it only so: each copy's recursive
        // call on the rest is a copy of its own, unrolled. The functions
        // among the elements are not passed on unchanged (`oneOfFrom`'s
        // `first` is the next element each round), which Lean's rule
        // below asks of a shape with something open; the chain bounds
        // the copies instead.
        //
        // Not where another argument is a computation, such as the
        // recursive call in `flatMap`'s `append (f x) (flatMap rest f)`:
        // `trmc` fuses that call into the tail the callee builds, so
        // the recursion runs in constant stack, and a copy (`append`
        // unrolled over `[x, x]`) would hide the tail from it and leave
        // the recursion over the unbounded list growing the stack.
        // `Nat` arithmetic calls nothing, so it hides no recursion
        // (`lengthOnto`'s count).
        let rest_trivial =
            (shapes.iter().zip(args)).all(|(s, a)| s.is_some() || trivial(a) || arithmetic(a));
        let mut loose = unrolling;
        for (k, found) in shapes.iter().enumerate() {
            let Some((shape, holes)) = found else {
                continue;
            };
            if !rest_trivial || !self.has_spine(shape) || self.restarts(i, k, shape) {
                continue;
            }
            let slot = u32::try_from(k).expect("fits");
            let reads = Reads {
                lambdas: &self.cx.lambdas,
                g,
                k,
            };
            if used_here(analysed, slot)
                && only_applied(&reads, analysed, &[Expr::Local(slot)], 0, true, 0)
            {
                known.push((k, shape.clone(), holes.clone()));
                loose = true;
            }
        }
        for (k, found) in shapes.into_iter().enumerate() {
            let Some((shape, holes)) = found else {
                continue;
            };
            if self.has_spine(&shape) {
                continue;
            }
            let slot = u32::try_from(k).expect("fits");
            let arity = match &shape {
                Expr::Closure(l, _) => self.cx.lambdas[l.0 as usize].params as usize,
                _ => 0,
            };
            // A known function or dictionary given to a recursive
            // function is copied for as it always was; given to one that
            // isn't, it is copied for where the body applies it, takes it
            // apart or passes it on (`Pair.compareWith Nat.compare
            // Position.compare`, `Map.insertIn Nat.instOrd Nat.instOrd`):
            // nothing is built for it either way, and the copies are
            // shared by every call with the same functions. Anything else
            // only under Lean's rule, holes or not: a record built from
            // functions alone (`%mk(Nat.compare, Nat.toText)`) used other
            // than taken apart would be built again in the copy.
            let closed = holes.is_empty();
            let plain = closed && self.known_argument(&shape).is_some();
            // In a twin, a known function only passed on to calls isn't
            // worth a copy: the callee is a twin too, and the copy loses
            // what `reuse` gave the original (Day 3 of 2024's `findAll`
            // loop ran 2.7% more instructions copied).
            if self.cx.twins && !used_here(analysed, slot) {
                continue;
            }
            if plain && !recursive {
                if exploited(analysed, slot) {
                    known.push((k, shape, holes));
                }
                continue;
            }
            let reads = Reads {
                lambdas: &self.cx.lambdas,
                g,
                k,
            };
            if !(plain && recursive)
                && !((loose || fixed(&reads, analysed, &[Expr::Local(slot)], 0))
                    && only_applied(
                        &reads,
                        analysed,
                        &[Expr::Local(slot)],
                        arity,
                        matches!(shape, Expr::Ctor(..)),
                        0,
                    )
                    && (recursive
                        || passed_on(analysed, slot)
                        // A record of functions with nothing open is the
                        // same at every call, as a dictionary constant is.
                        || (closed && used_here(analysed, slot))
                        || (self.put_in_here(&shape) && used_here(analysed, slot))
                        || (self.cx.twins && looked_up(analysed, slot))))
            {
                continue;
            }
            known.push((k, shape, holes));
        }
        // The copy's open values are numbered in the order of `known`.
        known.sort_by_key(|(k, _, _)| *k);
        if let Some(call) = self.copy_for(g, args, &known) {
            return Some(call);
        }
        // A copy for the new kinds of argument (with something open, or
        // a record) that is refused still leaves the copy for the known
        // functions and dictionaries among them, as made before those
        // kinds were, so no call costs more steps than it did then.
        if known
            .iter()
            .any(|(_, f, _)| self.known_argument(f).is_none())
        {
            known.retain(|(_, f, _)| self.known_argument(f).is_some());
            return self.copy_for(g, args, &known);
        }
        None
    }

    /// Whether the function being simplified is a copy for `shape`, a
    /// closure or partial application, among others: a loop copied for the
    /// function its step applies. The loop would build it every round to
    /// pass to a step that isn't copied for it too, and be refused.
    ///
    /// Not a function that calls back one still being copied (`recursive
    /// (self => …)`): a copy tied to that knot comes before the caller's
    /// constants are known, and takes them as open values, where the copy
    /// made at the constants would unroll over them.
    fn put_in_here(&self, shape: &Expr) -> bool {
        let Some(copy) = self.global.and_then(|g| self.cx.open_copies.get(&g)) else {
            return false;
        };
        let mut own = Own::default();
        for (_, known) in &copy.known {
            own.add(known);
        }
        // A global being simplified has no body meanwhile ([`Cx::global`]).
        let copying = |e: &Expr| {
            let mut found = false;
            crate::trmc::each(e, &mut |e| {
                if let Expr::Call(h, _) = e {
                    found |= matches!(&self.cx.globals[h.0 as usize].kind,
                        GlobalKind::Constant { body } if matches!(body.expr, Expr::Erased));
                }
            });
            found
        };
        match shape {
            Expr::Closure(l, _) => {
                own.lambdas.contains(&l.0) && !copying(&self.cx.lambdas[l.0 as usize].body.expr)
            }
            Expr::PartialApp(h, _) => own.heads.contains(&h.0),
            _ => false,
        }
    }

    /// [`Simp::specialise`] for the `known` arguments of `args`, each with
    /// its position, shape and open values.
    fn copy_for(
        &mut self,
        g: GlobalId,
        args: &[Expr],
        known: &[(usize, Expr, Vec<Expr>)],
    ) -> Option<Expr> {
        let i = g.0 as usize;
        let GlobalKind::Function { params, body } = &self.cx.globals[i].kind else {
            return None;
        };
        let recursive = self.cx.recursive(&body.expr, i);
        let open: usize = known.iter().map(|(_, _, h)| h.len()).sum();
        if known.is_empty() {
            return None;
        }
        if known.len() == args.len() && open == 0 {
            if let Some(value) = self.folded_call(g, known) {
                return Some(value);
            }
            // Not a constant: still a copy for the functions and
            // dictionaries among them (`map` of a folded list with
            // `label`), without the data, as before data was known.
            let functions: Vec<_> = (known.iter())
                .filter(|(_, f, _)| !self.plain_data(f))
                .cloned()
                .collect();
            if functions.len() == known.len() {
                return None;
            }
            return self.copy_for(g, args, &functions);
        }
        let key = format!(
            "{i}:{}",
            known
                .iter()
                .map(|(k, f, _)| format!("{k}={f:?};"))
                .collect::<String>()
        );
        let id = match self.cx.copies.get(&key) {
            Some(id) if self.cx.worse.contains(&(id.0 as usize)) => return None,
            Some(id) => *id,
            None => {
                // How many functions the copy may build at most: as many as
                // the original and the functions put in it do.
                let plain = recursive
                    && open == 0
                    && known
                        .iter()
                        .all(|(_, f, _)| self.known_argument(f).is_some());
                // Unchecked deeper down (it isn't simplified now), so not
                // made there.
                if !plain && self.cx.nested >= EARLY_DEPTH {
                    return None;
                }
                let mut limit = builds(&body.expr);
                let mut own = Own::default();
                for (_, shape, _) in known {
                    limit += self.shape_builds(shape);
                    own.add(shape);
                }
                let own_before = own.builds(&self.cx.lambdas, &body.expr);
                let origin = self.cx.origin.get(&i).copied().unwrap_or(i);
                let count = |s: &Self, bound: bool| {
                    s.cx.copies_of.get(&(origin, bound)).copied().unwrap_or(0)
                };
                let bound = known.iter().any(|(k, _, open)| {
                    (open.iter().chain([&args[*k]]))
                        .any(|x| matches!(x, Expr::Local(s) if self.records.contains(s)))
                }) && count(self, true) < COPIES_PER_FUNCTION;
                let made = count(self, bound);
                let cost = size(&body.expr);
                if made >= COPIES_PER_FUNCTION || cost > self.cx.budget {
                    return None;
                }
                let params = *params;
                let kept = params - u32::try_from(known.len()).expect("fits");
                let open = u32::try_from(open).expect("fits");
                // The open values' parameters: slots past the original's
                // frame, which nothing in its body uses, then the copy's
                // last parameters.
                let extra: Vec<Expr> = (0..open).map(|j| Expr::Local(body.frame + j)).collect();
                let id = GlobalId(u32::try_from(self.cx.globals.len()).expect("fits"));
                let positions: Vec<usize> = known.iter().map(|(k, _, _)| *k).collect();
                let names: Vec<Expr> = positions
                    .iter()
                    .map(|p| Expr::Local(u32::try_from(*p).expect("fits")))
                    .collect();
                let redirected = Redirect {
                    lambdas: &mut self.cx.lambdas,
                    g,
                    positions: &positions,
                    copy: id,
                    shapes: known
                        .iter()
                        .map(|(_, f, h)| (f, u32::try_from(h.len()).expect("fits")))
                        .collect(),
                    open,
                    made: HashMap::default(),
                    keep_lambdas: self.cx.twins,
                }
                .expr(&body.expr, Some(&names), &extra);
                let mut map = HashMap::default();
                let mut next_kept = 0;
                let mut next_open = kept;
                for p in 0..params {
                    match known.iter().find(|(k, _, _)| *k == p as usize) {
                        Some((_, f, holes)) => {
                            let base = next_open;
                            next_open += u32::try_from(holes.len()).expect("fits");
                            map.insert(p, open_at(f, base))
                        }
                        None => {
                            next_kept += 1;
                            map.insert(p, Expr::Local(next_kept - 1))
                        }
                    };
                }
                for j in 0..open {
                    map.insert(body.frame + j, Expr::Local(kept + j));
                }
                let mut next = kept + open;
                let expr = Renamer {
                    map,
                    next: &mut next,
                    captures: None,
                }
                .expr(&redirected);
                let original = &self.cx.globals[i];
                // Numbered by the copies made so far, past any name taken:
                // the run over handler twins starts its count again, and
                // the first run's copies keep their names.
                let mut n = self.cx.copies.len();
                let mut name = format!("{}[{n}]", original.name);
                while self.cx.names.contains(name.as_str()) {
                    n += 1;
                    name = format!("{}[{n}]", original.name);
                }
                self.cx.names.insert(name.clone().into());
                self.cx.globals.push(Global {
                    name: name.into(),
                    def: original.def,
                    kind: GlobalKind::Function {
                        params: kept + open,
                        body: Body { frame: next, expr },
                    },
                    reuse: crate::ir::Reuse::None,
                });
                self.cx.inline.push(None);
                self.cx.context.push(None);
                self.cx.consts.push(None);
                self.cx.aliases.push(None);
                self.cx.natives.push(None);
                self.cx.params.push(kept + open);
                self.cx.unread.push(Vec::new());
                self.cx.copies.insert(key, id);
                let mut chains: Vec<TypeId> = Vec::new();
                for (_, f, _) in known {
                    if self.has_spine(f) {
                        self.spine_types(f, &mut chains);
                    }
                }
                let lengths: Vec<(usize, usize)> = (known.iter())
                    .filter(|(_, f, _)| self.has_spine(f))
                    .map(|(k, f, _)| (*k, chain_cells(f)))
                    .collect();
                if !lengths.is_empty() {
                    self.cx.chains_of.insert(id.0 as usize, lengths);
                }
                if !chains.is_empty() {
                    self.cx.unrolled.insert(id.0 as usize, chains);
                }
                if open > 0 {
                    let known = known.iter().map(|(k, f, _)| (*k, f.clone())).collect();
                    let record = OpenCopy {
                        of: g,
                        params,
                        known,
                        kept,
                    };
                    self.cx.open_copies.insert(id.0 as usize, Rc::new(record));
                }
                self.cx.budget -= cost;
                self.cx.copies_of.insert((origin, bound), made + 1);
                self.cx.sizes.insert(id.0 as usize, (cost, bound));
                self.cx.origin.insert(id.0 as usize, origin);
                // Simplified now, so that a call of it made before the
                // drain reaches it sees its simplified body: a copy of it
                // for a closure passed on then reads the closure's own
                // applies, not the shape's ([`only_applied`]).
                // Not too deeply, though: each level is a body being
                // simplified on the stack.
                if self.cx.nested < EARLY_DEPTH {
                    let busy = self.cx.busy;
                    self.cx.nested += 1;
                    self.cx.global(id.0 as usize);
                    self.cx.nested -= 1;
                    self.cx.busy = busy;
                    self.cx.early.insert(id.0 as usize);
                    // A copy that builds more closures than the original
                    // did, with what it was given, is left unused: where a
                    // function put in it is captured by a lambda that then
                    // isn't applied where it's made, say, the lambda
                    // becomes a closure holding values the original used
                    // once, so they're shared and copied when updated (2021
                    // day 15's search ran for minutes).
                    // Its applies aren't counted: where the original calls
                    // a function that the copy has inlined, the copy shows
                    // applies the original makes too, a call further away.
                    // Refusing it for them costs steps: a `decreasing`
                    // definition's step keeps calling back through a
                    // closure, or a loop through several functions keeps
                    // passing on a function it is known to be given
                    // (SW-7500).
                    // Copies for known functions and dictionaries alone
                    // (`map scramble xs`) are made as they always were.
                    // Nor may it build the functions or records it was
                    // given (more often than the original did): one built
                    // per round would pass the count above whenever the
                    // functions' own bodies build something.
                    if !plain
                        && let GlobalKind::Function { body, .. } =
                            &self.cx.globals[id.0 as usize].kind
                        && (builds(&body.expr) > limit
                            || own.builds(&self.cx.lambdas, &body.expr) > own_before)
                    {
                        self.cx.worse.insert(id.0 as usize);
                        return None;
                    }
                }
                id
            }
        };
        let mut rest: Vec<Expr> = args
            .iter()
            .enumerate()
            .filter(|(k, _)| !known.iter().any(|(j, _, _)| j == k))
            .map(|(_, a)| a.clone())
            .collect();
        rest.extend(known.iter().flat_map(|(_, _, holes)| holes.iter().cloned()));
        Some(Expr::Call(id, rest))
    }

    /// A call of global `g` whose every argument is `known` with nothing
    /// open, as `words.toList.map .fst` is in `pick` given a literal list
    /// of pairs: a copy for them takes no parameters, so it is a constant.
    /// It is made one and simplified, and the call is its value where that
    /// comes to closed data of at most [`FOLD_SIZE`] (the list of words,
    /// unrolled and built at compile time), so that nothing is computed or
    /// built at run time. Otherwise it is left unused: a constant computed
    /// when first used would hold its value for the rest of the run, and
    /// compute it where the call might not have. At most
    /// [`FOLDS_PER_FUNCTION`] tries for each function.
    fn folded_call(&mut self, g: GlobalId, known: &[(usize, Expr, Vec<Expr>)]) -> Option<Expr> {
        let i = g.0 as usize;
        let key = format!(
            "{i}:{}",
            known
                .iter()
                .map(|(k, f, _)| format!("{k}={f:?};"))
                .collect::<String>()
        );
        if let Some(id) = self.cx.copies.get(&key) {
            return self.cx.folded.get(&(id.0 as usize)).cloned();
        }
        let origin = self.cx.origin.get(&i).copied().unwrap_or(i);
        let tries = self.cx.fold_tries.get(&origin).copied().unwrap_or(0);
        if self.cx.nested >= EARLY_DEPTH || tries >= FOLDS_PER_FUNCTION {
            return None;
        }
        let GlobalKind::Function { params, body } = &self.cx.globals[i].kind else {
            return None;
        };
        let params = *params;
        let id = GlobalId(u32::try_from(self.cx.globals.len()).expect("fits"));
        let positions: Vec<usize> = known.iter().map(|(k, _, _)| *k).collect();
        let names: Vec<Expr> = positions
            .iter()
            .map(|p| Expr::Local(u32::try_from(*p).expect("fits")))
            .collect();
        // A recursive call passing the same arguments on (one that would
        // never end) calls the constant; the body then isn't closed, and
        // the constant is left unused.
        let redirected = Redirect {
            lambdas: &mut self.cx.lambdas,
            g,
            positions: &positions,
            copy: id,
            shapes: known.iter().map(|(_, f, _)| (f, 0)).collect(),
            open: 0,
            made: HashMap::default(),
            keep_lambdas: self.cx.twins,
        }
        .expr(&body.expr, Some(&names), &[]);
        let map = (0..params)
            .filter_map(|p| {
                let (_, f, _) = known.iter().find(|(k, _, _)| *k == p as usize)?;
                Some((p, f.clone()))
            })
            .collect();
        let mut next = 0;
        let expr = Renamer {
            map,
            next: &mut next,
            captures: None,
        }
        .expr(&redirected);
        let made = self.cx.add_global(
            i,
            GlobalKind::Constant {
                body: Body { frame: next, expr },
            },
        );
        debug_assert_eq!(made, id.0 as usize);
        self.cx.copies.insert(key, id);
        self.cx.origin.insert(made, origin);
        self.cx.fold_tries.insert(origin, tries + 1);
        // Unrolled as [`Simp::copy_for`]'s copies are: its call on the rest
        // of a chain is a fold of its own.
        let mut chains: Vec<TypeId> = Vec::new();
        let mut lengths: Vec<(usize, usize)> = Vec::new();
        for (k, f, _) in known {
            if self.has_spine(f) {
                self.spine_types(f, &mut chains);
                lengths.push((*k, chain_cells(f)));
            }
        }
        if !lengths.is_empty() {
            self.cx.chains_of.insert(made, lengths);
        }
        if !chains.is_empty() {
            self.cx.unrolled.insert(made, chains);
        }
        let busy = self.cx.busy;
        self.cx.nested += 1;
        self.cx.global(made);
        self.cx.nested -= 1;
        self.cx.busy = busy;
        let GlobalKind::Constant { body } = &self.cx.globals[made].kind else {
            return None;
        };
        let value = &body.expr;
        let data = match value {
            Expr::Lit(_) | Expr::Erased => true,
            // (A function being simplified is a placeholder constant
            // meanwhile, so its parameters are counted too.)
            Expr::Global(h) => {
                h.0 as usize != made
                    && self.cx.params[h.0 as usize] == 0
                    && matches!(
                        self.cx.globals[h.0 as usize].kind,
                        GlobalKind::Constant { .. }
                    )
            }
            Expr::Ctor(..) => self.cx.consts[made].is_some(),
            _ => false,
        };
        if !data || self.data_size(value, FOLD_SIZE + 1) > FOLD_SIZE {
            let GlobalKind::Constant { body } = &mut self.cx.globals[made].kind else {
                return None;
            };
            body.expr = Expr::Erased;
            self.cx.consts[made] = None;
            self.cx.aliases[made] = None;
            return None;
        }
        // A literal, a constructor without fields or another constant is
        // used as it is, without the load.
        let value = match value {
            Expr::Ctor(_, _, fields) if !fields.is_empty() => Expr::Global(id),
            v => v.clone(),
        };
        self.cx.folded.insert(made, value.clone());
        Some(value)
    }

    /// Whether `e` is data with no function in it: literals, and
    /// constructors and constants of them, at most [`FOLD_SIZE`] nodes
    /// read.
    fn plain_data(&self, e: &Expr) -> bool {
        let mut seen = 0;
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            seen += 1;
            if seen > FOLD_SIZE {
                return false;
            }
            match e {
                Expr::Lit(_) | Expr::Erased => {}
                Expr::Ctor(_, _, fields) => todo.extend(fields),
                Expr::Global(h) if self.cx.params[h.0 as usize] == 0 => {
                    match &self.cx.consts[h.0 as usize] {
                        Some(v) => todo.push(v.as_ref()),
                        None => return false,
                    }
                }
                _ => return false,
            }
        }
        true
    }

    /// How many nodes data `e` has (in [`size`]), the constants it reads
    /// counted in, up to `most`: what a value folded at compile time
    /// ([`Simp::folded_call`]) keeps for the whole run.
    fn data_size(&self, e: &Expr, most: usize) -> usize {
        let mut count = 0;
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            count += 1;
            if count >= most {
                break;
            }
            match e {
                Expr::Ctor(_, _, fields) => todo.extend(fields),
                Expr::Global(h) => {
                    if let Some(v) = &self.cx.consts[h.0 as usize] {
                        todo.push(v.as_ref());
                    }
                }
                _ => {}
            }
        }
        count
    }

    /// How many functions the lambdas in `shape` build when applied.
    fn shape_builds(&self, shape: &Expr) -> usize {
        let here = match shape {
            Expr::Closure(l, _) => builds(&self.cx.lambdas[l.0 as usize].body.expr),
            _ => 0,
        };
        here + children(shape).map(|x| self.shape_builds(x)).sum::<usize>()
    }

    /// A call of copy `g` that takes open values ([`Cx::open_copies`]),
    /// some of which are constants here, as where a function calling it is
    /// inlined with constant arguments: the original's call rebuilt with
    /// them, specialised again, so that the constants are put in the copy
    /// as they would have been in the closure (and a function or
    /// dictionary among them called directly).
    fn respecialise(&mut self, g: GlobalId, args: &[Expr]) -> Option<Expr> {
        let record = self.cx.open_copies.get(&(g.0 as usize))?.clone();
        let kept = record.kept as usize;
        if !args[kept..].iter().any(fixed_value) {
            return None;
        }
        // An argument left out because the copy doesn't read it
        // ([`Simp::without_unread`]) is lost to the original, which may.
        let left_out = |j: usize| {
            matches!(args[j], Expr::Erased)
                && self.cx.unread[g.0 as usize]
                    .get(j)
                    .copied()
                    .unwrap_or(false)
        };
        let of_reads = |p: usize| {
            let unread = self.cx.unread[record.of.0 as usize].get(p);
            !unread.copied().unwrap_or(false)
        };
        let kept_params =
            (0..record.params as usize).filter(|p| !record.known.iter().any(|(k, _)| k == p));
        if (kept..args.len()).any(left_out)
            || (kept_params.enumerate()).any(|(j, p)| left_out(j) && of_reads(p))
        {
            return None;
        }
        let mut kept_args = args[..kept].iter();
        let mut open = &args[kept..];
        let mut rebuilt = Vec::with_capacity(record.params as usize);
        for p in 0..record.params as usize {
            match record.known.iter().find(|(k, _)| *k == p) {
                Some((_, shape)) => {
                    let n = holes(shape);
                    rebuilt.push(fill(shape, &open[..n]));
                    open = &open[n..];
                }
                None => rebuilt.push(kept_args.next()?.clone()),
            }
        }
        self.specialise(record.of, &rebuilt)
    }

    /// Lambda `l` as a global function taking its captures as more
    /// parameters, after its own, so that a closure of it applied where
    /// it's made is a call, with no closure built: in a copy for a
    /// capturing closure ([`Simp::specialise`]) that is every apply of
    /// the closure. Named after the global being simplified; `None`
    /// outside one, or for a handler's dispatch.
    fn lifted(&mut self, l: LambdaId) -> Option<GlobalId> {
        if let Some(id) = self.cx.lifted.get(&l.0) {
            return Some(*id);
        }
        let owner = self.global?;
        let lambda = &self.cx.lambdas[l.0 as usize];
        if lambda.dispatch || lambda.params + lambda.captures == 0 {
            return None;
        }
        let (params, captures) = (lambda.params, lambda.captures);
        let substitute: Vec<Expr> = (0..captures).map(|c| Expr::Local(params + c)).collect();
        let mut next = params + captures;
        let expr = Renamer::new(&mut next, Some(&substitute)).expr(&lambda.body.expr);
        let id = GlobalId(u32::try_from(self.cx.globals.len()).expect("fits"));
        let (def, name) = match &self.cx.lambdas[l.0 as usize].origin {
            Some((def, name)) => (*def, name.clone()),
            None => {
                let owner = &self.cx.globals[owner];
                (owner.def, owner.name.clone())
            }
        };
        self.cx.globals.push(Global {
            name: format!("{name}.λ{}", l.0).into(),
            def,
            kind: GlobalKind::Function {
                params: params + captures,
                body: Body { frame: next, expr },
            },
            reuse: crate::ir::Reuse::None,
        });
        self.cx.inline.push(None);
        self.cx.context.push(None);
        self.cx.consts.push(None);
        self.cx.aliases.push(None);
        self.cx.natives.push(None);
        self.cx.params.push(params + captures);
        self.cx.unread.push(Vec::new());
        self.cx.lifted.insert(l.0, id);
        Some(id)
    }

    /// `body` (of a function or lambda) with its parameters bound to `args`
    /// and what it captured to `captures`, simplified.
    fn instantiate(
        &mut self,
        body: &Expr,
        args: Vec<Expr>,
        _lambda: Option<LambdaId>,
        captures: &[Expr],
    ) -> Expr {
        self.instantiate_with(body, args, captures, &[], 1)
    }

    /// [`Simp::instantiate`], `deeper` levels down ([`DEPTH`]), where the
    /// arguments at `used_up` are closures applied once.
    fn instantiate_with(
        &mut self,
        body: &Expr,
        args: Vec<Expr>,
        captures: &[Expr],
        used_up: &[usize],
        deeper: u32,
    ) -> Expr {
        let mut lets = Vec::new();
        let mut map = HashMap::default();
        for (p, a) in args.into_iter().enumerate() {
            let p = u32::try_from(p).expect("params fit");
            if trivial(&a) {
                map.insert(p, a);
            } else {
                let n = self.fresh();
                if used_up.contains(&(p as usize)) {
                    self.once.insert(n);
                }
                map.insert(p, Expr::Local(n));
                lets.push((n, a));
            }
        }
        let mut caps = Vec::new();
        for c in captures {
            if trivial(c) {
                caps.push(c.clone());
            } else {
                let n = self.fresh();
                caps.push(Expr::Local(n));
                lets.push((n, c.clone()));
            }
        }
        let body = self.copy(body, map, (!captures.is_empty()).then_some(&caps[..]));
        lets.reverse();
        self.bind_lets(lets, body, deeper)
    }

    /// `lets` (the first last) around `body`, each as [`Simp::let_with`]
    /// does it, so that case of case can take the bound values apart.
    fn bind_lets(&mut self, mut lets: Vec<(Slot, Expr)>, body: Expr, deeper: u32) -> Expr {
        match lets.pop() {
            None => {
                self.depth += deeper;
                let out = self.simp(body);
                self.depth -= deeper;
                out
            }
            Some((n, v)) => self.let_with(n, v, move |s| s.bind_lets(lets, body, deeper)),
        }
    }

    /// `f` applied to `args`, both simplified already.
    fn apply(&mut self, f: Expr, mut args: Vec<Expr>) -> Expr {
        match f {
            Expr::Global(g) => self.saturate(g, Vec::new(), args),
            Expr::PartialApp(g, held) => self.saturate(g, held, args),
            Expr::Apply(f, mut first) => {
                first.append(&mut args);
                Expr::Apply(f, first)
            }
            // `(let a = e; f) x` is `let a = e; f x`, so that a function
            // built from `a` (an instance for a compound type, as
            // `List.instDecEq (List.instDecEq d)`) is applied directly.
            // Slots are renamed apart, so `a` captures nothing in `x`.
            Expr::Let(s, v, b) => {
                debug_assert!(args.iter().all(|a| reads(a, s) == 0), "slots renamed apart");
                self.let_with(s, *v, move |me| me.apply(*b, args))
            }
            Expr::Closure(l, caps)
                if self.cx.lambdas[l.0 as usize].params as usize == args.len()
                    && size(&self.cx.lambdas[l.0 as usize].body.expr)
                        <= if caps.is_empty() {
                            COPY_SIZE
                        } else {
                            BETA_SIZE
                        }
                    && self.fuel > 0
                    && self.depth < DEPTH =>
            {
                self.fuel -= 1;
                let body = self.cx.lambdas[l.0 as usize].body.expr.clone();
                self.instantiate(&body, args, Some(l), &caps)
            }
            // Too big to inline: a call of the lambda as a function, which
            // enters the one frame the apply would, without the closure.
            Expr::Closure(l, caps)
                if self.cx.lambdas[l.0 as usize].params as usize <= args.len() =>
            {
                let n = self.cx.lambdas[l.0 as usize].params as usize;
                let Some(id) = self.lifted(l) else {
                    return Expr::Apply(Box::new(Expr::Closure(l, caps)), args);
                };
                let rest = args.split_off(n);
                args.extend(caps);
                let call = self.call(id, args);
                if rest.is_empty() {
                    call
                } else {
                    self.apply(call, rest)
                }
            }
            Expr::Local(s) => match self.env.get(&s) {
                Some(Known::Fun(Expr::Closure(l, caps))) if self.once.contains(&s) => {
                    let (l, caps) = (*l, caps.clone());
                    let body = self.cx.lambdas[l.0 as usize].body.expr.clone();
                    self.instantiate_with(&body, args, &caps, &[], 0)
                }
                Some(Known::Fun(f)) => {
                    let f = f.clone();
                    self.apply(f, args)
                }
                // Applied where it's read only if that builds none of the
                // functions inside it again, as where they're passed to
                // a copy made for them.
                Some(Known::Nested(f)) => {
                    let f = f.clone();
                    let given: usize = args.iter().map(builds).sum();
                    // A try given up costs no fuel, so whatever the body
                    // inlines after it, it inlines as it did without it.
                    let fuel = self.fuel;
                    let out = self.apply(f, args.clone());
                    if builds(&out) <= given {
                        out
                    } else {
                        self.fuel = fuel;
                        Expr::Apply(Box::new(Expr::Local(s)), args)
                    }
                }
                _ => Expr::Apply(Box::new(Expr::Local(s)), args),
            },
            f => Expr::Apply(Box::new(f), args),
        }
    }

    /// Native `op` of `args`, both simplified already.
    fn native(&mut self, op: PrimOp, mut args: Vec<Expr>) -> Expr {
        if op == PrimOp::Effect(EffectOp::Bind) && args.len() == 2 {
            let k = args.pop().expect("two arguments");
            let c = args.pop().expect("two arguments");
            return self.bind(c, k);
        }
        if op == PrimOp::DirectEntry
            && let Some(found) = self.direct_entry(&args)
        {
            return found;
        }
        self.fold(prim(op, args))
    }

    /// `%directEntry(f, index, table)` (`crate::direct::handlers::entry`)
    /// taken at compile time, where `f` is a known closure of trivial
    /// captures or a known function and `table` a known constant: `Entry`
    /// of `f`'s twin, its captures applied, or `NoEntry`. `None` where
    /// that isn't known; the lookup then runs as it is.
    fn direct_entry(&mut self, args: &[Expr]) -> Option<Expr> {
        use crate::direct::handlers::{ENTRY, Listed, NO_ENTRY, place_in};
        let step = self.cx.step?;
        let [f, Expr::Lit(Lit::Text(index)), Expr::Global(table)] = args else {
            return None;
        };
        let f = match f {
            // Not a `Known::Nested` one: its inner closures would be built
            // again here.
            Expr::Local(s) => match self.env.get(s)? {
                Known::Fun(f) => f,
                _ => return None,
            },
            f => f,
        };
        let (of, captures) = match f {
            Expr::Closure(l, caps) if function_value(f) => (Listed::Lambda(l.0), caps.clone()),
            Expr::Global(g)
                if self.cx.params[g.0 as usize] > 0 && self.cx.natives[g.0 as usize].is_none() =>
            {
                (Listed::Global(g.0), Vec::new())
            }
            _ => return None,
        };
        let twins = match self.cx.consts[table.0 as usize].as_deref()? {
            Expr::Ctor(_, _, twins) => twins,
            _ => return None,
        };
        let twin = match place_in(index, of).and_then(|at| twins.get(at)) {
            Some(Expr::Global(twin)) => *twin,
            Some(_) => return None,
            None => return Some(Expr::Ctor(step, NO_ENTRY, Vec::new())),
        };
        if captures.is_empty() {
            return Some(Expr::Ctor(step, ENTRY, vec![Expr::Global(twin)]));
        }
        // Captures that build closures are bound first, so that the twin
        // partly applied is of trivial values: applying it is a call.
        let mut lets = Vec::new();
        let captures = (captures.into_iter())
            .map(|c| {
                if trivial(&c) {
                    c
                } else {
                    let n = self.fresh();
                    lets.push((n, c));
                    Expr::Local(n)
                }
            })
            .collect();
        let entry = Expr::Ctor(step, ENTRY, vec![Expr::PartialApp(twin, captures)]);
        Some(lets.into_iter().rev().fold(entry, |body, (n, v)| {
            Expr::Let(n, Box::new(v), Box::new(body))
        }))
    }

    /// `v` if `e` is known to be the computation `Done v`.
    fn done_value(&self, e: &Expr) -> Option<Expr> {
        let comp = self.cx.types.comp?;
        let done = |t: TypeId, c: u32, fields: &[Expr]| match fields {
            [v] if t == comp && c == self.cx.done => Some(v.clone()),
            _ => None,
        };
        match e {
            Expr::Ctor(t, c, fields) => done(*t, *c, fields),
            Expr::Local(s) => match self.env.get(s) {
                Some(Known::Ctor(t, c, fields)) => done(*t, *c, fields),
                _ => None,
            },
            // A constant `Done` (a match arm's `Done ()`, made a global by
            // lowering) is closed, so its field means the same here.
            Expr::Global(g) => match self.cx.consts[g.0 as usize].as_deref() {
                Some(Expr::Ctor(t, c, fields)) => done(*t, *c, fields),
                _ => None,
            },
            _ => None,
        }
    }

    /// The lambda and captures of a closure `e` is known to be, when it
    /// takes one argument (a continuation) and isn't a handler's dispatch.
    fn continuation(&self, e: &Expr) -> Option<(LambdaId, Vec<Expr>)> {
        let (l, caps) = match e {
            Expr::Closure(l, caps) => (*l, caps.clone()),
            Expr::Local(s) => match self.env.get(s) {
                Some(Known::Fun(Expr::Closure(l, caps))) => (*l, caps.clone()),
                _ => return None,
            },
            _ => return None,
        };
        let lambda = &self.cx.lambdas[l.0 as usize];
        (lambda.params == 1 && !lambda.dispatch).then_some((l, caps))
    }

    /// `bind c k`, both simplified already, by the monad laws, which the
    /// effect runtime's `bind` keeps (`crate::effect`): it calls `k x`
    /// when `c` is `Done x`, and otherwise builds a node whose
    /// continuations the run loop applies in order, so nothing but the
    /// order of the continuations is observable.
    ///
    /// - `bind (Done v) k` is `k v`, a beta reduction when `k` is a
    ///   closure literal.
    /// - `bind c (y => Done y)` is `c`.
    /// - `bind (bind c (x => e)) k` is `bind c (x => bind e k)`, a new
    ///   continuation capturing the inner one's captures and then `k`'s
    ///   (or `k` itself), so `x` can't capture anything `k` reads. Where
    ///   `e` ends in `Done`, the first law then removes its bind: one
    ///   node and one continuation fewer at run time.
    /// - A bind of a branching computation goes into its branches when one
    ///   of them is a `Done`, `k` bound to a variable first.
    ///
    /// A `Done` of a trivial value or a closure bound by a `let` is seen
    /// through ([`Known`]). A `let` of any other computation is left alone:
    /// taking it in place of a variable read once would only matter where
    /// that variable is a bind's first operand, and where lowering makes
    /// one (a row-generic function's `bindIn`) it's read in every arm of
    /// the match on the row, which stays a run-time value.
    fn bind(&mut self, c: Expr, k: Expr) -> Expr {
        if matches!(k, Expr::DoneK) {
            return c;
        }
        if let Some(v) = self.done_value(&c) {
            return self.apply(k, vec![v]);
        }
        if let Expr::Prim(PrimOp::Effect(EffectOp::Bind), inner) = &c
            && let [_, k1] = &inner[..]
            && let Some((l1, caps1)) = self.continuation(k1)
            && self.fuel > 0
            && let Some(k1) = self.reassociated(l1, caps1, &k)
        {
            self.fuel -= 1;
            let Expr::Prim(_, mut inner) = c else {
                unreachable!("matched above")
            };
            inner[1] = k1;
            return Expr::Prim(PrimOp::Effect(EffectOp::Bind), inner);
        }
        if (branching(&c) || matches!(c, Expr::Let(..)))
            && self.fuel > 0
            && leaves(&c) <= BIND_LEAVES
            && some_leaf(&c, &mut |leaf| self.done_value(leaf).is_some())
        {
            self.fuel -= 1;
            if trivial(&k) || leaves(&c) == 1 {
                return self.map_leaves(c, &mut |s, leaf| s.bind(leaf, k.clone()));
            }
            let f = self.fresh();
            return self.let_with(f, k, move |s| {
                s.map_leaves(c, &mut |s, leaf| s.bind(leaf, Expr::Local(f)))
            });
        }
        Expr::Prim(PrimOp::Effect(EffectOp::Bind), vec![c, k])
    }

    /// The continuation `x => bind e k` for `bind (bind c (x => e)) k`,
    /// `x => e` lambda `l1` with captures `caps1`: a closure of a lambda
    /// whose body is `l1`'s in a bind, capturing `caps1` and then either
    /// `k`'s captures (a closure literal of `k`'s lambda is built inside,
    /// where the first law can apply it) or `k`. `None` once the copy
    /// budget is spent.
    fn reassociated(&mut self, l1: LambdaId, caps1: Vec<Expr>, k: &Expr) -> Option<Expr> {
        let outer = self.continuation(k);
        let key = (l1.0, outer.as_ref().map(|(l2, _)| l2.0));
        let first = u32::try_from(caps1.len()).expect("fits");
        let id = match self.cx.reassociated.get(&key) {
            Some(id) => *id,
            None => {
                let lambda = &self.cx.lambdas[l1.0 as usize];
                let n = size(&lambda.body.expr);
                if n > COPY_SIZE || n > self.cx.budget {
                    return None;
                }
                let (inner_k, more) = match &outer {
                    Some((l2, caps2)) => {
                        let more = u32::try_from(caps2.len()).expect("fits");
                        (
                            Expr::Closure(*l2, (first..first + more).map(Expr::Captured).collect()),
                            more,
                        )
                    }
                    None => (Expr::Captured(first), 1),
                };
                let body = Body {
                    frame: lambda.body.frame,
                    expr: Expr::Prim(
                        PrimOp::Effect(EffectOp::Bind),
                        vec![lambda.body.expr.clone(), inner_k],
                    ),
                };
                let new = Lambda {
                    params: 1,
                    captures: first + more,
                    body,
                    dispatch: false,
                    origin: lambda.origin.clone(),
                };
                self.cx.budget -= n;
                let id = LambdaId(u32::try_from(self.cx.lambdas.len()).expect("fits"));
                self.cx.lambdas.push(new);
                self.cx.reassociated.insert(key, id);
                id
            }
        };
        let mut caps = caps1;
        match outer {
            Some((_, caps2)) => caps.extend(caps2),
            None => caps.push(k.clone()),
        }
        Some(self.closure(id, caps))
    }

    /// Global `g` applied to `held` then `args`.
    fn saturate(&mut self, g: GlobalId, mut held: Vec<Expr>, mut args: Vec<Expr>) -> Expr {
        let i = g.0 as usize;
        let n = self.cx.params[i] as usize;
        held.append(&mut args);
        let mut all = held;
        if n == 0 {
            // A constant's value, a function value.
            return Expr::Apply(Box::new(Expr::Global(g)), all);
        }
        if all.len() < n {
            return Expr::PartialApp(g, all);
        }
        let rest = all.split_off(n);
        let call = match self.cx.natives[i] {
            Some(op) => self.native(op, all),
            None => self.call(g, all),
        };
        if rest.is_empty() {
            call
        } else {
            self.apply(call, rest)
        }
    }

    /// A closure of lambda `l`: if it captures constants, a closure of a
    /// lambda with them substituted, which can be simplified with them.
    fn closure(&mut self, l: LambdaId, caps: Vec<Expr>) -> Expr {
        let fixed: Vec<usize> = (0..caps.len()).filter(|i| constant(&caps[*i])).collect();
        if fixed.is_empty() || self.cx.twins {
            return Expr::Closure(l, caps);
        }
        let key = (
            l.0,
            fixed
                .iter()
                .map(|i| format!("{i}={:?};", caps[*i]))
                .collect::<String>(),
        );
        let (id, kept) = match self.cx.specialised.get(&key) {
            Some(found) => found.clone(),
            None => {
                let lambda = &self.cx.lambdas[l.0 as usize];
                let mut kept = Vec::new();
                let substitute: Vec<Expr> = (0..caps.len())
                    .map(|i| {
                        if fixed.contains(&i) {
                            caps[i].clone()
                        } else {
                            kept.push(i);
                            Expr::Captured(u32::try_from(kept.len() - 1).expect("fits"))
                        }
                    })
                    .collect();
                let mut next = lambda.params;
                let expr = Renamer::new(&mut next, Some(&substitute)).expr(&lambda.body.expr);
                let new = Lambda {
                    params: lambda.params,
                    captures: u32::try_from(kept.len()).expect("fits"),
                    body: Body { frame: next, expr },
                    dispatch: lambda.dispatch,
                    origin: lambda.origin.clone(),
                };
                let id = LambdaId(u32::try_from(self.cx.lambdas.len()).expect("fits"));
                self.cx.lambdas.push(new);
                self.cx.specialised.insert(key, (id, kept.clone()));
                (id, kept)
            }
        };
        let mut caps = caps;
        let kept_caps = kept
            .iter()
            .map(|i| std::mem::replace(&mut caps[*i], Expr::Erased))
            .collect();
        Expr::Closure(id, kept_caps)
    }
}

/// `e` with each call of `g` that passes its own parameters `positions` on
/// unchanged made a call of `copy` without them, and with `extra` after
/// the rest.
///
/// A closure that captures the parameters and whose lambda makes such a
/// call (the continuation of a bind: `each xs f = f x >>= λ => each rest
/// f`) gets a copy of its lambda that does not capture them, with the
/// shapes put in for them and the copy's open values captured instead:
/// otherwise the copy would build the known closure again on every round.
struct Redirect<'a> {
    lambdas: &'a mut Vec<Lambda>,
    g: GlobalId,
    positions: &'a [usize],
    copy: GlobalId,
    /// The shape put in for each of `positions`, and how many open values
    /// it has: the open values of all shapes are numbered in turn.
    shapes: Vec<(&'a Expr, u32)>,
    /// How many open values there are in all.
    open: u32,
    /// The lambda copies made so far, by lambda and the captures dropped.
    /// `None` where the lambda has no such call.
    made: HashMap<(u32, Vec<usize>), Option<LambdaId>>,
    /// Make no copies of lambdas: a closure keeps its lambda, capturing
    /// the shape put in ([`optimize_twins`]).
    keep_lambdas: bool,
}

impl Redirect<'_> {
    /// `e` redirected, where the parameters `positions` are written as
    /// `names` (`None` where `e` can't mention them), and the open values
    /// as `extra`.
    fn expr(&mut self, e: &Expr, names: Option<&[Expr]>, extra: &[Expr]) -> Expr {
        let all = |s: &mut Self, a: &[Expr]| -> Vec<Expr> {
            a.iter().map(|x| s.expr(x, names, extra)).collect()
        };
        let Some(scope) = names else {
            return e.clone();
        };
        match e {
            Expr::Call(h, a)
                if *h == self.g
                    && self
                        .positions
                        .iter()
                        .zip(scope)
                        .all(|(p, n)| same_variable(&a[*p], n)) =>
            {
                let positions = self.positions;
                let rest: Vec<Expr> = a
                    .iter()
                    .enumerate()
                    .filter(|(k, _)| !positions.contains(k))
                    .map(|(_, x)| self.expr(x, names, extra))
                    .chain(extra.iter().cloned())
                    .collect();
                Expr::Call(self.copy, rest)
            }
            Expr::Local(_)
            | Expr::Captured(_)
            | Expr::Global(_)
            | Expr::Erased
            | Expr::Lit(_)
            | Expr::DoneK
            | Expr::Unreachable => e.clone(),
            Expr::Call(h, a) => Expr::Call(*h, all(self, a)),
            Expr::Prim(op, a) => Expr::Prim(*op, all(self, a)),
            Expr::PartialApp(h, a) => Expr::PartialApp(*h, all(self, a)),
            Expr::Closure(l, a) => self.closure(*l, a, scope, extra),
            Expr::Ctor(t, c, a) => Expr::Ctor(*t, *c, all(self, a)),
            Expr::Apply(f, a) => Expr::Apply(Box::new(self.expr(f, names, extra)), all(self, a)),
            Expr::Let(s, v, b) => Expr::Let(
                *s,
                Box::new(self.expr(v, names, extra)),
                Box::new(self.expr(b, names, extra)),
            ),
            Expr::Match(x, k, arms) => Expr::Match(
                Box::new(self.expr(x, names, extra)),
                *k,
                arms.iter()
                    .map(|arm| Arm {
                        ctor: arm.ctor,
                        fields: arm.fields.clone(),
                        body: self.expr(&arm.body, names, extra),
                    })
                    .collect(),
            ),
            Expr::NumSwitch(x, arms, d) => Expr::NumSwitch(
                Box::new(self.expr(x, names, extra)),
                arms.iter()
                    .map(|(n, b)| (n.clone(), self.expr(b, names, extra)))
                    .collect(),
                Box::new(self.expr(d, names, extra)),
            ),
            Expr::If(c, t, f) => Expr::If(
                Box::new(self.expr(c, names, extra)),
                Box::new(self.expr(t, names, extra)),
                Box::new(self.expr(f, names, extra)),
            ),
        }
    }

    /// A closure of `l` with captures `caps`, in a scope where the
    /// parameters are `scope` and the open values `extra`: of a copy of
    /// `l` if it captures every parameter and makes a call to redirect.
    fn closure(&mut self, l: LambdaId, caps: &[Expr], scope: &[Expr], extra: &[Expr]) -> Expr {
        let found: Vec<Option<usize>> = scope
            .iter()
            .map(|n| caps.iter().position(|c| same_variable(c, n)))
            .collect();
        let mut copy = None;
        if let Some(dropped) = found.iter().copied().collect::<Option<Vec<usize>>>()
            && !scope.is_empty()
        {
            copy = self.lambda_copy(l, caps.len(), &dropped);
        }
        let Some((id, dropped)) = copy else {
            let caps = caps
                .iter()
                .map(|c| self.expr(c, Some(scope), extra))
                .collect();
            return Expr::Closure(l, caps);
        };
        let caps = caps
            .iter()
            .enumerate()
            .filter(|(j, _)| !dropped.contains(j))
            .map(|(_, c)| self.expr(c, Some(scope), extra))
            .chain(extra.iter().cloned())
            .collect();
        Expr::Closure(id, caps)
    }

    /// The copy of lambda `l` of `n` captures without those `dropped`
    /// (one for each parameter, in order), and the open values captured
    /// after the rest, if it makes a call to redirect. Its body is read
    /// with the dropped captures as the parameters, and the open values
    /// as captures past the original's, which the renaming that puts the
    /// shapes in then numbers.
    fn lambda_copy(
        &mut self,
        l: LambdaId,
        n: usize,
        dropped: &[usize],
    ) -> Option<(LambdaId, Vec<usize>)> {
        if self.keep_lambdas {
            return None;
        }
        let key = (l.0, dropped.to_vec());
        if let Some(made) = self.made.get(&key) {
            return (*made).map(|id| (id, dropped.to_vec()));
        }
        let (params, dispatch, origin, body) = {
            let lambda = &self.lambdas[l.0 as usize];
            (
                lambda.params,
                lambda.dispatch,
                lambda.origin.clone(),
                lambda.body.expr.clone(),
            )
        };
        let n32 = u32::try_from(n).expect("fits");
        let kept = n32 - u32::try_from(dropped.len()).expect("fits");
        let names: Vec<Expr> = dropped
            .iter()
            .map(|j| Expr::Captured(u32::try_from(*j).expect("fits")))
            .collect();
        let extra: Vec<Expr> = (0..self.open).map(|h| Expr::Captured(n32 + h)).collect();
        if !self.makes_call(&body, 0) {
            self.made.insert(key, None);
            return None;
        }
        let redirected = self.expr(&body, Some(&names), &extra);
        // Each capture of the original read as the copy's: the kept ones
        // renumbered, the dropped ones as their shapes, and the open values
        // the copy takes in place of them.
        let mut substitute = Vec::new();
        let mut next_kept = 0;
        for j in 0..n {
            match dropped.iter().position(|d| *d == j) {
                Some(i) => {
                    let before: u32 = self.shapes[..i].iter().map(|(_, h)| *h).sum();
                    substitute.push(open_by(self.shapes[i].0, &|t| {
                        Expr::Captured(kept + before + t)
                    }));
                }
                None => {
                    substitute.push(Expr::Captured(next_kept));
                    next_kept += 1;
                }
            }
        }
        substitute.extend((0..self.open).map(|h| Expr::Captured(kept + h)));
        let mut next = params;
        let expr = Renamer::new(&mut next, Some(&substitute)).expr(&redirected);
        let id = LambdaId(u32::try_from(self.lambdas.len()).expect("fits"));
        self.lambdas.push(Lambda {
            params,
            captures: kept + self.open,
            body: Body { frame: next, expr },
            dispatch,
            origin,
        });
        self.made.insert(key, Some(id));
        Some((id, dropped.to_vec()))
    }
}

/// Whether `a` is the variable `b` (a parameter, or what a lambda captured
/// of one).
fn same_variable(a: &Expr, b: &Expr) -> bool {
    matches!((a, b), (Expr::Local(x), Expr::Local(y)) | (Expr::Captured(x), Expr::Captured(y)) if x == y)
}

impl Redirect<'_> {
    /// Whether `e` calls `g`, or makes a closure whose lambda does, within
    /// a few levels of lambdas.
    fn makes_call(&self, e: &Expr, depth: u32) -> bool {
        match e {
            Expr::Call(h, _) if *h == self.g => true,
            Expr::Closure(l, caps) => {
                caps.iter().any(|c| self.makes_call(c, depth))
                    || (depth < LAMBDA_DEPTH
                        && self.makes_call(&self.lambdas[l.0 as usize].body.expr, depth + 1))
            }
            _ => children(e).any(|x| self.makes_call(x, depth)),
        }
    }
}

/// `x` as part of a shape ([`Simp::shape`]): itself if it's a constant,
/// else a value left open, `Local(i)` for `holes[i]`. A variable already
/// open is the same one.
fn open(x: &Expr, holes: &mut Vec<Expr>) -> Expr {
    if fixed_value(x) {
        return x.clone();
    }
    let same = |h: &Expr| match (h, x) {
        (Expr::Local(a), Expr::Local(b)) | (Expr::Captured(a), Expr::Captured(b)) => a == b,
        _ => false,
    };
    let i = holes.iter().position(same).unwrap_or_else(|| {
        holes.push(x.clone());
        holes.len() - 1
    });
    Expr::Local(u32::try_from(i).expect("fits"))
}

/// A constant a shape keeps in place of leaving it open. Not a text or a
/// character list: loading one costs no more than reading a parameter
/// (both runners clone it from the constant pool), but with texts kept,
/// 2024 day 9 ran 10% more instructions in native code (51.2G against
/// 46.4G, 12 Dec 2026), though its IR differed only in an error
/// message's path and the machine's count only by 0.1%. The cause is in
/// native code generation and not yet known.
fn fixed_value(x: &Expr) -> bool {
    constant(x) && !matches!(x, Expr::Lit(Lit::Text(_) | Lit::Chars(_)))
}

/// `shape` ([`Simp::shape`]) with its open values, `Local(i)`, read from
/// slot `base + i`.
fn open_at(shape: &Expr, base: Slot) -> Expr {
    open_by(shape, &|i| Expr::Local(base + i))
}

/// `shape` with its open value `Local(i)` written as `value(i)`.
fn open_by(shape: &Expr, value: &dyn Fn(u32) -> Expr) -> Expr {
    let all = |a: &[Expr]| a.iter().map(|x| open_by(x, value)).collect();
    match shape {
        Expr::Local(i) => value(*i),
        Expr::Closure(l, a) => Expr::Closure(*l, all(a)),
        Expr::PartialApp(h, a) => Expr::PartialApp(*h, all(a)),
        Expr::Ctor(t, c, a) => Expr::Ctor(*t, *c, all(a)),
        _ => shape.clone(),
    }
}

/// Whether `e` is a closure or partial application of trivial values and
/// of values of the same kind.
fn function_value(e: &Expr) -> bool {
    match e {
        Expr::Closure(_, a) | Expr::PartialApp(_, a) => {
            a.iter().all(|x| trivial(x) || function_value(x))
        }
        _ => false,
    }
}

/// `e` with each `let` of one variable as another (`let a = b; body`)
/// gone and the variable read in its place, or `None` if it has none: a
/// twin not yet simplified binds its parameters so, and the analyses of
/// [`Simp::specialise`] follow a parameter by its slot.
fn unaliased(e: &Expr) -> Option<Expr> {
    fn any(e: &Expr) -> bool {
        matches!(e, Expr::Let(_, v, _) if matches!(**v, Expr::Local(_))) || children(e).any(any)
    }
    fn go(e: &Expr, map: &mut HashMap<Slot, Slot>) -> Expr {
        let all = |a: &[Expr], map: &mut HashMap<Slot, Slot>| -> Vec<Expr> {
            a.iter().map(|x| go(x, map)).collect()
        };
        match e {
            Expr::Local(s) => Expr::Local(map.get(s).copied().unwrap_or(*s)),
            Expr::Captured(_)
            | Expr::Global(_)
            | Expr::Erased
            | Expr::Lit(_)
            | Expr::DoneK
            | Expr::Unreachable => e.clone(),
            Expr::Let(s, v, b) => {
                let v = go(v, map);
                let old = map.remove(s);
                let out = match v {
                    Expr::Local(q) => {
                        map.insert(*s, q);
                        go(b, map)
                    }
                    v => Expr::Let(*s, Box::new(v), Box::new(go(b, map))),
                };
                match old {
                    Some(o) => map.insert(*s, o),
                    None => map.remove(s),
                };
                out
            }
            Expr::Match(x, k, arms) => {
                let x = go(x, map);
                let arms = arms
                    .iter()
                    .map(|arm| {
                        let saved: Vec<_> = arm
                            .fields
                            .iter()
                            .map(|(_, s)| (*s, map.remove(s)))
                            .collect();
                        let body = go(&arm.body, map);
                        for (s, old) in saved.into_iter().rev() {
                            if let Some(o) = old {
                                map.insert(s, o);
                            }
                        }
                        Arm {
                            ctor: arm.ctor,
                            fields: arm.fields.clone(),
                            body,
                        }
                    })
                    .collect();
                Expr::Match(Box::new(x), *k, arms)
            }
            Expr::Call(g, a) => Expr::Call(*g, all(a, map)),
            Expr::Prim(op, a) => Expr::Prim(*op, all(a, map)),
            Expr::PartialApp(g, a) => Expr::PartialApp(*g, all(a, map)),
            Expr::Apply(f, a) => Expr::Apply(Box::new(go(f, map)), all(a, map)),
            Expr::Closure(l, a) => Expr::Closure(*l, all(a, map)),
            Expr::Ctor(t, c, a) => Expr::Ctor(*t, *c, all(a, map)),
            Expr::NumSwitch(x, arms, d) => Expr::NumSwitch(
                Box::new(go(x, map)),
                arms.iter().map(|(n, b)| (n.clone(), go(b, map))).collect(),
                Box::new(go(d, map)),
            ),
            Expr::If(c, t, f) => Expr::If(
                Box::new(go(c, map)),
                Box::new(go(t, map)),
                Box::new(go(f, map)),
            ),
        }
    }
    any(e).then(|| go(e, &mut HashMap::default()))
}

/// Whether `e` is a constructor of trivial values, functions
/// ([`function_value`]) and constructors of the same kind.
fn data_value(e: &Expr) -> bool {
    match e {
        Expr::Ctor(_, _, a) => a
            .iter()
            .all(|x| trivial(x) || function_value(x) || data_value(x)),
        _ => false,
    }
}

/// Whether `e` builds a constructor around a call of global `g`, in a
/// field (`Cons(x, map(xs, f))`, perhaps nested), or through a `let` of the
/// call (`let rest = filter(xs, p); … Cons(x, rest)`): the shape `trmc`
/// turns into a loop. Erring towards yes. Or around a call of a function
/// in `group`, one that calls `g` back, which `trmc` loops together with
/// `g`: only where it would, the call being the field, or in tail position
/// in it ([`tail_calls`]).
fn builds_around(e: &Expr, g: usize, group: &dyn Fn(usize) -> bool) -> bool {
    let around = |f: &Expr| calls(f, g) || tail_calls(f, &mut |h| group(h));
    match e {
        Expr::Ctor(_, _, a) if a.iter().any(around) => true,
        Expr::Let(_, v, b) if around(v) && has_fields(b) => true,
        _ => children(e).any(|x| builds_around(x, g, group)),
    }
}

/// Whether `e` ends in a call of a global that `group` holds of, where
/// `trmc` makes it a turn: is one, or a constructor with one in a field,
/// or a `let` or branch ending in one, or a `let` of one. Asks `group` of
/// each such call until it says yes.
fn tail_calls(e: &Expr, group: &mut dyn FnMut(usize) -> bool) -> bool {
    match e {
        Expr::Call(h, _) => group(h.0 as usize),
        Expr::Ctor(_, _, a) => a.iter().any(|f| tail_calls(f, group)),
        Expr::Let(_, v, b) => {
            (matches!(**v, Expr::Call(..)) && tail_calls(v, group)) || tail_calls(b, group)
        }
        Expr::Match(_, _, arms) => arms.iter().any(|a| tail_calls(&a.body, group)),
        Expr::NumSwitch(_, arms, d) => {
            arms.iter().any(|(_, b)| tail_calls(b, group)) || tail_calls(d, group)
        }
        Expr::If(_, t, f) => tail_calls(t, group) || tail_calls(f, group),
        _ => false,
    }
}

/// Whether `e` builds a constructor with fields anywhere.
fn has_fields(e: &Expr) -> bool {
    matches!(e, Expr::Ctor(_, _, a) if !a.is_empty()) || children(e).any(has_fields)
}

/// The constructors in chain `e` ([`Simp::spine`]), or a character list
/// literal's characters and its end.
fn chain_cells(e: &Expr) -> usize {
    match e {
        Expr::Lit(Lit::Chars(s)) => s.chars().count() + 1,
        Expr::Ctor(_, _, a) => 1 + a.iter().map(chain_cells).sum::<usize>(),
        _ => 0,
    }
}

/// Whether `e` is `Nat` arithmetic on trivial values (`n + 1`, a count's
/// next value): it calls nothing, so no recursion hides in it.
pub(crate) fn arithmetic(e: &Expr) -> bool {
    match e {
        Expr::Prim(PrimOp::Nat(_), a) => a.iter().all(|x| trivial(x) || arithmetic(x)),
        _ => false,
    }
}

/// Whether `e` is a constructor of trivial values, functions and such
/// constructors ([`data_value`]), [`UNROLL_CELLS`] constructors with
/// fields at most.
fn small_data(e: &Expr) -> bool {
    fn cells(e: &Expr) -> usize {
        match e {
            Expr::Ctor(_, _, a) if !a.is_empty() => 1 + a.iter().map(cells).sum::<usize>(),
            _ => 0,
        }
    }
    data_value(e) && cells(e) <= UNROLL_CELLS
}

/// Whether `e`, under its `let`s, is a constructor of trivial values and
/// functions ([`function_value`]), as an instance dictionary is.
fn makes_record(e: &Expr) -> bool {
    match e {
        Expr::Let(_, _, b) => makes_record(b),
        Expr::Ctor(_, _, a) => !a.is_empty() && a.iter().all(|x| trivial(x) || function_value(x)),
        _ => false,
    }
}

/// Whether `e`, under its `let`s, is a closure or partial application of
/// trivial values.
fn makes_function(e: &Expr) -> bool {
    match e {
        Expr::Let(_, _, b) => makes_function(b),
        Expr::Closure(_, a) | Expr::PartialApp(_, a) => a.iter().all(trivial),
        _ => false,
    }
}

/// How many values `shape` ([`Simp::shape`]) leaves open.
fn holes(shape: &Expr) -> usize {
    match shape {
        Expr::Local(i) => *i as usize + 1,
        _ => children(shape).map(holes).max().unwrap_or(0),
    }
}

/// `shape` with its open values, `Local(i)`, made `values[i]`.
fn fill(shape: &Expr, values: &[Expr]) -> Expr {
    match shape {
        Expr::Local(i) => values[*i as usize].clone(),
        Expr::Closure(l, a) => Expr::Closure(*l, a.iter().map(|x| fill(x, values)).collect()),
        Expr::PartialApp(h, a) => Expr::PartialApp(*h, a.iter().map(|x| fill(x, values)).collect()),
        Expr::Ctor(t, c, a) => Expr::Ctor(*t, *c, a.iter().map(|x| fill(x, values)).collect()),
        _ => shape.clone(),
    }
}

/// What [`fixed`] and [`only_applied`] read about a function `g`'s
/// parameter `k`, following the closures its body builds into their
/// lambdas, which read what they captured of it as `Captured(j)`.
struct Reads<'a> {
    lambdas: &'a [Lambda],
    g: GlobalId,
    k: usize,
}

impl Reads<'_> {
    /// How the lambda of a closure with captures `caps` reads the
    /// parameter, which `names` are in the scope of the closure.
    fn inside(&self, names: &[Expr], caps: &[Expr]) -> Vec<Expr> {
        (0..caps.len())
            .filter(|j| names.iter().any(|n| same_variable(&caps[*j], n)))
            .map(|j| Expr::Captured(u32::try_from(j).expect("fits")))
            .collect()
    }
}

/// Whether every call of `g` in `e`, and in the lambdas of the closures it
/// builds, passes the parameter `names` write on unchanged, as argument
/// `k`.
fn fixed(r: &Reads, e: &Expr, names: &[Expr], depth: u32) -> bool {
    match e {
        Expr::Call(h, a) if *h == r.g && !names.iter().any(|n| same_variable(&a[r.k], n)) => false,
        Expr::Closure(l, caps) => {
            let body = &r.lambdas[l.0 as usize].body.expr;
            caps.iter().all(|c| fixed(r, c, names, depth))
                && if depth < LAMBDA_DEPTH {
                    fixed(r, body, &r.inside(names, caps), depth + 1)
                } else {
                    !calls(body, r.g.0 as usize)
                }
        }
        _ => children(e).all(|x| fixed(r, x, names, depth)),
    }
}

/// Whether `e` (the body of `g`) reads parameter `p` only to apply it to
/// at least `arity` arguments, to take it apart (if `record`), to pass it
/// on to `g` as argument `k`, or to pass it to another function, by
/// itself or captured by a closure, which a copy for it can be made of in
/// turn. Then a copy with a shape put in
/// for `p` builds no closure of the shape's that `g` didn't (except where
/// that other function isn't copied).
///
/// `names` are how `e` writes `p`. A closure built elsewhere than as an
/// argument of a call (a bind's continuation) is read through: its
/// lambda reads what it captured of `p` by the same rules.
fn only_applied(
    r: &Reads,
    e: &Expr,
    names: &[Expr],
    arity: usize,
    record: bool,
    depth: u32,
) -> bool {
    let is_p = |x: &Expr| names.iter().any(|n| same_variable(x, n));
    let go = |x: &Expr| only_applied(r, x, names, arity, record, depth);
    match e {
        Expr::Local(_) | Expr::Captured(_) => !is_p(e),
        Expr::Apply(f, a) if is_p(f) => a.len() >= arity && a.iter().all(go),
        // A handler twin's lookup of a function value's twin, which it
        // then applies ([`Simp::direct_entry`] takes it for a known one).
        Expr::Prim(PrimOp::DirectEntry, a) if a.first().is_some_and(is_p) => a[1..].iter().all(go),
        Expr::Match(x, _, arms) if is_p(x) => record && arms.iter().all(|a| go(&a.body)),
        Expr::Call(h, a) => a.iter().enumerate().all(|(j, x)| match x {
            _ if is_p(x) => *h != r.g || j == r.k,
            // A closure passed to a call, which a copy for it is made of.
            Expr::Closure(_, caps) => caps.iter().all(|c| is_p(c) || go(c)),
            _ => go(x),
        }),
        Expr::Closure(l, caps) => {
            let inside = r.inside(names, caps);
            caps.iter().all(|c| is_p(c) || go(c))
                && (inside.is_empty()
                    || depth < LAMBDA_DEPTH
                        && only_applied(
                            r,
                            &r.lambdas[l.0 as usize].body.expr,
                            &inside,
                            arity,
                            record,
                            depth + 1,
                        ))
        }
        _ => children(e).all(go),
    }
}

/// The lambdas, partial applications' heads and records in a copy's
/// shapes, whose builds a copy may not add to ([`Simp::specialise`]): one
/// built on every round, from what the original was given built once,
/// would cost an allocation a round.
#[derive(Default)]
struct Own {
    lambdas: HashSet<u32>,
    heads: HashSet<u32>,
    records: HashSet<(u32, u32)>,
}

impl Own {
    fn add(&mut self, shape: &Expr) {
        match shape {
            Expr::Closure(l, _) => {
                self.lambdas.insert(l.0);
            }
            Expr::PartialApp(h, _) => {
                self.heads.insert(h.0);
            }
            Expr::Ctor(t, c, _) => {
                self.records.insert((t.0, *c));
            }
            _ => {}
        }
        for x in children(shape) {
            self.add(x);
        }
    }

    /// How many of them `e` builds, counted where written, and in the
    /// lambdas of the closures it builds (each lambda once).
    fn builds(&self, lambdas: &[Lambda], e: &Expr) -> usize {
        let mut count = 0;
        let mut todo = vec![e];
        let mut seen = HashSet::default();
        while let Some(e) = todo.pop() {
            match e {
                Expr::Closure(l, _) => {
                    if self.lambdas.contains(&l.0) {
                        count += 1;
                    }
                    if seen.insert(l.0) {
                        todo.push(&lambdas[l.0 as usize].body.expr);
                    }
                }
                Expr::PartialApp(h, _) if self.heads.contains(&h.0) => count += 1,
                Expr::Ctor(t, c, fields)
                    if !fields.is_empty() && self.records.contains(&(t.0, *c)) =>
                {
                    count += 1;
                }
                _ => {}
            }
            todo.extend(children(e));
        }
        count
    }
}

/// How many closures and partial applications `e` builds, counted where
/// they're written.
fn builds(e: &Expr) -> usize {
    let mut count = 0;
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
        if matches!(e, Expr::Closure(..) | Expr::PartialApp(..)) {
            count += 1;
        }
        todo.extend(children(e));
    }
    count
}

/// Whether `e` applies parameter `p`, takes it apart or passes it on
/// ([`passed_on`]): what a copy with a known function or dictionary put
/// in for `p` makes direct.
fn exploited(e: &Expr, p: Slot) -> bool {
    fn applied_or_matched(e: &Expr, p: Slot) -> bool {
        match e {
            Expr::Apply(f, _) | Expr::Match(f, _, _) if matches!(**f, Expr::Local(s) if s == p) => {
                true
            }
            _ => children(e).any(|x| applied_or_matched(x, p)),
        }
    }
    applied_or_matched(e, p) || passed_on(e, p)
}

/// Whether `e` applies, takes apart or looks up the direct entry of
/// parameter `p` itself, rather than only passing it on.
fn used_here(e: &Expr, p: Slot) -> bool {
    match e {
        Expr::Apply(f, _) | Expr::Match(f, _, _) if matches!(**f, Expr::Local(s) if s == p) => true,
        Expr::Prim(PrimOp::DirectEntry, a) if matches!(a.first(), Some(Expr::Local(s)) if *s == p) => {
            true
        }
        _ => children(e).any(|x| used_here(x, p)),
    }
}

/// Whether `e`, a handler twin, looks up parameter `p`'s direct entry: a
/// copy for a known `p` takes the lookup at compile time and calls its
/// twin ([`Simp::direct_entry`]), which is worth a copy even where `p` is
/// applied once, unlike a plain apply.
fn looked_up(e: &Expr, p: Slot) -> bool {
    match e {
        Expr::Prim(PrimOp::DirectEntry, a) if matches!(a.first(), Some(Expr::Local(s)) if *s == p) => {
            true
        }
        _ => children(e).any(|x| looked_up(x, p)),
    }
}

/// Whether `e` passes parameter `p` to a call, as an argument or captured
/// by a closure that is one.
fn passed_on(e: &Expr, p: Slot) -> bool {
    let is_p = |x: &Expr| matches!(x, Expr::Local(s) if *s == p);
    match e {
        Expr::Call(_, a)
            if a.iter().any(|x| {
                is_p(x) || matches!(x, Expr::Closure(_, caps) if caps.iter().any(is_p))
            }) =>
        {
            true
        }
        _ => children(e).any(|x| passed_on(x, p)),
    }
}

/// The expressions directly inside `e`.
pub(crate) fn children(e: &Expr) -> Box<dyn Iterator<Item = &Expr> + '_> {
    match e {
        Expr::Local(_)
        | Expr::Captured(_)
        | Expr::Global(_)
        | Expr::Erased
        | Expr::Lit(_)
        | Expr::DoneK
        | Expr::Unreachable => Box::new(std::iter::empty()),
        Expr::Call(_, a)
        | Expr::Prim(_, a)
        | Expr::PartialApp(_, a)
        | Expr::Closure(_, a)
        | Expr::Ctor(_, _, a) => Box::new(a.iter()),
        Expr::Apply(f, a) => Box::new(std::iter::once(&**f).chain(a.iter())),
        Expr::Let(_, v, b) => Box::new([&**v, &**b].into_iter()),
        Expr::Match(x, _, arms) => {
            Box::new(std::iter::once(&**x).chain(arms.iter().map(|a| &a.body)))
        }
        Expr::NumSwitch(x, arms, d) => Box::new(
            std::iter::once(&**x)
                .chain(arms.iter().map(|(_, b)| b))
                .chain(std::iter::once(&**d)),
        ),
        Expr::If(c, t, f) => Box::new([&**c, &**t, &**f].into_iter()),
    }
}

/// The most characters a text literal can have and still become a constant
/// list ([`Lit::Chars`]) at code generation. The list is kept for the whole
/// run at about 320 bytes a character (a 200,000-character literal raised
/// peak memory from 221 to 285 MB, SW-7388 review), against one byte in the
/// text; past this the conversion happens at run time, where it is freed
/// with its use. 4,096 characters is about 1.3 MB, and far above any
/// literal a parser matches on.
pub const CHARS_LITERAL_CAP: usize = 4096;

/// A native operation, with the few rewrites that pay.
fn prim(op: PrimOp, mut args: Vec<Expr>) -> Expr {
    if op == PrimOp::Text(TextNative::TextFromList)
        && let [Expr::Prim(PrimOp::Text(TextNative::TextToList), inner)] = &mut args[..]
    {
        return inner.pop().expect("one argument");
    }
    // `Array.copy`, which a program asks for: a new buffer, never the array
    // itself, but with no list in between.
    if op == PrimOp::Array(ArrayNative::FromList)
        && let [Expr::Prim(PrimOp::Array(ArrayNative::ToList), inner)] = &mut args[..]
    {
        return Expr::Prim(PrimOp::Array(ArrayNative::Copy), std::mem::take(inner));
    }
    // The text of a literal's characters, made so by the rule below
    // before this call sees them.
    if op == PrimOp::Text(TextNative::TextFromList)
        && let [Expr::Lit(Lit::Chars(t))] = &args[..]
    {
        return Expr::Lit(Lit::Text(t.clone()));
    }
    // A literal's characters are a constant, built once: a parser's
    // `Parse.text "mul("` would otherwise build the list on every try, and
    // as a literal the record holding it is known (`Simp::learn`), so the
    // comparison it carries is called directly.
    // Only up to `CHARS_LITERAL_CAP`: the constant stays for the whole run.
    if op == PrimOp::Text(TextNative::TextToList)
        && let [Expr::Lit(Lit::Text(t))] = &args[..]
        && t.chars().count() <= CHARS_LITERAL_CAP
    {
        return Expr::Lit(Lit::Chars(t.clone()));
    }
    Expr::Prim(op, args)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::ir::{MainRow, Reuse, Shapes, TypeId};
    use stitchwort_core::DefId;

    fn function(name: &str, expr: Expr) -> Global {
        Global {
            name: name.into(),
            def: DefId(0),
            kind: GlobalKind::Function {
                params: 1,
                body: Body { frame: 1, expr },
            },
            reuse: Reuse::None,
        }
    }

    pub(crate) fn program(globals: Vec<Global>) -> Program {
        Program {
            globals,
            lambdas: Vec::new(),
            types: Vec::new(),
            entry: Body {
                frame: 0,
                expr: Expr::Unreachable,
            },
            main_row: MainRow::IO,
            shapes: Shapes {
                false_: 0,
                true_: 0,
                none: 0,
                some: 0,
                nil: 0,
                cons: 0,
                pair: 0,
                char_: 0,
                unit: 0,
                done: 0,
                call: 0,
                bind_node: 0,
                row_empty: 0,
                left: 0,
                right: 0,
                recur: 0,
                sig_map: 0,
                print: 0,
                read_line: 0,
                read_all: 0,
                console: 0,
                keys_mode: 0,
                read_bytes: 0,
                write: 0,
                random_seed: 0,
                args: 0,
                print_error: 0,
                host: 0,
                wire_absent: 0,
                wire_number: 0,
                wire_words: 0,
                wire_items: 0,
                wire_bytes: 0,
                bytes_buffered: 0,
                console_record: 0,
                stop: 0,
            },
        }
    }

    fn body(p: &Program, i: usize) -> &Expr {
        match &p.globals[i].kind {
            GlobalKind::Function { body, .. } | GlobalKind::Constant { body } => &body.expr,
            GlobalKind::Native(_) => panic!("a native"),
        }
    }

    /// A constructor with an `Erased` field and nothing else open is
    /// shared; one with a call in a field is not closed, so it stays built
    /// for [`crate::trmc`] to give a hole, which it also writes as `Erased`
    /// (SW-7443).
    #[test]
    fn erased_fields_are_shared_but_a_turns_hole_stays_built() {
        let erased = || vec![Expr::Erased, Expr::Lit(Lit::Nat(4u32.into()))];
        let with_call = || {
            vec![
                Expr::Local(0),
                Expr::Call(GlobalId(1), vec![Expr::Local(0)]),
            ]
        };
        let mut p = program(vec![
            function("closed", Expr::Ctor(TypeId(0), 1, erased())),
            function("build", Expr::Ctor(TypeId(0), 1, with_call())),
        ]);
        assert_eq!(share_closed_data(&mut p), 1);
        assert!(matches!(body(&p, 0), Expr::Global(_)), "{:?}", body(&p, 0));
        assert_eq!(
            format!("{:?}", body(&p, 1)),
            format!("{:?}", Expr::Ctor(TypeId(0), 1, with_call()))
        );
        let Some(Global {
            kind: GlobalKind::Constant { body },
            ..
        }) = p.globals.last()
        else {
            panic!("a constant")
        };
        assert_eq!(
            format!("{:?}", body.expr),
            format!("{:?}", Expr::Ctor(TypeId(0), 1, erased()))
        );
    }
}

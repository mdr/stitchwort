//! A loop's record carried as its fields (docs/proposals/loop-records.md).
//!
//! A loop that keeps its state in a record takes it apart and builds a new
//! one every turn: `foldLeft` with a running pair, or `Nat.iterate` over a
//! `Game`. For such a function `g` and its record parameter `p` this pass
//! makes a copy, `g[fields]`, that takes the record's fields in `p`'s
//! place, and every call of `g` that builds the record there and then
//! calls the copy with the fields instead. Nothing builds the record until
//! the loop returns it.
//!
//! - **Which loops.** `g` calls itself, only in tail position. In each of
//!   those calls the argument for `p` is the record built there, or `p`
//!   unchanged, or branches that each end in one of these, and at least one
//!   builds it. The record's type has one constructor, with at most
//!   [`MAX_FIELDS`] runtime fields.
//! - **What else may read `p`.** A match on it; returning it at the end of
//!   the body, where the copy builds it; and passing it to a *helper*: a
//!   function that doesn't recurse and in turn only takes that parameter
//!   apart, or passes it to another helper ([`HELPER_DEPTH`]). A helper gets
//!   a `[fields]` copy too, written in place of its call if that is the only
//!   one and it gains by it ([`takes_fields_apart`]). Anything else (storing
//!   the record, capturing it, giving it to a function value or another
//!   function) refuses the loop, since the copy would have to build a record
//!   that the loop itself never builds.
//! - **Which calls.** A call whose argument is some other record, or one of
//!   constants alone, which [`crate::opt::share_closed_data`] builds once a
//!   run, stays a call of `g`: its first turn takes the record apart, and
//!   the turn that builds the next one goes on in the copy.
//!
//! **What changes.** No answer: everything here is pure and total (this runs
//! before [`crate::direct`] makes partial code recurse, and leaves functions
//! of partial code alone). A call of a copy is a tail call where the call of
//! the original was and enters one frame where it did, so steps and frames
//! are the same, or fewer by the helpers written in place. The copy builds
//! at most one record each time it's entered, where it's returned, and each
//! entry is a record that wasn't built: so never more records are built than
//! before. Cells newly allocated can be one more an entry: the record built at
//! a call could refill a cell taken apart before it, and the copy gets that
//! cell only if nothing the caller may build later wants one of its size
//! ([`crate::code`]).
//!
//! Each argument and field is evaluated where and in the order it was, so an
//! array's last use doesn't move.
//!
//! One record parameter a function, no records inside it, and no loops
//! through a second function.

use std::rc::Rc;

use stitchwort_core::collections::{HashMap, HashSet};

use crate::ir::{
    Arm, Body, Expr, Global, GlobalId, GlobalKind, MatchKind, Program, Reuse, Slot, TypeId,
};
use crate::opt::{MAX_NESTING, arithmetic, children, children_mut, nesting, size, trivial};
use crate::trmc::Graph;

/// The widest record carried as its fields: the widest measured. A loop
/// that changes one field of eight, or passes all eight to a helper twice a
/// turn, still runs fewer instructions than with the record
/// (docs/proposals/loop-records.md, "How wide").
pub const MAX_FIELDS: usize = 8;
/// How many helpers deep a record is followed.
pub const HELPER_DEPTH: u32 = 3;
/// The largest helper written in place of its only call, and the largest
/// one copied.
pub const INLINE_SIZE: usize = 200;
/// How much code moving a call into its argument's branches may copy.
const PUSH_SIZE: usize = 48;
/// The most copies made for a program.
pub const MAX_COPIES: usize = 256;
/// The most the copies may add to the program's IR nodes, in percent, or
/// [`MIN_GROWTH`] nodes if that's more.
pub const MAX_GROWTH: usize = 25;
pub const MIN_GROWTH: usize = 2_000;

/// Whether the pass is on: `STITCHWORT_LOOP_RECORDS=0` turns it off, for
/// comparing and for bisecting. [`with_switch`] overrides it on one thread.
pub fn enabled() -> bool {
    SWITCH
        .get()
        .unwrap_or_else(|| std::env::var_os("STITCHWORT_LOOP_RECORDS").is_none_or(|v| v != "0"))
}

thread_local! {
    static SWITCH: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

/// Runs `f` with the pass on or off on this thread whatever the environment
/// says: for tests that compare the two.
pub fn with_switch<R>(on: bool, f: impl FnOnce() -> R) -> R {
    let before = SWITCH.replace(Some(on));
    let result = f();
    SWITCH.set(before);
    result
}

/// What a copy's name ends in, before what a later pass adds.
const MARK: &str = "[fields";

/// Whether `name` is that of a copy this pass made, or of a copy of one that
/// takes a reuse token or lends. No name a program can write has a bracket.
pub(crate) fn is_copy(name: &str) -> bool {
    let name = match name
        .rfind("[reuse")
        .or_else(|| name.rfind(crate::lend::MARK))
    {
        Some(at) => &name[..at],
        None => name,
    };
    name.rfind('[')
        .is_some_and(|at| name[at..].starts_with(MARK))
}

/// A record parameter to be carried as its fields.
#[derive(Clone, Copy)]
struct Record {
    param: u32,
    type_: TypeId,
    fields: u32,
}

/// A function and the parameter of it that a copy takes as fields.
type Key = (GlobalId, u32);

/// Makes the copies and points calls at them. `partial` says which globals
/// are functions of partial code, by index; it's extended for the copies.
/// Returns how many loops were changed.
pub fn apply(program: &mut Program, partial: &mut Vec<bool>) -> usize {
    let mut finder = Finder {
        graph: Graph::new(program),
        program,
        partial,
        nodes: program_size(program),
        added: 0,
        copies: Vec::new(),
        loops: HashMap::default(),
    };
    for g in 0..program.globals.len() {
        finder.consider(GlobalId(u32::try_from(g).expect("fits")));
    }
    let (copies, loops) = (finder.copies, finder.loops);
    if loops.is_empty() {
        return 0;
    }

    // Each turn's call goes to the ends of its argument's branches, so that
    // the record is built, or `p`, right at the call.
    each_body(program, &mut |body| push_calls(&mut body.expr, &loops));

    let first = program.globals.len();
    let ids: HashMap<Key, GlobalId> = (copies.iter().enumerate())
        .map(|(i, (key, _))| (*key, GlobalId(u32::try_from(first + i).expect("fits"))))
        .collect();
    let mut names: HashSet<Rc<str>> = program.globals.iter().map(|g| g.name.clone()).collect();
    for ((g, param), record) in &copies {
        let global = &program.globals[g.0 as usize];
        let GlobalKind::Function { params, body } = &global.kind else {
            unreachable!("only functions are copied");
        };
        let mut name: Rc<str> = format!("{}[fields]", global.name).into();
        if !names.insert(name.clone()) {
            name = format!("{}[fields{param}]", global.name).into();
            names.insert(name.clone());
        }
        let copy = Global {
            name,
            def: global.def,
            kind: with_fields(*params, body, *record, &ids),
            reuse: Reuse::None,
        };
        program.globals.push(copy);
        partial.push(false);
    }
    each_body(program, &mut |body| {
        enter_copies(&mut body.expr, &loops, &ids, &mut HashSet::default());
    });
    inline_helpers(program, first, &copies, &loops);
    loops.len()
}

/// Finds the loops, and the copies they need.
struct Finder<'a> {
    program: &'a Program,
    partial: &'a [bool],
    graph: Graph,
    /// The program's nodes, and those the copies add.
    nodes: usize,
    added: usize,
    copies: Vec<(Key, Record)>,
    loops: HashMap<GlobalId, Record>,
}

impl Finder<'_> {
    /// Adds `g` to the loops if it has a record parameter to carry as its
    /// fields: the first that qualifies.
    fn consider(&mut self, g: GlobalId) {
        let Some((params, body)) = self.function(g) else {
            return;
        };
        let mut own = false;
        crate::trmc::each(&body.expr, &mut |e| {
            own |= matches!(e, Expr::Call(h, _) if *h == g);
        });
        if !own {
            return;
        }
        // The copies take at least this much, so nothing is searched for once
        // the budget is spent.
        let budget = (self.nodes * MAX_GROWTH / 100).max(MIN_GROWTH);
        if self.copies.len() >= MAX_COPIES || self.added + size(&body.expr) > budget {
            return;
        }
        for param in 0..params {
            let Some(record) = self.built(&body.expr, g, param) else {
                continue;
            };
            let mut reader = Reader {
                own: Some(g),
                record,
                helpers: Vec::new(),
                taken: false,
                turns: 0,
            };
            if !reader.body(&body.expr, true) || reader.turns == 0 {
                continue;
            }
            let mut keys = vec![((g, param), record)];
            let mut taken = reader.taken;
            if !(reader.helpers.into_iter())
                .all(|h| self.helper(g, h, record, 1, &mut keys, &mut taken))
                || !taken
            {
                continue;
            }
            keys.retain(|(key, _)| self.copies.iter().all(|(k, _)| k != key));
            let nodes: usize = (keys.iter())
                .filter_map(|((h, _), _)| self.function(*h))
                .map(|(_, body)| size(&body.expr))
                .sum();
            if self.copies.len() + keys.len() > MAX_COPIES || self.added + nodes > budget {
                return;
            }
            self.added += nodes;
            self.copies.extend(keys);
            self.loops.insert(g, record);
            return;
        }
    }

    /// `g`'s parameters and body, if it's a function that may be copied.
    fn function(&self, g: GlobalId) -> Option<(u32, &Body)> {
        let i = g.0 as usize;
        match &self.program.globals[i].kind {
            GlobalKind::Function { params, body }
                if !self.partial.get(i).copied().unwrap_or(false)
                    && nesting(&body.expr) <= MAX_NESTING / 2 =>
            {
                Some((*params, body))
            }
            _ => None,
        }
    }

    /// The record that some call of `g` in `e` builds for `param`, if its
    /// type is one to carry as fields.
    fn built(&self, e: &Expr, g: GlobalId, param: u32) -> Option<Record> {
        fn end(e: &Expr) -> Option<(TypeId, usize)> {
            match e {
                Expr::Ctor(t, _, a) if !a.is_empty() => Some((*t, a.len())),
                Expr::Let(_, _, b) => end(b),
                Expr::Match(_, _, arms) => arms.iter().find_map(|a| end(&a.body)),
                Expr::NumSwitch(_, arms, d) => {
                    arms.iter().find_map(|(_, b)| end(b)).or_else(|| end(d))
                }
                Expr::If(_, t, f) => end(t).or_else(|| end(f)),
                _ => None,
            }
        }
        if let Expr::Call(h, a) = e
            && *h == g
            && let Some((type_, fields)) = end(&a[param as usize])
        {
            return (self.program.types[type_.0 as usize].ctors.len() == 1 && fields <= MAX_FIELDS)
                .then_some(Record {
                    param,
                    type_,
                    fields: u32::try_from(fields).expect("fits"),
                });
        }
        children(e).find_map(|x| self.built(x, g, param))
    }

    /// Whether `h`, called by loop `g`, or by a helper of it, with the
    /// record for parameter `param`, is a helper; adds the copies it needs
    /// to `keys`.
    fn helper(
        &self,
        g: GlobalId,
        (h, param): Key,
        of: Record,
        depth: u32,
        keys: &mut Vec<(Key, Record)>,
        taken: &mut bool,
    ) -> bool {
        if keys.iter().any(|(key, _)| *key == (h, param)) {
            return true;
        }
        let Some((_, body)) = self.function(h) else {
            return false;
        };
        if depth > HELPER_DEPTH
            || size(&body.expr) > INLINE_SIZE
            || self.recursive(h)
            || self.graph.reaches(h, g)
        {
            return false;
        }
        let record = Record { param, ..of };
        let mut reader = Reader {
            own: None,
            record,
            helpers: Vec::new(),
            taken: false,
            turns: 0,
        };
        if !reader.body(&body.expr, false) {
            return false;
        }
        *taken |= reader.taken;
        keys.push(((h, param), record));
        (reader.helpers.into_iter()).all(|next| self.helper(g, next, of, depth + 1, keys, taken))
    }

    /// Whether `h` can come back to itself.
    fn recursive(&self, h: GlobalId) -> bool {
        let GlobalKind::Function { body, .. } = &self.program.globals[h.0 as usize].kind else {
            return false;
        };
        (crate::trmc::uses(self.program, &body.expr).into_iter()).any(|u| self.graph.reaches(u, h))
    }
}

/// Reads a body to see whether its record parameter can be fields.
struct Reader {
    /// The loop, or `None` in a helper.
    own: Option<GlobalId>,
    record: Record,
    /// The functions the record is passed to, and for which parameter.
    helpers: Vec<Key>,
    /// Whether anything takes it apart.
    taken: bool,
    /// How many of the loop's calls of itself build it.
    turns: usize,
}

impl Reader {
    fn is(&self, e: &Expr) -> bool {
        matches!(e, Expr::Local(s) if *s == self.record.param)
    }

    /// Whether every read of the record in `e` is one the copy can do with
    /// the fields, and every call of the loop is a turn. `tail` says whether
    /// `e`'s value is the body's.
    fn body(&mut self, e: &Expr, tail: bool) -> bool {
        match e {
            Expr::Local(_) => !self.is(e) || (tail && self.own.is_some()),
            Expr::Match(x, k, arms) => {
                if self.is(x) {
                    if *k != MatchKind::Data(self.record.type_) || arms.len() != 1 {
                        return false;
                    }
                    self.taken = true;
                } else if !self.body(x, false) {
                    return false;
                }
                arms.iter().all(|a| self.body(&a.body, tail))
            }
            Expr::Let(_, v, b) => self.body(v, false) && self.body(b, tail),
            Expr::NumSwitch(x, arms, d) => {
                self.body(x, false)
                    && arms.iter().all(|(_, b)| self.body(b, tail))
                    && self.body(d, tail)
            }
            Expr::If(c, t, f) => self.body(c, false) && self.body(t, tail) && self.body(f, tail),
            Expr::Call(h, args) if Some(*h) == self.own => tail && self.turn(args),
            Expr::Call(h, args) => {
                let mut passed = args.iter().enumerate().filter(|(_, x)| self.is(x));
                match (passed.next(), passed.next()) {
                    (None, _) => args.iter().all(|x| self.body(x, false)),
                    (Some((i, _)), None) => {
                        let i = u32::try_from(i).expect("fits");
                        if !self.helpers.contains(&(*h, i)) {
                            self.helpers.push((*h, i));
                        }
                        args.iter().all(|x| self.is(x) || self.body(x, false))
                    }
                    _ => false,
                }
            }
            _ => children(e).all(|x| self.body(x, false)),
        }
    }

    /// Whether the loop's call of itself with `args` is a turn.
    fn turn(&mut self, args: &[Expr]) -> bool {
        let at = self.record.param as usize;
        let others = || {
            args.iter()
                .enumerate()
                .filter(move |(i, _)| *i != at)
                .map(|(_, x)| x)
        };
        if !others().all(|x| self.body(x, false)) {
            return false;
        }
        let ends = self.ends(&args[at]);
        let Some(ends) = ends else { return false };
        matches!(args[at], Expr::Ctor(..) | Expr::Local(_)) || pushes(args, at, ends)
    }

    /// How many ends `e`, the record for the next turn, has, if each builds
    /// it or is `p`.
    fn ends(&mut self, e: &Expr) -> Option<usize> {
        match e {
            Expr::Ctor(t, _, a) if *t == self.record.type_ => {
                if !a.iter().all(|x| self.body(x, false)) {
                    return None;
                }
                if !constant(e, &HashSet::default()) {
                    self.turns += 1;
                }
                Some(1)
            }
            Expr::Local(_) if self.is(e) => Some(1),
            Expr::Unreachable => Some(0),
            Expr::Let(_, v, b) => {
                if !self.body(v, false) {
                    return None;
                }
                self.ends(b)
            }
            Expr::Match(x, k, arms) => {
                if self.is(x) {
                    if *k != MatchKind::Data(self.record.type_) || arms.len() != 1 {
                        return None;
                    }
                    self.taken = true;
                } else if !self.body(x, false) {
                    return None;
                }
                arms.iter().map(|a| self.ends(&a.body)).sum()
            }
            Expr::NumSwitch(x, arms, d) => {
                if !self.body(x, false) {
                    return None;
                }
                let arms: usize = arms.iter().map(|(_, b)| self.ends(b)).sum::<Option<_>>()?;
                Some(arms + self.ends(d)?)
            }
            Expr::If(c, t, f) => {
                if !self.body(c, false) {
                    return None;
                }
                Some(self.ends(t)? + self.ends(f)?)
            }
            _ => None,
        }
    }
}

/// Whether a call with `args` may move into the `ends` ends of argument
/// `at`: the others do nothing but read variables and add numbers, so it
/// doesn't matter when they're evaluated, and copying them is cheap.
fn pushes(args: &[Expr], at: usize, ends: usize) -> bool {
    let others = || {
        args.iter()
            .enumerate()
            .filter(move |(i, _)| *i != at)
            .map(|(_, x)| x)
    };
    others().all(|x| trivial(x) || arithmetic(x))
        && (1 + others().map(size).sum::<usize>()) * ends.saturating_sub(1) <= PUSH_SIZE
}

/// How many ends `e` has, and whether one builds a record of type `t`.
fn ends_of(e: &Expr, t: TypeId) -> (usize, bool) {
    let both = |a: (usize, bool), b: (usize, bool)| (a.0 + b.0, a.1 || b.1);
    match e {
        Expr::Unreachable => (0, false),
        Expr::Let(_, _, b) => ends_of(b, t),
        Expr::Match(_, _, arms) => (arms.iter())
            .map(|a| ends_of(&a.body, t))
            .fold((0, false), both),
        Expr::NumSwitch(_, arms, d) => (arms.iter())
            .map(|(_, b)| ends_of(b, t))
            .fold(ends_of(d, t), both),
        Expr::If(_, a, b) => both(ends_of(a, t), ends_of(b, t)),
        Expr::Ctor(u, _, a) => (1, *u == t && !a.is_empty()),
        _ => (1, false),
    }
}

/// Moves each call of a loop in `e` whose record argument is a `let` or
/// branches, one of which builds the record, to the ends of that argument.
fn push_calls(e: &mut Expr, loops: &HashMap<GlobalId, Record>) {
    for x in children_mut(e) {
        push_calls(x, loops);
    }
    let Expr::Call(g, args) = e else { return };
    let Some(record) = loops.get(g) else { return };
    let at = record.param as usize;
    if !matches!(
        args[at],
        Expr::Let(..) | Expr::Match(..) | Expr::NumSwitch(..) | Expr::If(..)
    ) {
        return;
    }
    let (ends, builds) = ends_of(&args[at], record.type_);
    if !builds || !pushes(args, at, ends) {
        return;
    }
    // The argument's own variables have slots free where the call is, so
    // they hide none that the other arguments read.
    let argument = std::mem::replace(&mut args[at], Expr::Erased);
    let (g, args) = (*g, std::mem::take(args));
    *e = at_ends(argument, &mut |end| {
        let mut args = args.clone();
        args[at] = end;
        Expr::Call(g, args)
    });
}

/// `e` with `f` applied to each of its ends.
fn at_ends(e: Expr, f: &mut impl FnMut(Expr) -> Expr) -> Expr {
    match e {
        Expr::Unreachable => e,
        Expr::Let(s, v, b) => Expr::Let(s, v, Box::new(at_ends(*b, f))),
        Expr::Match(x, k, arms) => Expr::Match(
            x,
            k,
            (arms.into_iter())
                .map(|a| Arm {
                    body: at_ends(a.body, f),
                    ..a
                })
                .collect(),
        ),
        Expr::NumSwitch(x, arms, d) => Expr::NumSwitch(
            x,
            (arms.into_iter())
                .map(|(n, b)| (n, at_ends(b, f)))
                .collect(),
            Box::new(at_ends(*d, f)),
        ),
        Expr::If(c, a, b) => {
            let a = at_ends(*a, f);
            Expr::If(c, Box::new(a), Box::new(at_ends(*b, f)))
        }
        _ => f(e),
    }
}

/// Whether `e` is made of constants alone, `constants` being the variables
/// bound to such values: what [`crate::opt::share_closed_data`] builds once.
fn constant(e: &Expr, constants: &HashSet<Slot>) -> bool {
    match e {
        Expr::Lit(_) | Expr::Global(_) | Expr::Erased => true,
        Expr::Local(s) => constants.contains(s),
        Expr::Ctor(_, _, a) => a.iter().all(|x| constant(x, constants)),
        _ => false,
    }
}

/// Makes each call in `e` of a loop with the record built right there a
/// call of the loop's copy with the record's fields.
fn enter_copies(
    e: &mut Expr,
    loops: &HashMap<GlobalId, Record>,
    ids: &HashMap<Key, GlobalId>,
    constants: &mut HashSet<Slot>,
) {
    match e {
        Expr::Let(s, v, b) => {
            enter_copies(v, loops, ids, constants);
            let known = constant(v, constants);
            let before = if known {
                !constants.insert(*s)
            } else {
                constants.remove(s)
            };
            enter_copies(b, loops, ids, constants);
            if before {
                constants.insert(*s);
            } else {
                constants.remove(s);
            }
        }
        Expr::Match(x, _, arms) => {
            enter_copies(x, loops, ids, constants);
            for arm in arms {
                let hidden: Vec<Slot> = (arm.fields.iter())
                    .filter_map(|(_, s)| constants.remove(s).then_some(*s))
                    .collect();
                enter_copies(&mut arm.body, loops, ids, constants);
                constants.extend(hidden);
            }
        }
        _ => {
            for x in children_mut(e) {
                enter_copies(x, loops, ids, constants);
            }
        }
    }
    let Expr::Call(g, args) = e else { return };
    let Some(record) = loops.get(g) else { return };
    let at = record.param as usize;
    if constant(&args[at], constants) {
        return;
    }
    if let Expr::Ctor(_, _, fields) = &mut args[at] {
        let fields = std::mem::take(fields);
        args.splice(at..=at, fields);
        *g = ids[&(*g, record.param)];
    }
}

/// What a variable of the original stands for in a copy.
#[derive(Clone)]
enum Bound {
    /// This: a variable, or a value free to copy.
    Value(Expr),
    /// The record whose fields are in these slots.
    Fields(Rc<[Slot]>),
}

/// A copy of the function with `params` parameters and `body` that takes
/// `record` as its fields.
fn with_fields(
    params: u32,
    body: &Body,
    record: Record,
    ids: &HashMap<Key, GlobalId>,
) -> GlobalKind {
    let extra = record.fields - 1;
    let mut map = HashMap::default();
    for p in 0..params {
        let bound = if p == record.param {
            Bound::Fields((p..p + record.fields).collect())
        } else {
            let slot = if p > record.param { p + extra } else { p };
            Bound::Value(Expr::Local(slot))
        };
        map.insert(p, bound);
    }
    let params = params + extra;
    let mut copier = Copier {
        map,
        next: params,
        frame: params,
        type_: record.type_,
        ids,
        inline: &HashMap::default(),
    };
    let expr = copier.expr(&body.expr);
    GlobalKind::Function {
        params,
        body: Body {
            frame: copier.frame,
            expr,
        },
    }
}

/// Copies a body, giving each variable the lowest slot free in its scope.
struct Copier<'a> {
    map: HashMap<Slot, Bound>,
    next: Slot,
    frame: u32,
    /// The type of the record in [`Bound::Fields`].
    type_: TypeId,
    ids: &'a HashMap<Key, GlobalId>,
    /// The functions to write in place of a call.
    inline: &'a HashMap<GlobalId, Body>,
}

impl Copier<'_> {
    fn bind(&mut self, s: Slot) -> (Slot, Option<Bound>) {
        let n = self.fresh();
        (n, self.map.insert(s, Bound::Value(Expr::Local(n))))
    }

    fn fresh(&mut self) -> Slot {
        let n = self.next;
        self.next += 1;
        self.frame = self.frame.max(self.next);
        n
    }

    fn restore(&mut self, s: Slot, before: Option<Bound>) {
        match before {
            Some(b) => self.map.insert(s, b),
            None => self.map.remove(&s),
        };
    }

    fn fields(&self, e: &Expr) -> Option<Rc<[Slot]>> {
        match e {
            Expr::Local(s) => match self.map.get(s) {
                Some(Bound::Fields(fields)) => Some(fields.clone()),
                _ => None,
            },
            _ => None,
        }
    }

    fn all(&mut self, es: &[Expr]) -> Vec<Expr> {
        es.iter().map(|e| self.expr(e)).collect()
    }

    fn expr(&mut self, e: &Expr) -> Expr {
        match e {
            Expr::Local(s) => match self.map.get(s) {
                Some(Bound::Value(v)) => v.clone(),
                // Returned at the loop's end.
                Some(Bound::Fields(fields)) => Expr::Ctor(
                    self.type_,
                    0,
                    fields.iter().map(|f| Expr::Local(*f)).collect(),
                ),
                None => unreachable!("every variable is bound"),
            },
            Expr::Captured(_)
            | Expr::Global(_)
            | Expr::Erased
            | Expr::Lit(_)
            | Expr::DoneK
            | Expr::Unreachable => e.clone(),
            Expr::Call(g, args) => self.call(*g, args),
            Expr::Prim(op, a) => Expr::Prim(*op, self.all(a)),
            Expr::PartialApp(g, a) => Expr::PartialApp(*g, self.all(a)),
            Expr::Apply(f, a) => {
                let f = self.expr(f);
                Expr::Apply(Box::new(f), self.all(a))
            }
            Expr::Closure(l, a) => Expr::Closure(*l, self.all(a)),
            Expr::Ctor(t, c, a) => Expr::Ctor(*t, *c, self.all(a)),
            Expr::Let(s, v, b) => {
                let v = self.expr(v);
                let free = self.next;
                let (n, before) = self.bind(*s);
                let b = self.expr(b);
                self.restore(*s, before);
                self.next = free;
                Expr::Let(n, Box::new(v), Box::new(b))
            }
            Expr::Match(x, k, arms) => {
                if let Some(fields) = self.fields(x) {
                    let arm = &arms[0];
                    let saved: Vec<_> = (arm.fields.iter())
                        .map(|(i, s)| {
                            let field = Bound::Value(Expr::Local(fields[*i as usize]));
                            (*s, self.map.insert(*s, field))
                        })
                        .collect();
                    let body = self.expr(&arm.body);
                    for (s, before) in saved.into_iter().rev() {
                        self.restore(s, before);
                    }
                    return body;
                }
                let x = self.expr(x);
                let arms = (arms.iter())
                    .map(|arm| {
                        let free = self.next;
                        let mut saved = Vec::new();
                        let fields = (arm.fields.iter())
                            .map(|(i, s)| {
                                let (n, before) = self.bind(*s);
                                saved.push((*s, before));
                                (*i, n)
                            })
                            .collect();
                        let body = self.expr(&arm.body);
                        for (s, before) in saved.into_iter().rev() {
                            self.restore(s, before);
                        }
                        self.next = free;
                        Arm {
                            ctor: arm.ctor,
                            fields,
                            body,
                        }
                    })
                    .collect();
                Expr::Match(Box::new(x), *k, arms)
            }
            Expr::NumSwitch(x, arms, d) => {
                let x = self.expr(x);
                let arms = (arms.iter())
                    .map(|(n, b)| (n.clone(), self.expr(b)))
                    .collect();
                Expr::NumSwitch(Box::new(x), arms, Box::new(self.expr(d)))
            }
            Expr::If(c, t, f) => {
                let c = self.expr(c);
                let t = self.expr(t);
                Expr::If(Box::new(c), Box::new(t), Box::new(self.expr(f)))
            }
        }
    }

    fn call(&mut self, g: GlobalId, args: &[Expr]) -> Expr {
        // The record passed on whole: to the loop's next turn, unchanged, or
        // to a helper.
        if let Some(at) = args.iter().position(|a| self.fields(a).is_some()) {
            let fields = self.fields(&args[at]).expect("found");
            let copy = self.ids[&(g, u32::try_from(at).expect("fits"))];
            let mut out = self.all(&args[..at]);
            out.extend(fields.iter().map(|f| Expr::Local(*f)));
            out.extend(self.all(&args[at + 1..]));
            return Expr::Call(copy, out);
        }
        let inline = self.inline;
        let Some(body) = inline.get(&g) else {
            return Expr::Call(g, self.all(args));
        };
        // The helper's body, its parameters bound to the arguments in order.
        // An argument is copied only when those before it have their slots:
        // it's evaluated in their scope, so its own variables need others.
        let free = self.next;
        let mut lets = Vec::new();
        let mut map = HashMap::default();
        for (p, arg) in args.iter().enumerate() {
            let arg = self.expr(arg);
            let value = if trivial(&arg) {
                arg
            } else {
                let n = self.fresh();
                lets.push((n, arg));
                Expr::Local(n)
            };
            map.insert(u32::try_from(p).expect("fits"), Bound::Value(value));
        }
        let outer = std::mem::replace(&mut self.map, map);
        let mut out = self.expr(&body.expr);
        self.map = outer;
        self.next = free;
        for (n, v) in lets.into_iter().rev() {
            out = Expr::Let(n, Box::new(v), Box::new(out));
        }
        out
    }
}

/// Whether `e` takes apart a field of something it has taken apart, `fields`
/// being those in scope.
///
/// Such a helper stays a call: in a body of its own its parameters are
/// borrowed ([`crate::borrow`]), and so is a field it only reads, where the
/// loop's body would probably count each on every read. Written in place,
/// 2021 day 17's `past`, which reads the corners of a box, made the program
/// run 14% more instructions; memory-game's `nextAfter`, which reads no
/// field's fields, saves it 19% (docs/proposals/loop-records.md).
fn takes_fields_apart(e: &Expr, fields: &mut HashSet<Slot>) -> bool {
    match e {
        Expr::Match(x, MatchKind::Data(_), arms) => {
            if matches!(**x, Expr::Local(s) if fields.contains(&s)) {
                return true;
            }
            takes_fields_apart(x, fields)
                || arms.iter().any(|arm| {
                    let new: Vec<Slot> = (arm.fields.iter())
                        .filter_map(|(_, s)| fields.insert(*s).then_some(*s))
                        .collect();
                    let found = takes_fields_apart(&arm.body, fields);
                    for s in new {
                        fields.remove(&s);
                    }
                    found
                })
        }
        _ => children(e).any(|x| takes_fields_apart(x, fields)),
    }
}

/// Writes each helper's copy (among `copies`, the globals from `first` on)
/// that has one call in the program in place of that call.
fn inline_helpers(
    program: &mut Program,
    first: usize,
    copies: &[(Key, Record)],
    loops: &HashMap<GlobalId, Record>,
) {
    let mut calls: HashMap<GlobalId, usize> = HashMap::default();
    for global in &program.globals[first..] {
        if let GlobalKind::Function { body, .. } = &global.kind {
            crate::trmc::each(&body.expr, &mut |e| {
                if let Expr::Call(g, _) = e {
                    *calls.entry(*g).or_default() += 1;
                }
            });
        }
    }
    // Only the copies call a helper's copy.
    let mut inline: HashMap<GlobalId, Body> = HashMap::default();
    for (i, ((g, param), _)) in copies.iter().enumerate() {
        let id = GlobalId(u32::try_from(first + i).expect("fits"));
        let is_loop = loops.get(g).is_some_and(|r| r.param == *param);
        if let GlobalKind::Function { body, .. } = &program.globals[first + i].kind
            && !is_loop
            && calls.get(&id) == Some(&1)
            && !takes_fields_apart(&body.expr, &mut HashSet::default())
        {
            inline.insert(id, body.clone());
        }
    }
    if inline.is_empty() {
        return;
    }
    for global in &mut program.globals[first..] {
        let GlobalKind::Function { params, body } = &mut global.kind else {
            continue;
        };
        let mut copier = Copier {
            map: (0..*params)
                .map(|p| (p, Bound::Value(Expr::Local(p))))
                .collect(),
            next: *params,
            frame: *params,
            type_: TypeId(0),
            ids: &HashMap::default(),
            inline: &inline,
        };
        let expr = copier.expr(&body.expr);
        *body = Body {
            frame: copier.frame,
            expr,
        };
    }
}

/// Calls `f` on every body of the program.
fn each_body(program: &mut Program, f: &mut impl FnMut(&mut Body)) {
    for global in &mut program.globals {
        if let GlobalKind::Function { body, .. } | GlobalKind::Constant { body } = &mut global.kind
        {
            f(body);
        }
    }
    for lambda in &mut program.lambdas {
        f(&mut lambda.body);
    }
    f(&mut program.entry);
}

/// The program's IR nodes: its globals', lambdas' and entry's.
fn program_size(program: &Program) -> usize {
    let globals: usize = (program.globals.iter())
        .map(|global| match &global.kind {
            GlobalKind::Function { body, .. } | GlobalKind::Constant { body } => size(&body.expr),
            GlobalKind::Native(_) => 0,
        })
        .sum();
    let lambdas: usize = program.lambdas.iter().map(|l| size(&l.body.expr)).sum();
    globals + lambdas + size(&program.entry.expr)
}

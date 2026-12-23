//! A `match` on `Array.get` without the `Option`.
//!
//! `match xs.get i with | Some x => e | None => d` asks the runtime for a
//! `Some` cell only to take it apart. The optimiser removes a constructor the
//! IR builds, but this one is built inside `%ArrayGet`. So here a variable
//! bound to `%ArrayGet(xs, i)` and only ever matched becomes
//! `if %ArrayInside(xs, i) then (let x = %ArrayGetLt(xs, i); e) else d`,
//! which native code runs in line. `Array.swap`, `Array.modify` and any
//! program's own lookups are covered alike.
//!
//! - **The element is read where the `get` was**, never at the match. Between
//!   the two the array may be changed: reading late would hold it longer, and
//!   the change would copy it. If the match isn't what the `get` is bound
//!   for directly, the variable becomes the test's `Bool`, and a second one
//!   holds the element (`Erased` past the end).
//! - **Two arrays read, then matched** (`match xs.get i, ys.get j`): what
//!   stands between the first `get` and its match is only other `get`s and
//!   arithmetic, which are copied into both branches, so each `get` meets its
//!   match and no `Bool` is made. At most [`BETWEEN`] of them, and those a
//!   branch doesn't read are dropped there.
//! - **A match in a function of its own**, as the elaborator makes of one
//!   that isn't a definition's whole body: a call that passes a `get` for a
//!   parameter the function only matches is replaced by its body, if small.
//!   (The optimiser inlines most such calls, but not one of a function that
//!   comes after its caller.) That is a step and a frame less. A search that
//!   passes its own next `get` to itself is a loop and is left as it is, with
//!   its `Option`s: unfolded, it would only be longer.
//! - **Steps.** `%ArrayInside` is not a comparison of numbers: `Limits::
//!   number_words` charges those for a big index, and `%ArrayGet` never was.
//!
//! Runs after [`crate::direct`], whose code may run forever: a `let` is only
//! dropped or copied here if its value calls nothing.

use crate::direct::is_twin;
use crate::ir::{Body, Expr, Global, GlobalId, GlobalKind, MatchKind, PrimOp, Program, Slot};
use crate::natives::ArrayNative;
use crate::opt::{
    CONTEXT_SIZE, applied, arithmetic, calls, children, children_mut, reads, renamed, size, trivial,
};

/// The most `let`s copied into both branches of a match.
const BETWEEN: usize = 4;

/// The most calls inlined in one body, so that it stays small.
const FUEL: u32 = 50;

const GET: PrimOp = PrimOp::Array(ArrayNative::Get);

pub fn apply(program: &mut Program) {
    let some = program.shapes.some;
    for i in 0..program.globals.len() {
        let partial = is_twin(&program.globals[i].name);
        // Taken out while it changes: a call of itself isn't inlined.
        let mut kind = std::mem::replace(
            &mut program.globals[i].kind,
            GlobalKind::Native(PrimOp::Tick),
        );
        if let GlobalKind::Function { body, .. } | GlobalKind::Constant { body } = &mut kind {
            within(body, some, &program.globals, partial);
        }
        program.globals[i].kind = kind;
    }
    for lambda in &mut program.lambdas {
        within(&mut lambda.body, some, &program.globals, false);
    }
    within(&mut program.entry, some, &program.globals, false);
}

fn within(body: &mut Body, some: u32, globals: &[Global], partial: bool) {
    let mut cx = Cx {
        globals,
        partial,
        fuel: FUEL,
        inlined: Vec::new(),
        next: body.frame,
        some,
    };
    cx.walk(&mut body.expr);
    body.frame = cx.next;
}

struct Cx<'a> {
    globals: &'a [Global],
    /// Whether this body may run forever, and so may one inlined into it.
    partial: bool,
    /// How many more calls may be inlined.
    fuel: u32,
    /// The functions whose inlined code is being changed, which isn't given
    /// a second copy of theirs: two matchers may call each other.
    inlined: Vec<GlobalId>,
    /// The next fresh slot.
    next: Slot,
    /// `Some`'s tag.
    some: u32,
}

impl<'a> Cx<'a> {
    fn fresh(&mut self) -> Slot {
        self.next += 1;
        self.next - 1
    }

    fn walk(&mut self, e: &mut Expr) {
        let depth = self.inlined.len();
        if let Expr::Call(g, args) = e
            && self.fuel > 0
            && args.iter().any(is_get)
            && let Some(body) = self.matcher(*g, args)
        {
            self.fuel -= 1;
            self.inlined.push(*g);
            let mut lets = Vec::new();
            let args = std::mem::take(args)
                .into_iter()
                .map(|a| {
                    if trivial(&a) {
                        return a;
                    }
                    let s = self.fresh();
                    lets.push((s, a));
                    Expr::Local(s)
                })
                .collect();
            *e = bind(lets, applied(body, args, &mut self.next));
        }
        if let Expr::Match(x, MatchKind::Data(_), _) = e
            && matches!(**x, Expr::Prim(GET, _))
        {
            let slot = self.fresh();
            let get = std::mem::replace(&mut **x, Expr::Local(slot));
            let body = std::mem::replace(e, Expr::Erased);
            *e = Expr::Let(slot, Box::new(get), Box::new(body));
        }
        if let Expr::Let(slot, value, body) = e
            && is_get(value)
            && only_matched(body, *slot)
        {
            let Expr::Let(slot, value, body) = std::mem::replace(e, Expr::Erased) else {
                unreachable!("matched above")
            };
            *e = self.without_option(slot, *value, *body);
        }
        for child in children_mut(e) {
            self.walk(child);
        }
        self.inlined.truncate(depth);
    }

    /// The body of function `g`, if it is small, isn't a loop, and only
    /// matches a parameter that `args` gives a `get`.
    fn matcher(&self, g: GlobalId, args: &[Expr]) -> Option<&'a Expr> {
        let global = &self.globals[g.0 as usize];
        let GlobalKind::Function { body, .. } = &global.kind else {
            return None;
        };
        let fits = (self.partial || !is_twin(&global.name))
            && !self.inlined.contains(&g)
            && !calls(&body.expr, g.0 as usize)
            && size(&body.expr) <= CONTEXT_SIZE
            && (0..)
                .zip(args)
                .any(|(p, a)| is_get(a) && only_matched(&body.expr, p));
        fits.then_some(&body.expr)
    }

    /// `let slot = value; body`, where `value` is a `get` under its `let`s
    /// and `body` only matches `slot`.
    fn without_option(&mut self, slot: Slot, value: Expr, body: Expr) -> Expr {
        let mut lets = Vec::new();
        // The value's own variables now scope over `body` too, which may
        // bind the same slots.
        let mut value = match value {
            Expr::Let(..) => renamed(&value, &mut self.next),
            _ => value,
        };
        while let Expr::Let(s, v, b) = value {
            lets.push((s, *v));
            value = *b;
        }
        let Expr::Prim(_, args) = value else {
            unreachable!("a `get`")
        };
        // Both are read twice, so each must be a variable or a literal.
        let args: Vec<Expr> = args
            .into_iter()
            .map(|a| match a {
                Expr::Local(_) | Expr::Lit(_) => a,
                a => {
                    let s = self.fresh();
                    lets.push((s, a));
                    Expr::Local(s)
                }
            })
            .collect();
        let inside = Expr::Prim(PrimOp::Array(ArrayNative::Inside), args.clone());
        let element = Expr::Prim(PrimOp::Array(ArrayNative::GetLt), args);
        let out = match self.split(slot, body) {
            Ok((x, yes, no)) => {
                let yes = match x {
                    Some(x) => Expr::Let(x, Box::new(element), Box::new(yes)),
                    None => yes,
                };
                Expr::If(Box::new(inside), Box::new(yes), Box::new(no))
            }
            Err(mut body) => {
                let x = self.fresh();
                self.test_for_match(&mut body, slot, x);
                if reads(&body, x) > 0 {
                    let read = Expr::If(
                        Box::new(Expr::Local(slot)),
                        Box::new(element),
                        Box::new(Expr::Erased),
                    );
                    body = Expr::Let(x, Box::new(read), Box::new(body));
                }
                Expr::Let(slot, Box::new(inside), Box::new(body))
            }
        };
        bind(lets, out)
    }

    /// `body` as the element's variable (if it is read) and the code for an
    /// index inside the array, and the code for one past its end, if `body`
    /// is the one match on `slot` under a few `let`s that can be copied;
    /// otherwise `body` back.
    fn split(&self, slot: Slot, body: Expr) -> Result<(Option<Slot>, Expr, Expr), Expr> {
        let mut at = &body;
        let mut between = 0;
        while let Expr::Let(_, v, b) = at
            && between < BETWEEN
            && copied(v)
        {
            at = b;
            between += 1;
        }
        let here = matches!(at, Expr::Match(x, ..) if matches!(**x, Expr::Local(s) if s == slot));
        if !here || reads(&body, slot) != 1 {
            return Err(body);
        }
        let mut lets = Vec::new();
        let mut at = body;
        while let Expr::Let(s, v, b) = at {
            lets.push((s, *v));
            at = *b;
        }
        let Expr::Match(_, _, arms) = at else {
            unreachable!("matched above")
        };
        let (mut x, mut yes, mut no) = (None, Expr::Unreachable, Expr::Unreachable);
        for arm in arms {
            if arm.ctor == self.some {
                x = arm.fields.first().map(|(_, s)| *s);
                yes = arm.body;
            } else {
                no = arm.body;
            }
        }
        Ok((x, bind_read(lets.clone(), yes), bind_read(lets, no)))
    }

    /// Each match on `slot` in `e` as an `if` on it, now a `Bool`, with the
    /// element in `x`.
    fn test_for_match(&self, e: &mut Expr, slot: Slot, x: Slot) {
        for child in children_mut(e) {
            self.test_for_match(child, slot, x);
        }
        if !matches!(e, Expr::Match(m, ..) if matches!(**m, Expr::Local(s) if s == slot)) {
            return;
        }
        let Expr::Match(m, _, arms) = std::mem::replace(e, Expr::Erased) else {
            unreachable!("matched above")
        };
        let (mut yes, mut no) = (Expr::Unreachable, Expr::Unreachable);
        for mut arm in arms {
            if arm.ctor == self.some {
                if let Some((_, field)) = arm.fields.first() {
                    replace(&mut arm.body, *field, x);
                }
                yes = arm.body;
            } else {
                no = arm.body;
            }
        }
        *e = Expr::If(m, Box::new(yes), Box::new(no));
    }
}

/// Whether `e` is `%ArrayGet(…)`, perhaps under `let`s.
fn is_get(e: &Expr) -> bool {
    match e {
        Expr::Prim(GET, _) => true,
        Expr::Let(_, _, b) => is_get(b),
        _ => false,
    }
}

/// Whether `e` reads `slot`, and only to match on it.
fn only_matched(e: &Expr, slot: Slot) -> bool {
    fn matches_on(e: &Expr, slot: Slot) -> usize {
        let here = matches!(e, Expr::Match(x, MatchKind::Data(_), _)
            if matches!(**x, Expr::Local(s) if s == slot));
        usize::from(here) + children(e).map(|c| matches_on(c, slot)).sum::<usize>()
    }
    let n = reads(e, slot);
    n > 0 && n == matches_on(e, slot)
}

/// Whether a `let` of `e` can be copied into both branches, or dropped: it
/// calls nothing, and is small.
fn copied(e: &Expr) -> bool {
    let simple = |e: &Expr| trivial(e) || arithmetic(e);
    match e {
        Expr::Prim(GET, args) => args.iter().all(simple),
        e => simple(e),
    }
}

/// `body` under `lets`.
fn bind(lets: Vec<(Slot, Expr)>, body: Expr) -> Expr {
    lets.into_iter().rev().fold(body, |body, (s, v)| {
        Expr::Let(s, Box::new(v), Box::new(body))
    })
}

/// `body` under those of `lets` it reads.
fn bind_read(lets: Vec<(Slot, Expr)>, body: Expr) -> Expr {
    lets.into_iter().rev().fold(body, |body, (s, v)| {
        if reads(&body, s) == 0 {
            body
        } else {
            Expr::Let(s, Box::new(v), Box::new(body))
        }
    })
}

/// Reads `to` for `from` in `e`, the scope of `from`: no slot is bound again
/// there while its variable is in scope ([`Program::validate`]).
fn replace(e: &mut Expr, from: Slot, to: Slot) {
    if let Expr::Local(s) = e {
        if *s == from {
            *s = to;
        }
        return;
    }
    for child in children_mut(e) {
        replace(child, from, to);
    }
}

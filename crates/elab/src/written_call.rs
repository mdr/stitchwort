//! The call a value came from, as the statement or a definition it leads to
//! writes it: `(holdById id).first.means way theatre` for what that computes
//! to, `List.head (List.filter …)`. For messages only, and looked for only
//! once something has failed: nothing keeps the calls while a proof is
//! checked.
//!
//! The search reads the statement, then the bodies of the definitions it
//! calls, then of those they call, and tries each call it meets. In a body
//! the parameters are what the call gave them. What isn't known there (the
//! variable of a function not applied yet, such as what an operation gives
//! back) is read off the value looked for. Whatever the way there, a call is
//! an answer only if it computes to the value in the case at hand, with what
//! was split on before that value being what the case says it is.

use std::cell::Cell;
use std::collections::VecDeque;
use std::rc::Rc;

use stitchwort_core::budget::Result;
use stitchwort_core::value::{
    Head, body_seen, conv, eval, force, quote_as_written_shown, quote_at_most, same_term,
};
use stitchwort_core::{DefId, Icit, Limits, Term, Value};

use crate::check::Ctx;

/// The most bodies one search opens, and the most calls it tries. The
/// statement of a proof about a handler reaches the handler's reads within
/// a few dozen.
const BODIES: usize = 400;
const CALLS: usize = 4_000;

/// The longest path to a case whose calls are looked for: each call tried is
/// worked out through every split of it.
const SPLITS: usize = 40;

/// The most nodes of a call, and of a value a call with unknown parts is
/// compared with: more than a message would show.
const NODES: usize = 500;

/// The most calls kept for one value, for the caller to choose from.
const KEPT: usize = 4;

/// The budget of one search, aside from the proof's.
fn limits() -> Limits {
    Limits {
        work: 500_000,
        ..crate::assume::side_limits()
    }
}

/// A value split on, on the way to a case.
pub(crate) struct Split {
    pub(crate) value: Value,
    /// What it is in the case.
    pub(crate) is: Value,
    /// Whether to look for the calls it came from.
    pub(crate) wanted: bool,
}

impl Split {
    /// The level of the variable that was split on, if it was one.
    fn variable(&self) -> Option<usize> {
        match &self.value {
            Value::Neutral(Head::Var(l, ..), spine) if spine.is_empty() => Some(*l),
            _ => None,
        }
    }
}

/// For each of `splits`, oldest first, the calls its value came from in the
/// case at `cx`, nearest the statement first. `seeds`: where to look,
/// besides the statement `cx` keeps.
pub(crate) fn find(cx: &Ctx, splits: &[Split], seeds: &[&Value]) -> Vec<Vec<Term>> {
    let mut found = vec![Vec::new(); splits.len()];
    let stuck = splits.iter().filter(|s| s.variable().is_none()).count();
    if stuck > SPLITS || !splits.iter().any(|s| s.wanted) {
        return found;
    }
    // Running out of the budget ends the search with what it has found.
    let _ = (cx.g().machine.budget).aside(limits(), || search(cx, splits, seeds, &mut found));
    found
}

fn search(cx: &Ctx, splits: &[Split], seeds: &[&Value], found: &mut [Vec<Term>]) -> Result<()> {
    let g = cx.g();
    // A variable split on is what the split says from here on, and is written
    // by its name, if a program can write it, where the call was: `caller
    // headers`, in a case where `headers` is `[]`.
    let mut env = cx.env.to_vec();
    let mut context: Vec<Entry> = env.iter().cloned().map(Entry::known).collect();
    for split in splits {
        if let Some(l) = split.variable() {
            env[l] = split.is.clone();
            context[l] = Entry {
                value: split.is.clone(),
                from: None,
                named: (!cx.names[l].contains(['✝', '%'])).then_some(l),
            };
        }
    }
    let mut read = Vec::new();
    for seed in seeds {
        read.push(quote_as_written_shown(&g, cx.level(), seed)?);
    }
    let mut calls = Vec::new();
    for (index, split) in splits.iter().enumerate() {
        if split.variable().is_some() {
            continue;
        }
        let read = |v| quote_at_most(&g, cx.level(), v, NODES as u64);
        if let (Some(term), Some(is)) = (read(&split.value)?, read(&split.is)?) {
            let value = force(&g, eval(&g, &env, &term)?)?;
            let Some(term) = read(&value)? else { continue };
            calls.push(Stuck {
                index,
                wanted: split.wanted,
                value,
                term,
                is,
            });
        }
    }
    let mut queue = VecDeque::new();
    if let Some((level, goal)) = &cx.goal
        && let Some(prefix) = context.get(..*level)
    {
        queue.push_back(Code {
            term: goal,
            env: Rc::new(prefix.to_vec()),
        });
    }
    let context = Rc::new(context);
    queue.extend(read.iter().map(|term| Code {
        term,
        env: context.clone(),
    }));
    let mut search = Search {
        cx,
        env,
        splits: calls,
        found,
        unknowns: 0,
        bodies: BODIES,
        calls: CALLS,
        queue,
    };
    while let Some(code) = search.queue.pop_front() {
        let mut pending = vec![code];
        while let Some(code) = pending.pop() {
            if search.calls == 0 || search.done() {
                return Ok(());
            }
            let first = pending.len();
            search.visit(code, &mut pending)?;
            pending[first..].reverse();
        }
    }
    Ok(())
}

/// A split of something other than a variable.
struct Stuck {
    /// Its place among all the splits.
    index: usize,
    wanted: bool,
    value: Value,
    /// The value, and what it is in the case, as terms of the context.
    term: Term,
    is: Term,
}

/// A value worked out through the splits, and the term it was read back as,
/// until it changes.
struct Reached {
    value: Value,
    term: Option<Term>,
}

/// A part of a definition's body, or of the statement, and what its
/// variables are.
#[derive(Clone)]
struct Code<'t> {
    term: &'t Term,
    env: Rc<Vec<Entry<'t>>>,
}

/// What a variable is: its value, and the code that gave it, if any did.
#[derive(Clone)]
struct Entry<'t> {
    value: Value,
    from: Option<Code<'t>>,
    /// The variable of the context to write for it, if not the value.
    named: Option<usize>,
}

impl<'t> Entry<'t> {
    fn known(value: Value) -> Self {
        Entry {
            value,
            from: None,
            named: None,
        }
    }
}

impl<'t> Code<'t> {
    fn part(&self, term: &'t Term) -> Code<'t> {
        Code {
            term,
            env: self.env.clone(),
        }
    }

    fn under(&self, term: &'t Term, bound: impl IntoIterator<Item = Entry<'t>>) -> Code<'t> {
        let mut env = self.env.to_vec();
        env.extend(bound);
        Code {
            term,
            env: Rc::new(env),
        }
    }

    fn value(&self, cx: &Ctx) -> Result<Value> {
        let env: Vec<Value> = self.env.iter().map(|e| e.value.clone()).collect();
        eval(&cx.g(), &env, self.term)
    }
}

struct Search<'s, 'e, 't> {
    cx: &'s Ctx<'e>,
    /// The context's values, with each variable split on what it is.
    env: Vec<Value>,
    splits: Vec<Stuck>,
    found: &'s mut [Vec<Term>],
    /// How many variables of functions not applied it has met: each is a
    /// variable of its own, after the context's.
    unknowns: usize,
    bodies: usize,
    calls: usize,
    /// What is still to be read, nearest the statement first.
    queue: VecDeque<Code<'t>>,
}

impl<'s, 'e: 't, 't> Search<'s, 'e, 't> {
    /// The variables there are: the context's, and the unknown ones.
    fn level(&self) -> usize {
        self.cx.level() + self.unknowns
    }

    fn done(&self) -> bool {
        (self.splits.iter()).all(|s| !s.wanted || self.found[s.index].len() >= KEPT)
    }

    /// Puts what the case says `split`'s value is in the place of it.
    fn put(&self, reached: &mut Reached, split: &Stuck) -> Result<()> {
        let g = self.cx.g();
        let level = self.level();
        if reached.term.is_none() {
            reached.term = quote_at_most(&g, level, &reached.value, NODES as u64)?;
        }
        let Some(term) = &reached.term else {
            return Ok(());
        };
        let Stuck {
            term: split, is, ..
        } = split;
        let met = Cell::new(false);
        let put = |t: &Term, binders: usize| {
            // Told apart by their heads first, since this is every sub-term.
            if std::mem::discriminant(t.strip_loc()) != std::mem::discriminant(split.strip_loc()) {
                return None;
            }
            let by = binders + self.unknowns;
            if !same_term(&split.shift(&g, by, 0).ok()?, t) {
                return None;
            }
            met.set(true);
            is.shift(&g, by, 0).ok()
        };
        let own = |l: usize| Ok(Term::Var(level - 1 - l));
        if let Ok(term) = crate::lift::replace_with(&g, term, level, &own, &put)
            && met.get()
        {
            let mut env = self.env.clone();
            env.extend((env.len()..level).map(Value::var_unmarked));
            *reached = Reached {
                value: force(&g, eval(&g, &env, &term)?)?,
                term: None,
            };
        }
        Ok(())
    }

    fn unknown(&mut self) -> Entry<'t> {
        self.unknowns += 1;
        Entry::known(Value::var_unmarked(self.level() - 1))
    }

    /// Tries `code` if it is a call, and adds its parts to `pending`.
    fn visit(&mut self, code: Code<'t>, pending: &mut Vec<Code<'t>>) -> Result<()> {
        match code.term.strip_loc() {
            Term::Lam(_, _, body, _) => {
                let bound = self.unknown();
                pending.push(code.under(body, [bound]));
            }
            Term::Pi(_, _, domain, codomain, _) => {
                pending.push(code.part(domain));
                let bound = self.unknown();
                pending.push(code.under(codomain, [bound]));
            }
            Term::Let(_, _, value, body, ..) => {
                let value = code.part(value);
                pending.push(value.clone());
                let bound = Entry {
                    value: value.value(self.cx)?,
                    from: Some(value),
                    named: None,
                };
                pending.push(code.under(body, [bound]));
            }
            Term::App(..) | Term::Proj(..) | Term::Def(_) => self.call(&code, pending)?,
            Term::Case(ix, _, branches) => {
                let matched = &code.env[code.env.len() - 1 - ix].value;
                if let Some((c, fields)) = self.constructor(matched)? {
                    if let Some(body) = branches.get(c).and_then(|b| b.body.as_ref()) {
                        pending.push(code.under(body, fields.into_iter().map(Entry::known)));
                    }
                    return Ok(());
                }
                for branch in branches.iter() {
                    if let Some(body) = &branch.body {
                        let fields: Vec<_> = branch.names.iter().map(|_| self.unknown()).collect();
                        pending.push(code.under(body, fields));
                    }
                }
            }
            // The others bind nothing.
            term => term.for_each_child(|child, _| pending.push(code.part(child))),
        }
        Ok(())
    }

    /// The constructor `value` is in this case, and its fields.
    fn constructor(&self, value: &Value) -> Result<Option<(usize, Vec<Value>)>> {
        let g = self.cx.g();
        let mut reached = Reached {
            value: force(&g, value.clone())?,
            term: None,
        };
        for split in &self.splits {
            if !matches!(reached.value, Value::Neutral(..)) {
                break;
            }
            self.put(&mut reached, split)?;
        }
        Ok(match &reached.value {
            Value::Ctor(_, c, fields) => Some((*c, fields.to_vec())),
            _ => None,
        })
    }

    fn call(&mut self, code: &Code<'t>, pending: &mut Vec<Code<'t>>) -> Result<()> {
        // The arguments of the definition itself, last first, and those
        // after a field of its result.
        let mut own: Vec<(&'t Term, Icit)> = Vec::new();
        let mut later = Vec::new();
        let mut head = code.term.strip_loc();
        loop {
            match head {
                Term::App(f, arg, icit) => {
                    own.push((arg, *icit));
                    head = f.strip_loc();
                }
                Term::Proj(_, _, of) => {
                    later.append(&mut own);
                    head = of.strip_loc();
                }
                _ => break,
            }
        }
        // Not the implicit ones, which nobody wrote: types, mostly, and an
        // ability row's are large.
        let arguments = (own.iter().rev().chain(later.iter().rev()))
            .filter(|(_, icit)| !icit.is_implicit())
            .map(|(arg, _)| code.part(arg));
        let Term::Def(id) = head else {
            // A parameter that was given a call, `reading.means way state`:
            // with that in its place, a call too.
            if let Term::Var(i) = head
                && code.env[code.env.len() - 1 - i].from.is_some()
                && !(own.is_empty() && later.is_empty())
            {
                self.calls -= 1;
                self.try_call(code)?;
            }
            pending.push(code.part(head));
            pending.extend(arguments);
            return Ok(());
        };
        let g = self.cx.g();
        if !g.def(*id).name().contains('%') {
            self.calls -= 1;
            self.try_call(code)?;
        }
        pending.extend(arguments);
        self.open(*id, code, &own)
    }

    /// Adds the body of definition `id`, called in `code` with `args` (last
    /// first), to what is to be read.
    fn open(&mut self, id: DefId, code: &Code<'t>, args: &[(&'t Term, Icit)]) -> Result<()> {
        let g = self.cx.g();
        if self.bodies == 0 || g.def(id).theorem() {
            return Ok(());
        }
        let Some(body) = body_seen(&g, id) else {
            return Ok(());
        };
        self.bodies -= 1;
        let mut body = body.strip_loc();
        let mut env = Vec::new();
        for (arg, _) in args.iter().rev() {
            let Term::Lam(_, _, inner, _) = body else {
                break;
            };
            let arg = code.part(arg);
            env.push(Entry {
                value: arg.value(self.cx)?,
                from: Some(arg),
                named: None,
            });
            body = inner.strip_loc();
        }
        self.queue.push_back(Code {
            term: body,
            env: Rc::new(env),
        });
        Ok(())
    }

    /// Keeps the call `code` for each value it computes to.
    fn try_call(&mut self, code: &Code<'t>) -> Result<()> {
        let g = self.cx.g();
        let mut reached = Reached {
            value: force(&g, code.value(self.cx)?)?,
            term: None,
        };
        for (before, split) in self.splits.iter().enumerate() {
            // Only what is stuck is ever split on.
            if !matches!(reached.value, Value::Neutral(..)) {
                break;
            }
            if split.wanted && self.found[split.index].len() < KEPT {
                let unknowns = match conv(&g, self.level(), &reached.value, &split.value)? {
                    true => Some(vec![None; self.unknowns]),
                    false => self.read_off(&reached.value, &split.value)?,
                };
                if let Some(unknowns) = unknowns
                    && let Some(term) = self.closed(code, &unknowns)?
                    && !term.subterms().any(|(t, _)| matches!(t, Term::Meta(_)))
                    && self.came_to(&term, before)?
                    && !(self.found[split.index].iter()).any(|t| same_term(t, &term))
                {
                    self.found[split.index].push(term);
                }
            }
            self.put(&mut reached, split)?;
        }
        Ok(())
    }

    /// Whether `term`, of the context, computes to the value of split `i`
    /// where that was made.
    fn came_to(&self, term: &Term, i: usize) -> Result<bool> {
        let g = self.cx.g();
        let mut reached = Reached {
            value: force(&g, eval(&g, &self.env, term)?)?,
            term: None,
        };
        for before in &self.splits[..i] {
            self.put(&mut reached, before)?;
        }
        conv(&g, self.level(), &reached.value, &self.splits[i].value)
    }

    /// What the unknown variables of `value` have to be for it to be
    /// `wanted`, by comparing the two as terms: `None` if it has none, or if
    /// they differ elsewhere.
    fn read_off(&self, value: &Value, wanted: &Value) -> Result<Option<Vec<Option<Term>>>> {
        if self.unknowns == 0 {
            return Ok(None);
        }
        let g = self.cx.g();
        let read = |v| quote_at_most(&g, self.level(), v, NODES as u64);
        let Some(pattern) = read(value)? else {
            return Ok(None);
        };
        let unknown = |t: &Term, binders: usize| matches!(t, Term::Var(i) if *i >= binders && i - binders < self.unknowns);
        if !pattern.subterms().any(|(t, binders)| unknown(t, binders)) {
            return Ok(None);
        }
        let Some(wanted) = read(wanted)? else {
            return Ok(None);
        };
        let mut known = vec![None; self.unknowns];
        let mut pending = vec![(&pattern, &wanted, 0)];
        while let Some((p, w, binders)) = pending.pop() {
            let (p, w) = (p.strip_loc(), w.strip_loc());
            // A record of one field is known once that field is.
            let (p_or_whole, record) = match p {
                Term::Proj(d, _, of)
                    if g.data(*d).ctors()[0].fields.len() == 1
                        && unknown(of.strip_loc(), binders) =>
                {
                    (of.strip_loc(), Some(*d))
                }
                _ => (p, None),
            };
            if let Term::Var(i) = p_or_whole
                && unknown(p_or_whole, binders)
            {
                // Out of the binders passed on the way, and in the context,
                // where the unknown ones aren't.
                let Some(is) = w.drop_vars(&g, 0, binders + self.unknowns)? else {
                    return Ok(None);
                };
                let is = match record {
                    Some(d) => Term::Ctor(d, 0, vec![Rc::new(is)]),
                    None => is,
                };
                match &mut known[self.unknowns - 1 - (i - binders)] {
                    Some(before) if same_term(before, &is) => {}
                    Some(_) => return Ok(None),
                    free => *free = Some(is),
                }
                continue;
            }
            let alike = match (p, w) {
                (Term::App(f, a, _), Term::App(g, b, _)) => {
                    pending.extend([(&**f, &**g, binders), (&**a, &**b, binders)]);
                    true
                }
                (Term::Proj(c, i, a), Term::Proj(d, j, b)) => {
                    pending.push((a, b, binders));
                    (c, i) == (d, j)
                }
                (Term::Lam(_, _, a, _), Term::Lam(_, _, b, _)) => {
                    pending.push((a, b, binders + 1));
                    true
                }
                (Term::Ctor(c, i, a), Term::Ctor(d, j, b)) => {
                    pending.extend(a.iter().zip(b).map(|(a, b)| (&**a, &**b, binders)));
                    (c, i, a.len()) == (d, j, b.len())
                }
                (Term::Data(c, a), Term::Data(d, b)) => {
                    pending.extend(a.iter().zip(b).map(|(a, b)| (&**a, &**b, binders)));
                    (c, a.len()) == (d, b.len())
                }
                _ => same_term(p, w),
            };
            if !alike {
                return Ok(None);
            }
        }
        Ok(Some(known))
    }

    /// `code` as a term of the context, with the code that gave each
    /// variable in its place and `unknowns` for the unknown ones. `None` if
    /// one of them isn't known, or the term is too large to show.
    fn closed(&self, code: &Code<'t>, unknowns: &[Option<Term>]) -> Result<Option<Term>> {
        let left = Cell::new(NODES);
        let term = self.close(code, unknowns, &left)?;
        Ok((left.get() > 0).then_some(term))
    }

    /// [`Search::closed`], of at most the nodes `left`; 0 once it failed.
    // Depth: each call takes a node at least of `left`, at most `NODES`.
    fn close(
        &self,
        code: &Code<'t>,
        unknowns: &[Option<Term>],
        left: &Cell<usize>,
    ) -> Result<Term> {
        let g = self.cx.g();
        let nodes = code.term.subterms().take(left.get()).count();
        left.set(left.get() - nodes);
        if left.get() == 0 {
            return Ok(Term::Refl);
        }
        code.term.map_vars_with(
            &g,
            0,
            &|ix, binders| {
                if ix < binders {
                    return Ok(Term::Var(ix));
                }
                if left.get() == 0 {
                    return Ok(Term::Refl);
                }
                let entry = &code.env[code.env.len() - 1 - (ix - binders)];
                let term = match &entry.from {
                    Some(from) => Some(self.close(from, unknowns, left)?),
                    None => match entry.named {
                        Some(l) => Some(Term::Var(self.cx.level() - 1 - l)),
                        None => self.read(&entry.value, unknowns, left)?,
                    },
                };
                match term {
                    Some(term) => term.shift(&g, binders, 0),
                    None => {
                        left.set(0);
                        Ok(Term::Refl)
                    }
                }
            },
            &|ix, _| ix,
        )
    }

    /// A value no code gave, as a term of the context.
    fn read(
        &self,
        value: &Value,
        unknowns: &[Option<Term>],
        left: &Cell<usize>,
    ) -> Result<Option<Term>> {
        if let Value::Neutral(Head::Var(l, ..), spine) = value
            && spine.is_empty()
            && let Some(unknown) = l.checked_sub(self.cx.level())
        {
            return Ok(unknowns[unknown].clone());
        }
        let g = self.cx.g();
        let term = quote_as_written_shown(&g, self.level(), value)?;
        let nodes = term.subterms().take(left.get()).count();
        left.set(left.get() - nodes);
        term.drop_vars(&g, 0, self.unknowns)
    }
}

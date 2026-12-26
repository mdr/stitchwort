//! Changes of a program that mean nothing to what it copies.

use std::ops::Range;

use super::{Def, Fun, Nat, Node, Pair, Part, Program, Rng, node};

/// A change that means nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Change {
    /// `f` has one more parameter, a `Nat` nothing reads: before the others,
    /// after them or between.
    Parameter,
    /// Definitions that aren't recursive start with `let u := 3`.
    TopLet,
    /// Every variable has another name.
    Names,
    /// A pair and the pattern that takes it apart at once are both swapped.
    Swap,
    /// Some expressions `e` are `(let u := 3; e)`.
    InnerLet,
    /// A call of a definition is its body, with `let`s of its parameters.
    InPlace,
}

impl Change {
    pub const ALL: [Change; 6] = [
        Change::Parameter,
        Change::TopLet,
        Change::Names,
        Change::Swap,
        Change::InnerLet,
        Change::InPlace,
    ];

    /// Whether the time must stay exactly as it was. `crates/elab/src/time.rs`
    /// has a variable and a literal cost nothing, a `let` only its value's
    /// time, and a call the same whatever it is given, so an unread number
    /// costs 0 however it is bound. The others may hide from the analysis
    /// what an expression builds, or take a call's step away.
    pub fn exact(self) -> bool {
        !matches!(self, Change::InnerLet | Change::InPlace)
    }
}

/// The parameters written in a definition's header: the name and the type of
/// each, and where it stands, brackets included.
fn parameters(header: &str) -> Vec<(String, String, Range<usize>)> {
    let mut found = Vec::new();
    let mut at = header.find(" (").map_or(header.len(), |n| n + 1);
    while header[at..].starts_with('(') {
        let mut depth = 0;
        let Some(end) = header[at..].char_indices().find_map(|(i, c)| {
            match c {
                '(' => depth += 1,
                ')' => depth -= 1,
                _ => {}
            }
            (depth == 0).then_some(at + i + 1)
        }) else {
            break;
        };
        let Some((name, ty)) = header[at + 1..end - 1].split_once(": ") else {
            break;
        };
        found.push((name.to_string(), ty.to_string(), at..end));
        if !header[end..].starts_with(' ') {
            break;
        }
        at = end + 1;
    }
    found
}

/// A definition's header and its body, for one that is a header and an
/// expression, and has no type parameter, default or ability.
fn plain(def: &Def) -> Option<(&str, &Node)> {
    match def.body.parts.as_slice() {
        [Part::Text(header), Part::Sub(body)]
            if header.starts_with("def ")
                && header.ends_with(":=\n  ")
                && !header.contains('[')
                && !header.contains("decreasing")
                && !header.contains("{Fail}")
                && !header.contains(":= 1") =>
        {
            Some((header, body))
        }
        _ => None,
    }
}

impl Node {
    /// Calls `change` on the node and all below it.
    fn each(&mut self, change: &mut impl FnMut(&mut Node)) {
        change(self);
        for part in &mut self.parts {
            if let Part::Sub(n) = part {
                n.each(change);
            }
        }
    }

    fn with_let(&self) -> Node {
        node(self.ty.clone(), "(let u0 := 3; @)", vec![self.clone()])
    }

    /// `match (a, b) with | (x, y) => e` as `match (b, a) with | (y, x) => e`,
    /// where `a` or `b` does nothing, so that the order they are worked out
    /// in, which says who reads an array last, can't matter.
    fn swapped(&self) -> Option<Node> {
        let [open, Part::Sub(on), Part::Text(arm), body, close] = self.parts.as_slice() else {
            return None;
        };
        let [_, Part::Sub(a), Part::Text(comma), Part::Sub(b), _] = on.parts.as_slice() else {
            return None;
        };
        let Pair(left, right) = &on.ty else {
            return None;
        };
        let names = arm.strip_prefix(" with | (")?.strip_suffix(") => ")?;
        let (x, y) = names.split_once(", ")?;
        let idle = |n: &Node| n.size() == 1;
        if comma != ", " || x == y || !(idle(a) || idle(b)) {
            return None;
        }
        let ty = Pair(right.clone(), left.clone());
        let on = node(ty, "(@, @)", vec![b.clone(), a.clone()]);
        Some(Node {
            ty: self.ty.clone(),
            parts: vec![
                open.clone(),
                Part::Sub(on),
                Part::Text(format!(" with | ({y}, {x}) => ")),
                body.clone(),
                close.clone(),
            ],
            named: self.named,
        })
    }

    /// A call of one of `defs` with all its arguments, as its body.
    fn in_place(&self, defs: &[Def]) -> Option<Node> {
        let Some(Part::Text(start)) = self.parts.first() else {
            return None;
        };
        let name = start.strip_prefix('(')?.strip_suffix(' ')?;
        let def = defs.iter().find(|d| d.name == name)?;
        let (header, body) = plain(def)?;
        let params = parameters(header);
        let args: Vec<Node> = self.subs().cloned().collect();
        let only_spaces = (self.parts[1..self.parts.len() - 1].iter())
            .all(|p| !matches!(p, Part::Text(t) if t != " "));
        if !only_spaces || args.len() != params.len() || matches!(body.ty, Fun(..)) {
            return None;
        }
        let mut format = "(".to_string();
        for (name, ty, _) in &params {
            format.push_str(&format!("let {name}: {ty} := @; "));
        }
        format.push_str("@)");
        let mut subs = args;
        subs.push(body.clone());
        Some(node(self.ty.clone(), &format, subs))
    }
}

/// `text` with every numbered variable's name another: `x12` is `x12z`.
fn other_names(text: &str) -> String {
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    let mut out = String::new();
    let mut rest = text;
    while let Some(start) = rest.find(word) {
        let end = rest[start..]
            .find(|c| !word(c))
            .map_or(rest.len(), |n| start + n);
        out.push_str(&rest[..end]);
        let mut letters = rest[start..end].chars();
        let first = letters.next().is_some_and(|c| c.is_ascii_lowercase());
        let digits = letters.as_str();
        if first && !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit()) {
            out.push('z');
        }
        rest = &rest[end..];
    }
    out + rest
}

impl Program {
    /// The program changed so, if it can be. `seed` says where.
    pub fn changed(&self, change: Change, seed: u64) -> Option<Program> {
        let mut rng = Rng(seed | 1);
        let mut p = self.clone();
        let last = p.defs.len() - 1;
        let mut done = false;
        match change {
            Change::Parameter => {
                let Some(Part::Text(header)) = p.defs[last].body.parts.first_mut() else {
                    return None;
                };
                let params = parameters(header);
                let at = rng.below(params.len() + 1);
                match params.get(at) {
                    Some((_, _, range)) => header.insert_str(range.start, "(u0: Nat) "),
                    None => header.insert_str(params.last()?.2.end, " (u0: Nat)"),
                }
                p.args.insert(at, "3".into());
                done = true;
            }
            Change::TopLet => {
                for def in &mut p.defs {
                    if plain(def).is_none() {
                        continue;
                    }
                    if let Some(Part::Sub(body)) = def.body.parts.last_mut()
                        && !matches!(body.ty, Fun(..))
                    {
                        *body = body.with_let();
                        done = true;
                    }
                }
            }
            Change::Names => {
                for def in &mut p.defs {
                    def.body.each(&mut |n| {
                        for part in &mut n.parts {
                            if let Part::Text(t) = part {
                                *t = other_names(t);
                            }
                        }
                    });
                }
                done = true;
            }
            Change::Swap => {
                for def in &mut p.defs {
                    def.body.each(&mut |n| {
                        if let Some(swapped) = n.swapped() {
                            *n = swapped;
                            done = true;
                        }
                    });
                }
            }
            Change::InnerLet => {
                let mut count = 0;
                p.defs[last].body.each(&mut |_| count += 1);
                let places: Vec<usize> = (0..6).map(|_| 1 + rng.below(count)).collect();
                let mut at = 0;
                p.defs[last].body.each(&mut |n| {
                    let here = places.contains(&at);
                    at += 1;
                    // Not a `let`'s own body again, which `each` goes on to.
                    if here && !matches!(n.ty, Fun(..) | Nat) && n.size() > 1 {
                        *n = n.with_let();
                        done = true;
                    }
                });
            }
            Change::InPlace => {
                let defs = self.defs.clone();
                // One, in the last definition that has one, so that a body
                // in place isn't searched for more.
                for def in p.defs.iter_mut().rev() {
                    def.body.each(&mut |n| {
                        if !done && let Some(body) = n.in_place(&defs) {
                            *n = body;
                            done = true;
                        }
                    });
                }
            }
        }
        done.then_some(p)
    }
}

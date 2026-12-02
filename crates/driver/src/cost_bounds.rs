//! The time bounds proved about a function, as hover and `stitchwort doc`
//! show them: a theorem `f.time ∈ O(n * n) where n := xs.length` (std/Cost,
//! D3876) is one line on `f`, "time O(n * n), n = xs.length, proved".
//!
//! A bound is recognised by its statement as the elaborator builds it
//! (`crates/elab/src/cost.rs`): implicit parameters, then `Cost.O` applied
//! to a bound and a function of the same arguments, the function a call of
//! a time function, and the bound the sizes' `let`s around its expression.
//! With several arguments, both functions first bind each argument by a
//! `let` of a projection.

use std::collections::BTreeMap;

use stitchwort_core::{Ev, Icit, Name, Term};

/// The path of std's `O`.
const COST_O: &str = "Std.Cost.O";

/// Every time bound the session has proved, by the full path of the
/// function bounded, each as its line, in declaration order.
pub fn time_bounds(g: &Ev) -> BTreeMap<String, Vec<String>> {
    let mut out: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for def in g.env.defs() {
        if !def.theorem() || def.path().contains('%') {
            continue;
        }
        if let Some((owner, line)) = bound_line(g, def.ty()) {
            out.entry(owner).or_default().push(line);
        }
    }
    out
}

/// The function a time bound's statement `ty` is about, and its line:
/// `None` if `ty` isn't one.
pub fn bound_line(g: &Ev, ty: &Term) -> Option<(String, String)> {
    let mut names: Vec<Name> = Vec::new();
    let mut t = ty.strip_loc();
    while let Term::Pi(x, Icit::Implicit, _, cod, _) = t {
        names.push(x.clone());
        t = cod.strip_loc();
    }
    let (head, args) = spine(t);
    let Term::Def(o) = head else { return None };
    if &**g.def(*o).path() != COST_O || args.len() != 3 {
        return None;
    }
    let (Term::Lam(x, _, bound, _), Term::Lam(_, _, call, _)) =
        (args[1].strip_loc(), args[2].strip_loc())
    else {
        return None;
    };
    // The function: a time function, after the arguments' `let`s.
    let mut call = call.strip_loc();
    while let Term::Let(_, _, _, body, _, _) = call {
        call = body.strip_loc();
    }
    let Term::Def(time) = spine(call).0 else {
        return None;
    };
    let owner = g.def(*time).path().strip_suffix(".time")?.to_string();
    // The bound: the arguments' `let`s (named, not shown), then the sizes'.
    names.push(x.clone());
    let mut sizes = Vec::new();
    let mut bound = bound.strip_loc();
    while let Term::Let(n, _, value, body, _, _) = bound {
        if !is_projection(value) {
            sizes.push(format!(
                "{n} = {}",
                stitchwort_core::pretty::term(g, &names, value)
            ));
        }
        names.push(n.clone());
        bound = body.strip_loc();
    }
    let shown = stitchwort_core::pretty::term(g, &names, bound);
    let mut line = format!("time O({shown})");
    for size in sizes {
        line.push_str(&format!(", {size}"));
    }
    line.push_str(", proved");
    Some((owner, line))
}

/// Whether `value` takes a component of the arguments' pair: an
/// argument's own `let`.
fn is_projection(value: &Term) -> bool {
    match value.strip_loc() {
        Term::Proj(_, _, inner) => is_projection(inner),
        Term::Var(_) => true,
        _ => false,
    }
}

fn spine(term: &Term) -> (&Term, Vec<&Term>) {
    let mut args = Vec::new();
    let mut head = term;
    loop {
        match head {
            Term::Loc(_, t) | Term::Ann(t, _) => head = t,
            Term::App(f, a, _) => {
                args.push(&**a);
                head = f;
            }
            _ => break,
        }
    }
    args.reverse();
    (head, args)
}

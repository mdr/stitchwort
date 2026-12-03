//! The time bounds proved about a function, as hover and `stitchwort doc`
//! show them: a theorem `f.time ∈ O(n * n) where n := xs.length` (std/Cost,
//! D3876) is one line on `f`, "time O(n * n), n = xs.length, proved".
//!
//! A bound is recognised by its statement as the elaborator builds it
//! (`crates/elab/src/cost.rs`): implicit parameters, then `Cost.O` applied
//! to a bound and a function of the same arguments, the function a call of
//! a time function, and the bound the sizes' `let`s around its expression.
//! With several arguments, both functions first bind each argument by a
//! `let` of a projection. A cost, `where compare costs ≤ c`, is two
//! parameters of the statement, the cost function and the proof that it is
//! at most `c`; the line says "when compare costs ≤ c".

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
        if let Some((owner, mut line)) = bound_line(g, def.ty()) {
            if def.body().is_some_and(|body| has_open_goal(g, body)) {
                line = line.replace(", proved", ", not yet proved (a `?`)");
            }
            out.entry(owner).or_default().push(line);
        }
    }
    out
}

/// The function a time bound's statement `ty` is about, and its line:
/// `None` if `ty` isn't one.
pub fn bound_line(g: &Ev, ty: &Term) -> Option<(String, String)> {
    // The theorem's own parameters: implicit ones from the time function,
    // and any the statement takes (`∀ (k: Nat)` for a cost `x => k`).
    let mut names: Vec<Name> = Vec::new();
    let mut costs = Vec::new();
    let mut t = ty.strip_loc();
    while let Term::Pi(x, _, dom, cod, _) = t {
        if let Some(cost) = cost_line(g, &names, dom) {
            costs.push(cost);
        }
        names.push(x.clone());
        t = cod.strip_loc();
    }
    let (head, args) = spine(t);
    let Term::Def(o) = head else { return None };
    if &**g.def(*o).path() != COST_O || args.len() != 3 {
        return None;
    }
    let (Term::Lam(x, _, bound, _), Term::Lam(y, _, call, _)) =
        (args[1].strip_loc(), args[2].strip_loc())
    else {
        return None;
    };
    // The function: a time function, after the arguments' `let`s.
    let mut call_names = names.clone();
    call_names.push(y.clone());
    let mut call = call.strip_loc();
    while let Term::Let(n, _, _, body, _, _) = call {
        call_names.push(n.clone());
        call = body.strip_loc();
    }
    let (time_head, time_args) = spine_icit(call);
    let Term::Def(time) = time_head else {
        return None;
    };
    let owner = g.def(*time).path().strip_suffix(".time")?.to_string();
    // A `where` entry named like a parameter fixes it: the call has its
    // value there, not one of the bound's arguments.
    let mut fixed = Vec::new();
    let mut param_ty = g.def(*time).ty().strip_loc();
    for (arg, icit) in time_args {
        let Term::Pi(p, _, _, cod, _) = param_ty else {
            break;
        };
        if icit == Icit::Explicit && !matches!(arg.strip_loc(), Term::Var(_)) {
            fixed.push(format!(
                "{p} = {}",
                stitchwort_core::pretty::term(g, &call_names, arg)
            ));
        }
        param_ty = cod.strip_loc();
    }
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
    if !fixed.is_empty() {
        line.push_str(&format!(", with {}", fixed.join(", ")));
    }
    if !costs.is_empty() {
        line.push_str(&format!(", when {}", costs.join(", ")));
    }
    line.push_str(", proved");
    Some((owner, line))
}

/// `compare costs ≤ c`, if `hypothesis` is a cost's: `∀ a b => compareTime
/// a b ≤ c`, with `compareTime` the parameter bound just before it (the
/// last of `names`) applied to exactly the hypothesis's own variables.
fn cost_line(g: &Ev, names: &[Name], hypothesis: &Term) -> Option<String> {
    let of = names.last()?.strip_suffix("Time")?;
    let mut inner = names.to_vec();
    let mut t = hypothesis.strip_loc();
    while let Term::Pi(x, _, _, cod, _) = t {
        inner.push(x.clone());
        t = cod.strip_loc();
    }
    let n = inner.len() - names.len();
    let (head, args) = spine(t);
    let Term::Def(le) = head else { return None };
    if g.env
        .registry()
        .def(stitchwort_core::registry::Builtin::LessEq)
        != Some(*le)
        || args.len() != 2
    {
        return None;
    }
    let (cost, cost_args) = spine(args[0]);
    let applied = matches!(cost.strip_loc(), Term::Var(i) if *i == n)
        && cost_args.len() == n
        && (cost_args.iter().enumerate())
            .all(|(j, arg)| matches!(arg.strip_loc(), Term::Var(i) if *i == n - 1 - j));
    applied.then(|| {
        format!(
            "{of} costs ≤ {}",
            stitchwort_core::pretty::term(g, &inner, args[1])
        )
    })
}

/// Whether the proof `body` names a `?` itself. One relying on another
/// theorem's `?` still reads as proved here; `stitchwort audit` finds it.
fn has_open_goal(g: &Ev, body: &Term) -> bool {
    let mut open = false;
    let _ = body.rewrite_up(g, &mut |t| {
        if let Term::Def(id) = t
            && g.def(*id).is_open_goal()
        {
            open = true;
        }
        Ok(None)
    });
    open
}

/// Whether `value` takes a component of the arguments' pair: an
/// argument's own `let`.
fn is_projection(value: &Term) -> bool {
    let mut t = value.strip_loc();
    while let Term::Proj(_, _, inner) = t {
        t = inner.strip_loc();
    }
    matches!(t, Term::Var(_))
}

fn spine_icit(term: &Term) -> (&Term, Vec<(&Term, Icit)>) {
    let mut args = Vec::new();
    let mut head = term;
    loop {
        match head {
            Term::Loc(_, t) | Term::Ann(t, _) => head = t,
            Term::App(f, a, icit) => {
                args.push((&**a, *icit));
                head = f;
            }
            _ => break,
        }
    }
    args.reverse();
    (head, args)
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

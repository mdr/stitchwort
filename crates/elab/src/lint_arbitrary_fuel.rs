//! `L-ARBITRARY-FUEL`: a parameter used as fuel, which every call from the
//! namespace gives a number literal, and whose running out is an ordinary
//! answer (docs/proposals/fuel.md §4.3).
//!
//! A fuel is a `Nat` parameter the function matches as `Zero` or `Succ p`
//! and only passes on as `p`, in the same place, to itself, where some arm
//! that counts down can stop before the fuel is spent (an `if`, a `match` or
//! a guard): without one the number is how many times the work is done, as
//! in "every path of 9 steps", not a cap. The hint says
//! that a guessed cap with a silent fallback is a partial function in
//! disguise; what to do instead is the proposal's §4.1: a `decreasing`
//! measure, a fuel computed from the input, or an explicit give-up in the
//! result type. It has no fix, since each of those needs the author.
//!
//! A `Zero` arm that performs an action (`Net.close socket`) isn't a
//! fallback: the last turn does what is left to do, and the number is how
//! many turns the caller asked for. So the hint is quiet where the arm names
//! an operation, or a definition whose row has an ability, other than
//! `Fail`'s: failing is giving up. A dot call in the arm isn't looked up.
//!
//! It reads the namespace's declarations, not the checker's record: the
//! calls are those written in the namespace's own files, found by name,
//! and anything it can't read as a call with a literal in the fuel's place
//! (a partial application, a dot call, a named argument, a computed
//! argument, the function passed as a value) means the fuel may be
//! computed, so the hint stays quiet. Calls in theorems and tests don't
//! count either way: they state or check what the function does. A call
//! from another namespace isn't seen.

use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::{Alt, Attribute, Decl, Expr, Name, Pattern};

use crate::check::Ctx;
use crate::lint::{ALLOW_UNUSED, ARBITRARY_FUEL, by_name};
use crate::lint_unused_ability::declared_row;
use crate::project::SourceUnit;
use crate::proof_chain::sub_expressions;
use crate::{Elaborator, Global};

/// A definition used as a fuel, where the fuel is.
struct Fuel<'a> {
    /// Which argument the fuel is.
    position: usize,
    /// The arms that run when it is `Zero`.
    zero: Vec<&'a Expr>,
}

impl Elaborator {
    /// The `L-ARBITRARY-FUEL` hints of a module's files, once everything in
    /// them has been checked.
    pub(crate) fn arbitrary_fuel(&mut self, files: &[SourceUnit]) -> Vec<Diagnostic> {
        if !self.lints_on() {
            return Vec::new();
        }
        let decls: Vec<&Decl> = files.iter().flat_map(|f| &f.module.decls).collect();
        // The equations of each name, and the names that aren't programs.
        let mut equations: HashMap<&str, Vec<&Decl>> = HashMap::default();
        let mut proofs: HashSet<&str> = HashSet::default();
        let mut constants: HashMap<&str, ()> = HashMap::default();
        for decl in &decls {
            match decl {
                Decl::Signature { name, theorem, .. } if *theorem => {
                    proofs.insert(&name.text);
                }
                Decl::Equation { name, .. } => equations.entry(&name.text).or_default().push(decl),
                _ => {}
            }
        }
        // A constant whose body is a number: `def steps: Nat := 1000`.
        for (name, eqs) in &equations {
            if let [
                Decl::Equation {
                    patterns,
                    guard: None,
                    rhs: Some(Expr::Num(..)),
                    ..
                },
            ] = eqs.as_slice()
                && patterns.is_empty()
            {
                constants.insert(name, ());
            }
        }
        let mut found = Vec::new();
        let in_files = (files.iter().enumerate())
            .flat_map(|(file, unit)| unit.module.decls.iter().map(move |decl| (file, decl)));
        for (file, decl) in in_files {
            let Decl::Signature {
                name,
                theorem: false,
                instance: false,
                synonym: false,
                decreasing: None,
                syntax_error: None,
                attrs,
                ..
            } = decl
            else {
                continue;
            };
            let allowed = allows(attrs);
            let eqs = equations.get(name.text.as_str()).map_or(&[][..], |v| v);
            let hit = fuel_of(&name.text, eqs)
                .filter(|fuel| fuel.zero.iter().all(|z| !gives_up(z)))
                .and_then(|fuel| {
                    let calls =
                        outside_calls(&name.text, fuel.position, &decls, &proofs, &constants);
                    calls.then_some(fuel)
                })
                .filter(|fuel| !self.performs_in(file, &fuel.zero));
            match (hit, allowed) {
                (Some(_), None) => found.push(
                    Diagnostic::hint(
                        ARBITRARY_FUEL,
                        format!(
                            "`{}` takes a fuel that every call gives as a number",
                            name.text
                        ),
                    )
                    .with_label(
                        name.span,
                        "running out of fuel gives an ordinary answer here",
                    )
                    .with_note(
                        "a guessed cap with a silent fallback is a partial function in disguise: \
                         use `decreasing` with a measure, compute the fuel from the input, or \
                         make running out a failure or `None`; or, where the fuel is proved \
                         enough, `@[allow \"arbitrary-fuel\"] -- why`",
                    ),
                ),
                (None, Some((span, text))) => found.push(
                    Diagnostic::hint(
                        ALLOW_UNUSED,
                        format!("`{text}` doesn't fire here, so this allows nothing"),
                    )
                    .with_label(span, format!("`{text}` finds nothing in this declaration"))
                    .with_note("remove the attribute"),
                ),
                _ => {}
            }
        }
        found
    }

    /// Whether one of `arms`, written in file `file` of the module, names an
    /// operation or a definition that performs an ability other than `Fail`.
    fn performs_in(&mut self, file: usize, arms: &[&Expr]) -> bool {
        // What a name means depends on the imports of the file it is in.
        let saved = self.unit.module.file.replace(file);
        let found = names_in(arms).any(|name| self.performs_beyond_fail(name));
        self.unit.module.file = saved;
        found
    }

    fn performs_beyond_fail(&self, name: &Name) -> bool {
        let fail = format!("{}.Fail", crate::scope::STD);
        let acts = |ability: usize| self.tables.abilities[ability].order.path != fail;
        match self.named(&name.text) {
            Some((Global::Op(ability, _), _)) => acts(*ability),
            Some((Global::Def(id), _)) => declared_row(&Ctx::new(self, name.span), *id)
                .is_some_and(|row| row.labels.iter().any(|label| acts(label.ability))),
            _ => false,
        }
    }
}

/// Every name written as a variable in `exprs`.
fn names_in<'a>(exprs: &[&'a Expr]) -> impl Iterator<Item = &'a Name> + use<'a> {
    let mut stack = exprs.to_vec();
    std::iter::from_fn(move || {
        loop {
            let e = stack.pop()?;
            sub_expressions(e, &mut stack);
            if let Expr::Var(name) = e {
                return Some(name);
            }
        }
    })
}

/// The span and name of an `@[allow "arbitrary-fuel"]` among `attrs`.
fn allows(attrs: &[Attribute]) -> Option<(stitchwort_syntax::Span, String)> {
    (attrs.iter())
        .filter(|a| a.name.text == "allow")
        .find_map(|a| {
            let (text, _) = a.arg.as_ref()?;
            by_name(text)
                .is_some_and(|l| l.code == ARBITRARY_FUEL)
                .then(|| (a.span, text.clone()))
        })
}

/// Whether `written` is a way of writing `full` from inside its namespace:
/// the whole name, or its last parts.
fn names(written: &str, full: &str) -> bool {
    written == full || full.strip_suffix(written).is_some_and(|p| p.ends_with('.'))
}

/// The last part of a dotted name.
fn last(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// The fuel of definition `name`, if it has one that it only counts down.
fn fuel_of<'a>(name: &str, eqs: &[&'a Decl]) -> Option<Fuel<'a>> {
    let rows: Vec<(
        &[Pattern],
        Option<&Expr>,
        &Option<stitchwort_syntax::ast::Guard>,
    )> = eqs
        .iter()
        .filter_map(|d| match d {
            Decl::Equation {
                patterns,
                rhs,
                guard,
                ..
            } => Some((patterns.as_slice(), rhs.as_ref(), guard)),
            _ => None,
        })
        .collect();
    let arity = rows.first()?.0.len();
    if rows.iter().any(|r| r.0.len() != arity) {
        return None;
    }
    // Arms: `| Zero, k => … | Succ fuel, k => …`.
    'position: for position in 0..arity {
        let mut zero = Vec::new();
        let mut counted = false;
        let mut gated = false;
        for (patterns, rhs, guard) in &rows {
            match count_pattern(&patterns[position]) {
                Count::Zero => {
                    zero.extend(rhs.iter().copied().chain(guard.iter().map(|g| &g.cond)))
                }
                Count::Succ(Some(pred)) => {
                    let mut exprs: Vec<&Expr> = rhs.iter().copied().collect();
                    exprs.extend(guard.iter().map(|g| &g.cond));
                    if !only_predecessor(&exprs, pred, name, position) {
                        continue 'position;
                    }
                    counted = true;
                    gated |= guard.is_some() || has_branch(&exprs);
                }
                _ => continue 'position,
            }
        }
        if counted && gated && !zero.is_empty() {
            return Some(Fuel { position, zero });
        }
    }
    // A body that matches the parameter: `def f (fuel: Nat) (k: Nat) := match fuel with …`.
    let [(patterns, Some(rhs), None)] = rows.as_slice() else {
        return None;
    };
    for (position, pattern) in patterns.iter().enumerate() {
        let Pattern::Var(param) = pattern else {
            continue;
        };
        let Expr::Match {
            scrutinees, alts, ..
        } = rhs
        else {
            continue;
        };
        let Some(at) = scrutinees
            .iter()
            .position(|s| matches!(&s.expr, Expr::Var(v) if v.text == param.text))
        else {
            continue;
        };
        if occurrences(rhs, &param.text) != 1 {
            continue;
        }
        if let Some(zero) = match_arms(alts, at, name, position) {
            return Some(Fuel { position, zero });
        }
    }
    None
}

/// The `Zero` arms of `alts`, when each alternative's pattern at `at` counts
/// the fuel down and passes its predecessor on only at `position`.
fn match_arms<'a>(
    alts: &'a [Alt],
    at: usize,
    name: &str,
    position: usize,
) -> Option<Vec<&'a Expr>> {
    let mut zero = Vec::new();
    let mut counted = false;
    let mut gated = false;
    for alt in alts {
        let exprs: Vec<&Expr> = (alt.body.iter())
            .chain(alt.guard.iter().map(|g| &g.cond))
            .collect();
        match count_pattern(alt.patterns.get(at)?) {
            Count::Zero => zero.extend(exprs),
            Count::Succ(Some(pred)) => {
                if !only_predecessor(&exprs, pred, name, position) {
                    return None;
                }
                counted = true;
                gated |= alt.guard.is_some() || has_branch(&exprs);
            }
            _ => return None,
        }
    }
    (counted && gated && !zero.is_empty()).then_some(zero)
}

/// Whether `exprs` choose between ways to go on (`if` or `match`): a
/// function that recurses on every path just does its work that many times,
/// so its number is what it computes, not a cap on a search.
fn has_branch(exprs: &[&Expr]) -> bool {
    let mut stack: Vec<&Expr> = exprs.to_vec();
    let mut children = Vec::new();
    while let Some(e) = stack.pop() {
        if matches!(
            e,
            Expr::If { .. } | Expr::IfLine { .. } | Expr::Match { .. }
        ) {
            return true;
        }
        children.clear();
        sub_expressions(e, &mut children);
        stack.extend(children.iter().copied());
    }
    false
}

enum Count<'a> {
    Zero,
    Succ(Option<&'a str>),
    Other,
}

/// How a pattern on a number counts: `Zero`, `0`, `Succ p`.
fn count_pattern(pattern: &Pattern) -> Count<'_> {
    match pattern {
        Pattern::Num(n, _) if n.bits() == 0 => Count::Zero,
        Pattern::Ctor(name, args, _) if last(&name.text) == "Zero" && args.is_empty() => {
            Count::Zero
        }
        Pattern::Ctor(name, args, _) if last(&name.text) == "Succ" => match args.as_slice() {
            [Pattern::Var(v)] => Count::Succ(Some(&v.text)),
            _ => Count::Other,
        },
        _ => Count::Other,
    }
}

/// How many times `name` is written as a variable in `expr`.
fn occurrences(expr: &Expr, name: &str) -> usize {
    let mut count = 0;
    let mut stack = vec![expr];
    let mut children = Vec::new();
    while let Some(e) = stack.pop() {
        if matches!(e, Expr::Var(v) if v.text == name) {
            count += 1;
        }
        children.clear();
        sub_expressions(e, &mut children);
        stack.extend(children.iter().copied());
    }
    count
}

/// The head and arguments of a call written as an application, with the
/// nodes it is made of.
fn spine<'a>(expr: &'a Expr, nodes: &mut Vec<*const Expr>) -> (&'a Expr, Vec<&'a Expr>) {
    let mut args = Vec::new();
    let mut head = expr;
    while let Expr::App(f, a) = head {
        nodes.push(head as *const Expr);
        args.push(&**a);
        head = f;
    }
    nodes.push(head as *const Expr);
    args.reverse();
    (head, args)
}

/// Whether `pred` is, everywhere in `exprs`, the argument at `position` of a
/// call of `name`, and there is such a call.
fn only_predecessor(exprs: &[&Expr], pred: &str, name: &str, position: usize) -> bool {
    let mut ok: HashSet<*const Expr> = HashSet::default();
    let mut all = 0;
    let mut stack: Vec<&Expr> = exprs.to_vec();
    let mut children = Vec::new();
    while let Some(e) = stack.pop() {
        if matches!(e, Expr::Var(v) if v.text == pred) {
            all += 1;
        }
        if let Expr::App(..) = e {
            let (head, args) = spine(e, &mut Vec::new());
            if matches!(head, Expr::Var(h) if names(&h.text, name))
                && let Some(arg @ Expr::Var(v)) = args.get(position).copied()
                && v.text == pred
            {
                ok.insert(arg as *const Expr);
            }
        }
        children.clear();
        sub_expressions(e, &mut children);
        stack.extend(children.iter().copied());
    }
    all > 0 && all == ok.len()
}

/// Whether an arm that runs out of fuel gives up: it fails, or is `None` or
/// an `Err`.
fn gives_up(expr: &Expr) -> bool {
    let mut stack = vec![expr];
    let mut children = Vec::new();
    while let Some(e) = stack.pop() {
        if let Expr::Var(v) = e
            && matches!(last(&v.text), "None" | "Err" | "fail")
        {
            return true;
        }
        children.clear();
        sub_expressions(e, &mut children);
        stack.extend(children.iter().copied());
    }
    false
}

/// Whether the programs among `decls` call `name` from outside it at least
/// once, and always with a literal in `position`.
fn outside_calls(
    name: &str,
    position: usize,
    decls: &[&Decl],
    proofs: &HashSet<&str>,
    constants: &HashMap<&str, ()>,
) -> bool {
    let literal = |e: &Expr| match e {
        Expr::Num(..) => true,
        Expr::Var(v) => constants.keys().any(|c| names(&v.text, c)),
        _ => false,
    };
    let mut literal_calls = 0;
    for decl in decls {
        let (owner, mut stack): (&str, Vec<&Expr>) = match decl {
            Decl::Equation {
                name: owner,
                guard,
                rhs,
                ..
            } => (
                &owner.text,
                guard.iter().map(|g| &g.cond).chain(rhs.iter()).collect(),
            ),
            Decl::Signature {
                name: owner,
                defaults,
                ..
            } => (&owner.text, defaults.iter().flatten().collect()),
            _ => continue,
        };
        if owner == name || proofs.contains(owner) {
            continue;
        }
        let mut handled: HashSet<*const Expr> = HashSet::default();
        let mut children = Vec::new();
        while let Some(e) = stack.pop() {
            let key = e as *const Expr;
            match e {
                Expr::App(..) if !handled.contains(&key) => {
                    let mut nodes = Vec::new();
                    let (head, args) = spine(e, &mut nodes);
                    if matches!(head, Expr::Var(h) if names(&h.text, name)) {
                        handled.extend(nodes);
                        match args.get(position) {
                            Some(arg) if literal(arg) => literal_calls += 1,
                            _ => return false,
                        }
                    }
                }
                Expr::Pipe(piped, call) => {
                    let mut nodes = Vec::new();
                    let (head, args) = spine(call, &mut nodes);
                    if matches!(head, Expr::Var(h) if names(&h.text, name)) {
                        handled.extend(nodes);
                        let arg = args.get(position).copied();
                        let arg = arg.or((args.len() == position).then_some(&**piped));
                        match arg {
                            Some(arg) if literal(arg) => literal_calls += 1,
                            _ => return false,
                        }
                    }
                }
                Expr::Var(v) if names(&v.text, name) && !handled.contains(&key) => return false,
                Expr::Field(_, field, _) if field.text == last(name) => return false,
                _ => {}
            }
            children.clear();
            sub_expressions(e, &mut children);
            stack.extend(children.iter().copied());
        }
    }
    literal_calls > 0
}

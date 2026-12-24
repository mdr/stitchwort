//! Words for the user: notes on facts that read as nothing, the way a goal and its facts are shown, and the failure message.

use super::*;

/// Whether `term` mentions a metavariable.
pub(super) fn has_meta(term: &Term) -> bool {
    term.subterms().any(|(t, _)| matches!(t, Term::Meta(_)))
}

/// Whether `a` and `b` apply the same head to as many arguments, and take
/// the same fields of that.
pub(super) fn same_shape(a: &Term, b: &Term) -> bool {
    // Fields of calls (`(f x).i`) by the call's shape and the same fields.
    let (a, fields_a) = peel_fields(a);
    let (b, fields_b) = peel_fields(b);
    let ((head_a, args_a), (head_b, args_b)) = (a.spine(), b.spine());
    fields_a == fields_b && args_a.len() == args_b.len() && crate::matching::same(head_a, head_b)
}

/// `term` without the projections outside it, and those, outermost first.
pub(super) fn peel_fields(mut term: &Term) -> (&Term, Vec<(DataId, usize)>) {
    let mut fields = Vec::new();
    while let Term::Proj(d, i, inner) = term.strip_loc() {
        fields.push((*d, *i));
        term = inner;
    }
    (term, fields)
}

/// Two terms that apply the same head to the same arguments but one, and
/// that one pair.
pub(super) fn one_argument_apart<'a>(a: &'a Term, b: &'a Term) -> Option<(&'a Term, &'a Term)> {
    let (head_a, args_a) = a.spine();
    let (head_b, args_b) = b.spine();
    if args_a.len() != args_b.len() || !crate::matching::same(head_a, head_b) {
        return None;
    }
    let mut differing = None;
    for (x, y) in args_a.iter().zip(&args_b) {
        if crate::matching::same(x, y) {
            continue;
        }
        if differing.is_some() {
            return None;
        }
        differing = Some((*x, *y));
    }
    differing
}

/// The innermost pair of arguments in which `a` and `b` differ, descending
/// through a differing argument that is itself the same call but for one
/// argument.
pub(super) fn innermost_difference<'a>(mut a: &'a Term, mut b: &'a Term) -> (&'a Term, &'a Term) {
    while let Some((x, y)) = one_argument_apart(a, b) {
        a = x;
        b = y;
    }
    (a, b)
}

/// The scrutinee of an enclosing `match` that is written in one of `a` and
/// `b` and not in the other: the `match` replaced it in the other (in the
/// goal and in the hypotheses it mentioned), while a fact stated inside the
/// `match` still says it.
pub(super) fn replaced_by_match(cx: &Ctx, a: &Term, b: &Term) -> Option<Term> {
    let g = cx.g();
    let level = cx.level();
    let mentions = |term: &Term, needle: &Term| {
        term.subterms()
            .any(|(t, binders)| binders == 0 && crate::matching::same(t, needle))
    };
    cx.scrutinees.iter().rev().find_map(|(base, needle, ..)| {
        let needle = needle.shift(&g, level - base, 0).ok()?;
        (mentions(a, &needle) != mentions(b, &needle)).then_some(needle)
    })
}

/// A hypothesis in scope, `h: l = r`, whose sides are what `x` and `y`
/// differ in (one side in each, either way round), said with the way each
/// rewrite turns: an equation's orientation (`next = color` from the
/// head case of `∈`) is otherwise only in its type, and a `rewrite` the
/// wrong way leaves the goal saying one where the facts say the other.
pub(super) fn equation_between(cx: &Ctx, x: &Term, y: &Term) -> Option<String> {
    let g = cx.g();
    let mentions = |hay: &Term, needle: &Term| {
        hay.subterms()
            .any(|(t, binders)| binders == 0 && crate::matching::same(t, needle))
    };
    for l in (0..cx.level()).rev() {
        let Some(name) = cx.name_of_level(l) else {
            continue;
        };
        let Ok(Value::Eq(_, lhs, rhs)) = force(&g, cx.types[l].clone()) else {
            continue;
        };
        let (Some(lhs), Some(rhs)) = (cx.quote_for_note(&lhs), cx.quote_for_note(&rhs)) else {
            continue;
        };
        let apart = |a: &Term, b: &Term| {
            mentions(x, a) && !mentions(y, a) && mentions(y, b) && !mentions(x, b)
        };
        if !apart(&lhs, &rhs) && !apart(&rhs, &lhs) {
            continue;
        }
        let shown = |t: &Term| {
            stitchwort_core::pretty::term_for_message_in(&g, cx.e, &cx.shown_names(false), t)
        };
        let (l, r) = (shown(&lhs), shown(&rhs));
        return Some(format!(
            "`{name}: {l} = {r}` relates them: `rewrite {name}` turns `{l}` into `{r}`, and `rewrite <- {name}` turns `{r}` into `{l}`"
        ));
    }
    None
}

/// The subtraction atoms `x - y` (not remainders) that are not themselves
/// the operand of another subtraction, with the index of each atom.
pub(super) fn plain_subtractions<'q>(cx: &Ctx, quoter: &'q Quoter) -> Vec<&'q Op> {
    quoter
        .ops
        .iter()
        .filter(|op| op.kind == OpKind::Sub && remainder(cx, quoter, op).is_none())
        .collect()
}

/// A note for the first `x - y` atom with no fact ordering `x` and `y`:
/// `Nat` subtraction truncates at 0, so `x - y` means `x` minus `y` only
/// given `y ≤ x`, and that is the fact the proof is likely missing. Returns
/// the note and the indices of the subtraction atoms it covers.
pub(super) fn truncated_subtraction_note(
    cx: &Ctx,
    quoter: &Quoter,
    quoted: &[Quoted],
) -> Option<(String, Vec<usize>)> {
    let subtractions = plain_subtractions(cx, quoter);
    let is_op_atom = |t: &NTerm| matches!(t, NTerm::V(i) if subtractions.iter().any(|o| o.t == *i));
    let ordered = |op: &Op| {
        let (a, b) = (render(cx, quoter, &op.a), render(cx, quoter, &op.b));
        quoted.iter().any(|q| {
            let Sides::Nat(l, r) = &q.sides else {
                return false;
            };
            if !matches!(q.fact.kind, Kind::Le | Kind::NotLe | Kind::Eq) {
                return false;
            }
            let (l, r) = (render(cx, quoter, l), render(cx, quoter, r));
            (l == a && r == b) || (l == b && r == a)
        })
    };
    // The innermost subtraction is the one whose bound is missing: the
    // outer one is bounded by its own operand.
    let missing = subtractions
        .iter()
        .find(|op| !is_op_atom(&op.a) && !is_op_atom(&op.b) && !ordered(op))?;
    let arg = |t: &NTerm| {
        let s = render(cx, quoter, t);
        if s.contains(' ') { format!("({s})") } else { s }
    };
    let (x, y) = (arg(&missing.a), arg(&missing.b));
    let covered = subtractions.iter().map(|o| o.t).collect();
    Some((
        format!(
            "`Nat` subtraction stops at 0: `{x} - {y}` is only `{x}` minus `{y}` when `{y} ≤ {x}`, and no fact says so"
        ),
        covered,
    ))
}

/// A note naming two listed atoms that apply the same function to the same
/// arguments but one, so no fact can connect them without saying what the
/// differing arguments are.
pub(super) fn atoms_differing_in_one_argument(
    cx: &Ctx,
    quoter: &Quoter,
    subtractions: &[usize],
) -> Option<String> {
    let shown = |t: &Term| {
        stitchwort_core::pretty::term_for_message_in(&cx.g(), cx.e, &cx.shown_names(false), t)
    };
    // Sizes are connected, through `Int.natAbsDichotomy`.
    let size = |value: &Value| {
        matches!(value, Value::Neutral(Head::Def(id), _)
            if cx.g().env.registry().is_def(Builtin::IntNatAbs, *id))
    };
    for (i, a) in quoter.atoms.iter().enumerate() {
        for (j, b) in quoter.atoms.iter().enumerate().skip(i + 1) {
            // Two subtractions are told apart by the truncation note instead.
            let both_subtractions = subtractions.contains(&i) && subtractions.contains(&j);
            if a.int != b.int || (size(&a.value) && size(&b.value)) || both_subtractions {
                continue;
            }
            let Some((x, y)) = one_argument_apart(&a.term, &b.term) else {
                continue;
            };
            let (x, y) = innermost_difference(x, y);
            let mut note = format!(
                "`{}` and `{}` differ only in `{}` and `{}`, and no fact connects them",
                atom_name(cx, quoter, i),
                atom_name(cx, quoter, j),
                shown(x),
                shown(y)
            );
            if let Some(scrutinee) = replaced_by_match(cx, &a.term, &b.term) {
                note.push_str(&format!(
                    "; these differ because the `match` on `{}` replaced it in one of them. State the fact before the `match`, or split with `if h:` instead",
                    shown(&scrutinee)
                ));
            } else if let Some(hint) = equation_between(cx, x, y) {
                note.push_str(&format!("; {hint}"));
            }
            return Some(note);
        }
    }
    None
}

/// Whether `ty` is an unsolved unknown that could stand for a fact, or an
/// equality whose type is such an unknown: `arithmetic` can't read a hypothesis
/// of that type yet. An unknown of `Type` (`?a` for a value, as a lambda
/// parameter gets) is not a fact, so it's no reason to say the type isn't
/// known. When the unknown's own type can't be told, it isn't either.
pub(super) fn unknown_type(cx: &Ctx, ty: &Value) -> Result<bool> {
    Ok(match force(&cx.g(), ty.clone())? {
        Value::Neutral(Head::Meta(m), spine) => meta_is_prop(cx, m, &spine)?,
        Value::Eq(inner, _, _) => matches!(
            force(&cx.g(), (*inner).clone())?,
            Value::Neutral(Head::Meta(_), _)
        ),
        _ => false,
    })
}

/// Whether the unknown `m`, applied to `spine`, is a proposition: its type
/// is known and is `Prop` (`MetaStore::meta_type` gives it for the first
/// `arity` arguments). Anything else, including a type not recorded, is not.
pub(super) fn meta_is_prop(cx: &Ctx, m: usize, spine: &[Elim]) -> Result<bool> {
    use stitchwort_core::Sort;
    let g = cx.g();
    let Some((mut ty, arity)) = cx.metas().meta_type(m) else {
        return Ok(false);
    };
    if spine.len() < arity {
        return Ok(false);
    }
    for elim in &spine[arity..] {
        let Elim::App(arg, _) = elim else {
            return Ok(false);
        };
        let Value::Pi(_, _, _, cod, _) = force(&g, ty)? else {
            return Ok(false);
        };
        ty = cod.apply(&g, arg.clone())?;
    }
    Ok(matches!(force(&g, ty)?, Value::Sort(Sort::Prop)))
}

/// A note for a local hypothesis called `name` whose type isn't known yet:
/// `arithmetic` skips it, so the failure says why it's missing from the facts.
pub(super) fn unknown_type_note(cx: &Ctx, name: &str, ty: &Value) -> Result<Option<String>> {
    Ok(unknown_type(cx, ty)?
        .then(|| format!("`{name}`'s type isn't known yet here, so arithmetic couldn't use it")))
}

/// A note for a `let` called `name` whose type is a function ending in a
/// fact: `arithmetic` can't use it, and the note says which arguments it wants.
pub(super) fn waiting_note(
    cx: &mut Ctx,
    lib: &Lib,
    name: &str,
    ty: &Value,
) -> Result<Option<String>> {
    let Some(params) = waiting_fact(cx, lib, ty)? else {
        return Ok(None);
    };
    let arguments: Vec<String> = params.iter().map(|p| format!("`{p}`")).collect();
    let arguments = match arguments.len() {
        1 => format!("an argument ({})", arguments[0]),
        _ => format!("arguments ({})", crate::named::list(arguments)),
    };
    Ok(Some(format!(
        "`{name}` is a function still waiting for {arguments}, so arithmetic can't use it as a fact"
    )))
}

/// The explicit parameters of `ty` that are still waiting, when its result
/// is a fact `arithmetic` reads. A function type whose result is not a fact is
/// `None`, as is anything that isn't a function.
pub(super) fn waiting_fact(cx: &mut Ctx, lib: &Lib, ty: &Value) -> Result<Option<Vec<Name>>> {
    // The parameters are bound while the result is read: reading it reads
    // its parts back as terms, which may mention them.
    let mark = cx.mark();
    let found = waiting_fact_bound(cx, lib, ty);
    cx.reset(mark);
    found
}

/// [`waiting_fact`], binding the parameters in `cx` as it goes.
pub(super) fn waiting_fact_bound(cx: &mut Ctx, lib: &Lib, ty: &Value) -> Result<Option<Vec<Name>>> {
    let mut ty = ty.clone();
    let mut params: Vec<Name> = Vec::new();
    loop {
        match force(&cx.g(), ty.clone())? {
            Value::Pi(name, icit, dom, cod, _) => {
                if icit == Icit::Explicit {
                    params.push(name.clone());
                }
                ty = cod.apply(&cx.g(), cx.fresh_var(&dom))?;
                cx.bind_hidden(name, (*dom).clone());
            }
            result => {
                if params.is_empty() {
                    return Ok(None);
                }
                return Ok(says_something(cx, lib, &result)?.then_some(params));
            }
        }
    }
}

/// Whether reading a hypothesis of type `prop` finds a fact or a
/// disjunction.
pub(super) fn says_something(cx: &Ctx, lib: &Lib, prop: &Value) -> Result<bool> {
    let mut reader = Reader {
        lib,
        facts: Vec::new(),
        disjunctions: Vec::new(),
        skipped: Vec::new(),
        waiting: Vec::new(),
    };
    reader.read(cx, Term::Var(0), prop, "", 0)?;
    Ok(!reader.facts.is_empty() || !reader.disjunctions.is_empty())
}

/// Atom `i` as a message shows it: an operation by its name (`Nat.max a b`
/// rather than the `if` it computes to, `x % k` rather than
/// `x - x / k * k`), a division as `x / k`, anything else as the compiler
/// prints it.
pub(super) fn atom_name(cx: &Ctx, quoter: &Quoter, i: usize) -> String {
    let arg = |t: &NTerm| {
        let s = render(cx, quoter, t);
        if s.contains(' ') { format!("({s})") } else { s }
    };
    if let Some(division) = quoter.divisions.iter().find(|d| d.q == i) {
        return format!("{} / {}", arg(&division.quoted), division.divisor);
    }
    let Some(op) = quoter.ops.iter().find(|o| o.t == i) else {
        return cx.show(&quoter.atoms[i].value);
    };
    match op.kind {
        OpKind::Sub => match remainder(cx, quoter, op) {
            Some(divisor) => format!("{} % {divisor}", arg(&op.a)),
            None => format!("{} - {}", arg(&op.a), arg(&op.b)),
        },
        OpKind::Max => format!("Nat.max {} {}", arg(&op.a), arg(&op.b)),
        OpKind::Min => format!("Nat.min {} {}", arg(&op.a), arg(&op.b)),
    }
}

/// `k` when the subtraction `op` is `x - x / k * k`, which `x % k` computes to.
pub(super) fn remainder<'q>(cx: &Ctx, quoter: &'q Quoter, op: &Op) -> Option<&'q BigUint> {
    let NTerm::MulRight(q, k) = &op.b else {
        return None;
    };
    let NTerm::V(q) = **q else {
        return None;
    };
    let division = quoter.divisions.iter().find(|d| d.q == q)?;
    let same_numerator = render(cx, quoter, &division.quoted) == render(cx, quoter, &op.a);
    (division.divisor == *k && same_numerator).then_some(&division.divisor)
}

/// A quoted term as a message shows it: `k * x`, `x + 1`, atoms as the
/// compiler prints them.
pub(super) fn render(cx: &Ctx, quoter: &Quoter, t: &NTerm) -> String {
    let inner = |t: &NTerm| -> String {
        let s = render(cx, quoter, t);
        if matches!(t, NTerm::Lit(_) | NTerm::V(_)) && !s.contains(' ') {
            s
        } else {
            format!("({s})")
        }
    };
    match t {
        NTerm::V(i) => atom_name(cx, quoter, *i),
        NTerm::Lit(k) => k.to_string(),
        NTerm::Add(a, b) => {
            let right = if matches!(**b, NTerm::Add(..) | NTerm::Succ(_)) {
                format!("({})", render(cx, quoter, b))
            } else {
                render(cx, quoter, b)
            };
            let left = match &**a {
                NTerm::V(_) => inner(a),
                _ => render(cx, quoter, a),
            };
            format!("{left} + {right}")
        }
        NTerm::Succ(a) => match &**a {
            NTerm::V(_) => format!("{} + 1", inner(a)),
            _ => format!("{} + 1", render(cx, quoter, a)),
        },
        NTerm::MulLeft(k, a) => format!("{k} * {}", inner(a)),
        NTerm::MulRight(a, k) => format!("{} * {k}", inner(a)),
    }
}

/// `a <= b`, or `a' < b` when `a` is `a' + 1`.
pub(super) fn render_le(cx: &Ctx, quoter: &Quoter, a: &NTerm, b: &NTerm) -> String {
    match a {
        NTerm::Succ(p) => format!("{} < {}", render(cx, quoter, p), render(cx, quoter, b)),
        _ => format!("{} ≤ {}", render(cx, quoter, a), render(cx, quoter, b)),
    }
}

/// A quoted `Int` term as a message shows it: `x - y` for `x + Int.neg y`,
/// `-3` for `NegSucc 2`, `n.toInt` for `OfNat n`.
pub(super) fn render_int(cx: &Ctx, quoter: &Quoter, t: &ITerm) -> String {
    let inner = |t: &ITerm| -> String {
        let s = render_int(cx, quoter, t);
        if s.contains(' ') { format!("({s})") } else { s }
    };
    // A `Nat` as an `Int`: a number as itself, anything else with `.toInt`.
    let nat = |t: &NTerm| -> String {
        let s = render(cx, quoter, t);
        match t {
            NTerm::Lit(_) => s,
            _ if s.contains(' ') => format!("({s}).toInt"),
            _ => format!("{s}.toInt"),
        }
    };
    match t {
        ITerm::V(i) => atom_name(cx, quoter, *i),
        ITerm::OfNat(t) => nat(t),
        ITerm::NegSucc(NTerm::Lit(k)) => format!("-{}", k + 1u32),
        ITerm::NegSucc(t) => format!("-({} + 1)", nat(t)),
        ITerm::Add(a, b) => {
            let left = render_int(cx, quoter, a);
            match &**b {
                ITerm::Neg(b) => format!("{left} - {}", inner(b)),
                ITerm::NegSucc(NTerm::Lit(k)) => format!("{left} - {}", k + 1u32),
                ITerm::Add(..) => format!("{left} + ({})", render_int(cx, quoter, b)),
                _ => format!("{left} + {}", render_int(cx, quoter, b)),
            }
        }
        ITerm::Neg(a) => format!("-{}", inner(a)),
        ITerm::MulLeft(k, a) => format!("{k} * {}", inner(a)),
        ITerm::MulRight(a, k) if *k < 0 => format!("{} * ({k})", inner(a)),
        ITerm::MulRight(a, k) => format!("{} * {k}", inner(a)),
        ITerm::SubNat(a, b) => format!("{} - {}", nat(a), nat(b)),
    }
}

/// Two sides joined by `op`.
pub(super) fn render_sides(cx: &Ctx, quoter: &Quoter, sides: &Sides, op: &str) -> String {
    match sides {
        Sides::Nat(a, b) => format!("{} {op} {}", render(cx, quoter, a), render(cx, quoter, b)),
        Sides::Int(a, b) => {
            format!(
                "{} {op} {}",
                render_int(cx, quoter, a),
                render_int(cx, quoter, b)
            )
        }
    }
}

/// The goal as a message shows it.
pub(super) fn show_goal(
    cx: &Ctx,
    quoter: &Quoter,
    goal: &Goal,
    sides: Option<&Sides>,
    expected: &Value,
) -> String {
    let Some(sides) = sides else {
        return cx.show(expected);
    };
    match (goal, sides) {
        (Goal::Le(..), Sides::Nat(a, b)) => render_le(cx, quoter, a, b),
        (Goal::Eq(..) | Goal::IEq(..), _) => render_sides(cx, quoter, sides, "="),
        (Goal::ILe(..), _) => render_sides(cx, quoter, sides, "≤"),
        (Goal::ILt(..), _) => render_sides(cx, quoter, sides, "<"),
        (Goal::INotLe(..), _) => format!("¬({})", render_sides(cx, quoter, sides, "≤")),
        (Goal::INotLt(..), _) => format!("¬({})", render_sides(cx, quoter, sides, "<")),
        _ => cx.show(expected),
    }
}

pub(super) fn show_fact(cx: &Ctx, quoter: &Quoter, q: &Quoted) -> String {
    let sides = &q.sides;
    match (q.fact.kind, sides) {
        (Kind::Le, Sides::Nat(a, b)) => render_le(cx, quoter, a, b),
        (Kind::NotLe, Sides::Nat(a, b)) => format!("¬({})", render_le(cx, quoter, a, b)),
        (Kind::Le, _) => render_sides(cx, quoter, sides, "≤"),
        (Kind::NotLe, _) => format!("¬({})", render_sides(cx, quoter, sides, "≤")),
        (Kind::Lt, _) => render_sides(cx, quoter, sides, "<"),
        (Kind::NotLt, _) => format!("¬({})", render_sides(cx, quoter, sides, "<")),
        (Kind::Eq, _) => render_sides(cx, quoter, sides, "="),
        (Kind::Ne, _) => render_sides(cx, quoter, sides, "≠"),
        (Kind::Op(_), _) => format!("{} = {}", render(cx, quoter, q.t()), cx.show(&q.fact.a)),
    }
}

/// `E-ARITHMETIC` for a goal the search couldn't prove, labelled with what it
/// found (docs/proposals/omega.md §6.8). Nothing here claims the goal is false.
#[allow(clippy::too_many_arguments)]
pub(super) fn failed(
    cx: &Ctx,
    shown: &str,
    what: &str,
    quoted: &[Quoted],
    quoter: &Quoter,
    skipped: &[String],
    waiting: &[String],
    failure: &Failure,
    span: Span,
) -> Diagnostic {
    let atom_name = |i: usize| atom_name(cx, quoter, i);
    let model = |values: &[Rat]| -> String {
        values
            .iter()
            .enumerate()
            .map(|(i, v)| format!("{} = {v}", atom_name(i)))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let label = match failure {
        Failure::Integer(_) => {
            format!("an integer model of the arithmetic abstraction satisfies {what}")
        }
        Failure::Rational(_) => format!("a rational model of the relaxation satisfies {what}"),
        Failure::Budget => "budget exhausted: the search stopped before finishing".to_string(),
        Failure::Depth => "limit reached: the search stopped before finishing".to_string(),
    };
    let mut d = Diagnostic::error(
        "E-ARITHMETIC",
        format!("`arithmetic` can't prove `{shown}`"),
    )
    .with_label(span, label);
    let facts: Vec<String> = quoted
        .iter()
        .filter(|q| !matches!(q.fact.kind, Kind::Op(_)))
        .map(|q| format!("`{}` ({})", show_fact(cx, quoter, q), q.fact.origin))
        .collect();
    d = d.with_note(if facts.is_empty() {
        "facts: none in scope".to_string()
    } else {
        format!("facts: {}", facts.join(", "))
    });
    if facts.is_empty()
        && let Some(shown) = crate::check::unnamed_comparison_scrutinee(cx)
    {
        d = d.with_note(format!(
            "the enclosing `match` on `{shown}` doesn't name its equation, so the fact isn't \
             in scope: write `match h: {shown}`"
        ));
    }
    if !quoter.atoms.is_empty() {
        let atoms: Vec<String> = (0..quoter.atoms.len())
            .map(|i| format!("`{}`", atom_name(i)))
            .collect();
        d = d.with_note(format!("atoms: {}", atoms.join(", ")));
    }
    let truncated = truncated_subtraction_note(cx, quoter, quoted);
    let covered = truncated.as_ref().map_or(&[][..], |(_, c)| c.as_slice());
    if let Some((note, _)) = &truncated {
        d = d.with_note(note.clone());
    }
    if let Some(note) = atoms_differing_in_one_argument(cx, quoter, covered) {
        d = d.with_note(note);
    }
    for note in waiting {
        d = d.with_note(note.clone());
    }
    d = match failure {
        Failure::Integer(values) if !values.is_empty() => d.with_note(format!(
            "an integer model of the arithmetic abstraction (it may not be a real counterexample): {}",
            model(values)
        )),
        Failure::Integer(_) => d.with_note(format!("an integer model of the arithmetic abstraction: {what} hold with no atoms at all")),
        Failure::Rational(values) => d.with_note(format!(
            "a rational model of the relaxation (not a counterexample: whole numbers may still rule it out, but the search's case splits didn't): {}",
            model(values)
        )),
        Failure::Budget => d.with_note(format!(
            "budget exhausted: the search may make {} rows and {} levels of case splits; nothing is claimed about the goal",
            search::LIMITS.rows,
            search::LIMITS.depth
        )),
        Failure::Depth => d.with_note(format!(
            "limit reached: `arithmetic` splits facts with two cases (`a ≠ b`, a subtraction, `min`, `max`) at most {} levels deep (not counting the first {} splits with a case that is contradicted at once), and these facts need more; nothing is claimed about the goal. Settle some first (`match` on a comparison, or a lemma for part of the goal)",
            search::LIMITS.depth,
            search::CHAIN
        )),
    };
    for atom in &quoter.atoms {
        if let Some(why) = atom.unsupported {
            d = d.with_note(format!(
                "unsupported structure: `{}` is an atom ({why})",
                cx.show(&atom.value)
            ));
        }
    }
    for s in skipped {
        d = d.with_note(format!("unsupported structure: {s}"));
    }
    // A division by anything but a number shows as its fuel function, which
    // omega treats as an unknown number: std has the facts about it.
    let opaque_division = quoter.atoms.iter().enumerate().any(|(i, atom)| {
        !quoter.divisions.iter().any(|d| d.q == i)
            && matches!(&atom.value, Value::Neutral(Head::Def(id), _)
                if cx.g().env.registry().is_def(Builtin::DivFuel, *id))
    });
    if opaque_division {
        d = d.with_note(
            "a division by anything but a number is an unknown number to `arithmetic`; hint its facts: `arithmetic [Nat.divLe n k]` (`n / k ≤ n`), `Nat.divLt n k` (`n / k < n`, for `0 < n` and `1 < k`) or `Nat.divMulLe n k`",
        );
    }
    d
}

//! Words for the user: notes on facts that read as nothing, the way a goal and its facts are shown, and the failure message.

use super::*;
use crate::BTreeMap;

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
        // On the side: a try that this words the failure of goes on after it,
        // and a side that is `1000000 * n` runs out of frames.
        let read = |side: &Value| crate::cases_failed::aside(cx, || Ok(cx.quote_for_note(side)));
        let (Some(lhs), Some(rhs)) = (read(&lhs), read(&rhs)) else {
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
    let is_op_atom =
        |t: &NTerm| matches!(t.0[..], [Part::V(i)] if subtractions.iter().any(|o| o.t == i));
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
            let (first, second) = (atom_name(cx, quoter, i), atom_name(cx, quoter, j));
            // Beside a sum, a `foldLeft` that isn't one differs from it in
            // the start or the step, which `.sum` doesn't show.
            let sums = [a, b].map(|atom| summed(cx, &atom.value).is_some());
            let (first, second, u, v) = match sums {
                [true, false] => (format!("`{first}` is a `foldLeft` too: it"), second, x, y),
                [false, true] => (format!("`{second}` is a `foldLeft` too: it"), first, y, x),
                _ => (format!("`{first}`"), second, x, y),
            };
            let mut note = format!(
                "{first} and `{second}` differ only in `{}` and `{}`, and no fact connects them",
                shown(u),
                shown(v)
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
        given: 0..0,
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
        let value = &quoter.atoms[i].value;
        return match summed(cx, value) {
            Some(xs) => {
                let xs = cx.show(&xs);
                if xs.contains(' ') {
                    format!("({xs}).sum")
                } else {
                    format!("{xs}.sum")
                }
            }
            None => cx.show(value),
        };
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

/// The list `xs` when `value` is `xs.foldLeft 0 Nat.add`, or `Int`'s, which
/// `xs.sum` unfolds to. The `0` and the `+` are there as themselves or as
/// fields of the `Add` instance, by how far the goal was computed.
fn summed(cx: &Ctx, value: &Value) -> Option<Value> {
    let g = cx.g();
    let Value::Neutral(Head::Def(id), spine) = value else {
        return None;
    };
    if &**g.def(*id).path() != "Std.List.foldLeft" {
        return None;
    }
    let mut args = Vec::new();
    for elim in spine.iter() {
        match elim {
            Elim::App(v, Icit::Explicit) => args.push(v),
            Elim::App(..) => {}
            Elim::J { .. } | Elim::Proj(..) => return None,
        }
    }
    let [xs, from, step] = args[..] else {
        return None;
    };
    let registry = g.env.registry();
    let adds = match force(&g, step.clone()).ok()? {
        Value::Neutral(Head::Def(add), s) if s.is_empty() => {
            registry.is_def(Builtin::Add, add) || registry.is_def(Builtin::IntAdd, add)
        }
        _ => false,
    };
    let from = match force(&g, from.clone()).ok()? {
        // An `Int`'s `0` is `Int.OfNat 0`.
        Value::Ctor(d, c, fields) if builtin_ctor(cx, Builtin::OfNat).ok() == Some((d, c)) => {
            fields.first()?.clone()
        }
        from => from,
    };
    let (k, rest) = stitchwort_core::native::view(&g, &from).ok()?;
    (adds && rest.is_none() && k == BigUint::default()).then(|| xs.clone())
}

/// `k` as shown when the subtraction `op` is `x - x / k * k`, which `x % k`
/// computes to.
pub(super) fn remainder(cx: &Ctx, quoter: &Quoter, op: &Op) -> Option<String> {
    if let [Part::V(product)] = &op.b.0[..] {
        return remainder_by_unknown(cx, quoter, op, *product);
    }
    let [Part::V(q), Part::MulRight(k)] = &op.b.0[..] else {
        return None;
    };
    let division = quoter.divisions.iter().find(|d| d.q == *q)?;
    let same_numerator = division.quoted == op.a;
    (division.divisor == *k && same_numerator).then(|| division.divisor.to_string())
}

/// [`remainder`] for a `k` that isn't a number, `product` being the atom
/// `x / k * k`.
fn remainder_by_unknown(cx: &Ctx, quoter: &Quoter, op: &Op, product: usize) -> Option<String> {
    let (_, quotient, by, _) =
        (quoter.products.iter()).find(|(i, _, _, int)| *i == product && !int)?;
    let (x, k) = division_of(cx, quotient)?;
    let taken_from = call_args(
        &quoter.atoms[op.t].value,
        builtin_def(cx, Builtin::Sub).ok()?,
    )?;
    let same = |a: &Value, b: &Value| crate::guess::conv(&cx.g(), cx.level(), a, b);
    let shown = in_brackets(cx.show(by));
    (same(&k, by) && same(&x, taken_from.first()?)).then_some(shown)
}

/// A quoted term as a message shows it: `k * x`, `x + 1`, atoms as the
/// compiler prints them.
pub(super) fn render(cx: &Ctx, quoter: &Quoter, t: &NTerm) -> String {
    render_parts(cx, quoter, &t.0)
}

/// A quoted `Int` term as a message shows it: `x - y` for `x + Int.neg y`,
/// `-3` for `NegSucc 2`, `n.toInt` for `OfNat n`.
pub(super) fn render_int(cx: &Ctx, quoter: &Quoter, t: &ITerm) -> String {
    render_parts(cx, quoter, &t.0)
}

/// The most copies of a term added to each other that a message writes out;
/// more are shown as a product. `(x + 1000000) * y` computes to a million `y`s.
const COPIES_SHOWN: u32 = 100;

/// An operand as a message shows it, for the operation around it.
struct Rendered<'p> {
    text: String,
    /// The copies of `text`, a term of a sum, that are still to be written
    /// before the rest of it: `t + (t + (… + rest))`, for a `Nat` sum. Written
    /// one by one, each would copy the whole text after it.
    copies: Option<Copied<'p>>,
    /// The operation it is, or the atom or number.
    part: &'p Part,
    /// If it is negative, what a sum subtracts instead of adding it.
    minus: Option<String>,
}

/// See [`Rendered::copies`]: how many, the part each is, and the rest.
struct Copied<'p> {
    count: u32,
    part: &'p Part,
    rest: String,
}

impl Rendered<'_> {
    /// With its copies written.
    fn written(mut self) -> Self {
        let Some(Copied { count, part, rest }) = self.copies.take() else {
            return self;
        };
        let copy = Rendered {
            text: self.text,
            copies: None,
            part,
            minus: None,
        };
        let left = match part {
            Part::V(_) => copy.factor(),
            _ => copy.text.clone(),
        };
        self.text = if count > COPIES_SHOWN {
            format!("{count} * {} + {rest}", copy.factor())
        } else {
            let before = format!("{left} + (").repeat(count as usize - 1);
            let after = ")".repeat(count as usize - 1);
            format!("{before}{left} + {rest}{after}")
        };
        self
    }

    /// As the operand of a `Nat` operation that binds tighter than `+`.
    fn factor(&self) -> String {
        if matches!(self.part, Part::Lit(_) | Part::V(_)) {
            return self.bracketed();
        }
        format!("({})", self.text)
    }

    /// In brackets if it is more than a word.
    fn bracketed(&self) -> String {
        if self.text.contains(' ') {
            format!("({})", self.text)
        } else {
            self.text.clone()
        }
    }

    /// A `Nat` as an `Int`: a number as itself, anything else with `.toInt`.
    fn to_int(&self) -> String {
        match self.part {
            Part::Lit(_) => self.text.clone(),
            _ => format!("{}.toInt", self.bracketed()),
        }
    }
}

fn render_parts(cx: &Ctx, quoter: &Quoter, parts: &[Part]) -> String {
    let mut done: Vec<Rendered> = Vec::new();
    let mut names = BTreeMap::new();
    for part in parts {
        if let Part::Add = part {
            let mut operand = || done.pop().expect("an operation comes after its operands");
            let (mut b, a) = (operand(), operand().written());
            if let Some(copies) = &mut b.copies
                && copies.part == a.part
                && b.text == a.text
            {
                copies.count = copies.count.saturating_add(1);
                done.push(b);
                continue;
            }
            let b = b.written();
            let rest = match b.part {
                Part::Add | Part::Succ => format!("({})", b.text),
                _ => b.text,
            };
            done.push(Rendered {
                text: a.text,
                copies: Some(Copied {
                    count: 1,
                    part: a.part,
                    rest,
                }),
                part,
                minus: None,
            });
            continue;
        }
        let mut operand = || {
            let operand = done.pop().expect("an operation comes after its operands");
            operand.written()
        };
        let mut minus = None;
        let text = match part {
            Part::V(i) | Part::IntV(i) => (names.entry(*i))
                .or_insert_with(|| atom_name(cx, quoter, *i))
                .clone(),
            Part::Lit(k) => k.to_string(),
            Part::Add => unreachable!("read above"),
            Part::Succ => {
                let a = operand();
                match a.part {
                    Part::V(_) => format!("{} + 1", a.factor()),
                    _ => format!("{} + 1", a.text),
                }
            }
            Part::MulLeft(k) => format!("{k} * {}", operand().factor()),
            Part::MulRight(k) => format!("{} * {k}", operand().factor()),
            Part::OfNat => operand().to_int(),
            Part::NegSucc => {
                let a = operand();
                if let Part::Lit(k) = a.part {
                    let k = (k + 1u32).to_string();
                    let text = format!("-{k}");
                    minus = Some(k);
                    text
                } else {
                    format!("-({} + 1)", a.to_int())
                }
            }
            Part::IntAdd => {
                let (b, a) = (operand(), operand());
                match (b.minus, b.part) {
                    (Some(b), _) => format!("{} - {b}", a.text),
                    (None, Part::IntAdd) => format!("{} + ({})", a.text, b.text),
                    (None, _) => format!("{} + {}", a.text, b.text),
                }
            }
            Part::Neg => {
                let a = operand().bracketed();
                let text = format!("-{a}");
                minus = Some(a);
                text
            }
            Part::IntMulLeft(k) => format!("{k} * {}", operand().bracketed()),
            Part::IntMulRight(k) if *k < 0 => format!("{} * ({k})", operand().bracketed()),
            Part::IntMulRight(k) => format!("{} * {k}", operand().bracketed()),
            Part::SubNat => {
                let (b, a) = (operand(), operand());
                format!("{} - {}", a.to_int(), b.to_int())
            }
        };
        done.push(Rendered {
            text,
            copies: None,
            part,
            minus,
        });
    }
    let whole = done.pop().expect("a quoted term is one expression");
    whole.written().text
}

/// `a <= b`, or `a' < b` when `a` is `a' + 1`.
pub(super) fn render_le(cx: &Ctx, quoter: &Quoter, a: &NTerm, b: &NTerm) -> String {
    match a.0.split_last() {
        Some((Part::Succ, p)) => {
            format!(
                "{} < {}",
                render_parts(cx, quoter, p),
                render(cx, quoter, b)
            )
        }
        _ => format!("{} ≤ {}", render(cx, quoter, a), render(cx, quoter, b)),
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

/// How many facts a failure lists before it says how many it left out.
const FACTS_SHOWN: usize = 12;
/// How many atoms a failure lists, and gives the model's values of.
const ATOMS_SHOWN: usize = 12;

/// How far each atom and each group of atoms (a fact's, say) is from the
/// goal: 0 for the goal's own atoms, 1 for a group holding one of those and
/// for its other atoms, 2 for a group holding one of those, and so on; `None`
/// for what no chain of groups joins to the goal. With no atoms in the goal
/// there is nothing to be near, and everything counts as 0.
struct Reach {
    atoms: Vec<Option<usize>>,
    groups: Vec<Option<usize>>,
    goal_has_atoms: bool,
}

/// What a list cut by [`Reach::shown`] left out.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
struct LeftOut {
    /// Left out, and joined to the goal (or there is nothing to be joined
    /// to: the goal has no atoms, or nothing in the list is joined to it).
    near: usize,
    /// Left out, and not joined to the goal, while what is shown is.
    apart: usize,
    /// Whether the goal has atoms, so that an item can be joined to it.
    goal_has_atoms: bool,
    /// Whether any item of the list is joined to the goal.
    any_joined: bool,
}

impl Reach {
    fn new(atoms: usize, goal: &BTreeSet<usize>, groups: &[BTreeSet<usize>]) -> Reach {
        if goal.is_empty() {
            return Reach {
                atoms: vec![Some(0); atoms],
                groups: vec![Some(0); groups.len()],
                goal_has_atoms: false,
            };
        }
        let mut reach = Reach {
            atoms: vec![None; atoms],
            groups: vec![None; groups.len()],
            goal_has_atoms: true,
        };
        for &atom in goal {
            reach.atoms[atom] = Some(0);
        }
        for distance in 1.. {
            let found: Vec<usize> = (0..groups.len())
                .filter(|&g| {
                    reach.groups[g].is_none()
                        && groups[g].iter().any(|&atom| reach.atoms[atom].is_some())
                })
                .collect();
            if found.is_empty() {
                break;
            }
            for g in found {
                reach.groups[g] = Some(distance);
                for &atom in &groups[g] {
                    reach.atoms[atom].get_or_insert(distance);
                }
            }
        }
        reach
    }

    /// Which of the items with these distances a message lists, and what it
    /// leaves out. All of them, in their own order, when they are at most
    /// `cap` or `full` is set; otherwise the nearest `cap` of those joined to
    /// the goal, nearest first (and, when none is joined, the first `cap`,
    /// so that the list is never empty while there are items).
    fn shown(&self, distances: &[Option<usize>], cap: usize, full: bool) -> (Vec<usize>, LeftOut) {
        let mut joined: Vec<usize> = (0..distances.len())
            .filter(|&i| distances[i].is_some())
            .collect();
        let mut left = LeftOut {
            near: 0,
            apart: 0,
            goal_has_atoms: self.goal_has_atoms,
            any_joined: !joined.is_empty(),
        };
        if full || distances.len() <= cap {
            return ((0..distances.len()).collect(), left);
        }
        if joined.is_empty() {
            left.near = distances.len() - cap;
            return ((0..cap).collect(), left);
        }
        left.apart = distances.len() - joined.len();
        left.near = joined.len().saturating_sub(cap);
        joined.sort_by_key(|&i| distances[i]);
        joined.truncate(cap);
        (joined, left)
    }
}

impl LeftOut {
    /// The last item of a cut list: how many were left out and why. `apart`
    /// says what those not joined to the goal are ("about other values"),
    /// after their count. It says that they exist and how to see them, since
    /// one may be the fact the reader meant the goal to follow from.
    fn tail(&self, one: &str, many: &str, apart: &str) -> Option<String> {
        let noun = |n: usize| if n == 1 { one } else { many };
        let near = match self.near {
            0 => None,
            n if !self.goal_has_atoms => Some(format!("{n} more {}", noun(n))),
            n if self.any_joined => Some(format!("{n} more {} joined to the goal", noun(n))),
            n => Some(format!("{n} more {}", noun(n))),
        };
        let far = match self.apart {
            0 => None,
            n => Some(format!("{n} {} {apart}", noun(n))),
        };
        let parts = match (near, far) {
            (None, None) => return None,
            (Some(part), None) | (None, Some(part)) => part,
            (Some(near), Some(far)) => format!("{near} and {far}"),
        };
        // Nothing shown is joined to the goal either: say so, or the first
        // few read as the ones that matter.
        let none = if self.goal_has_atoms && !self.any_joined {
            format!("; no {one} shares a value with the goal")
        } else {
            String::new()
        };
        Some(format!(
            "… and {parts} (left out for length: `--full-goals` lists them){none}"
        ))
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
    left_out: &[Quoted],
    quoter: &Quoter,
    skipped: &[String],
    waiting: &[String],
    failure: &Failure,
    goal: Option<&Sides>,
    alone: Alone,
    span: Span,
) -> Diagnostic {
    let atom_name = |i: usize| atom_name(cx, quoter, i);
    // What ties atoms together: each fact, and each atom that is an
    // operation or a division with the atoms it is made of.
    let mut groups: Vec<BTreeSet<usize>> = quoted
        .iter()
        .map(|q| {
            let mut atoms = BTreeSet::new();
            q.sides.atoms(&mut atoms);
            if let Some(t) = &q.t {
                t.atoms(&mut atoms);
            }
            atoms
        })
        .collect();
    for op in &quoter.ops {
        let mut atoms = BTreeSet::from([op.t]);
        op.a.atoms(&mut atoms);
        op.b.atoms(&mut atoms);
        groups.push(atoms);
    }
    for division in &quoter.divisions {
        let mut atoms = BTreeSet::from([division.q]);
        division.quoted.atoms(&mut atoms);
        groups.push(atoms);
    }
    let mut goal_atoms = BTreeSet::new();
    if let Some(sides) = goal {
        sides.atoms(&mut goal_atoms);
    }
    let reach = Reach::new(quoter.atoms.len(), &goal_atoms, &groups);
    let full = stitchwort_core::pretty::full_terms();
    let (atoms_shown, atoms_left) = reach.shown(&reach.atoms, ATOMS_SHOWN, full);
    let model = |values: &[Rat]| -> String {
        let mut parts: Vec<String> = atoms_shown
            .iter()
            .filter_map(|&i| Some(format!("{} = {}", atom_name(i), values.get(i)?)))
            .collect();
        parts.extend(atoms_left.tail("value", "values", "of atoms that no fact joins to the goal"));
        parts.join(", ")
    };
    // What the arms above a catch-all say was more than the search could use
    // ([`super::linear`]), and the model found without it is of a value they
    // rule out: it says nothing about the goal here.
    let ruled_out = match failure {
        Failure::Integer(values) | Failure::Rational(values) => {
            left_out.iter().any(|q| match &q.sides {
                Sides::Nat(NTerm(atom), NTerm(literal)) => match (&atom[..], &literal[..]) {
                    ([Part::V(i)], [Part::Lit(k)]) => (values.get(*i)).is_some_and(|v| {
                        v.is_int() && u128::try_from(v.n).is_ok_and(|n| BigUint::from(n) == *k)
                    }),
                    _ => false,
                },
                Sides::Int(..) => false,
            })
        }
        Failure::Budget | Failure::Depth => false,
    };
    let label = match failure {
        _ if ruled_out => {
            "the search stopped before using what the arms above rule out".to_string()
        }
        Failure::Integer(_) | Failure::Rational(_) if alone == Alone::Readable => {
            "this side of the goal doesn't follow by itself from the facts".to_string()
        }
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
    // An operation's fact says what its atom is, which the atom's name
    // already shows.
    let mut stated: Vec<usize> = Vec::new();
    for (f, q) in quoted.iter().enumerate() {
        // A comparison in several sides of the goal is a case more than once
        // (SW-8595).
        let same = |&other: &usize| {
            let p = &quoted[other];
            (p.fact.kind, &p.fact.origin, &p.sides) == (q.fact.kind, &q.fact.origin, &q.sides)
        };
        if !matches!(q.fact.kind, Kind::Op(_)) && !stated.iter().any(same) {
            stated.push(f);
        }
    }
    let stated_reach: Vec<Option<usize>> = stated.iter().map(|&f| reach.groups[f]).collect();
    let (facts_shown, facts_left) = reach.shown(&stated_reach, FACTS_SHOWN, full);
    let mut facts: Vec<String> = facts_shown
        .iter()
        .map(|&k| {
            let q = &quoted[stated[k]];
            // A name nobody can write, such as the one of a split of `cases`.
            let origin = match q.fact.origin.starts_with('%') {
                true => "what this case says",
                false => &q.fact.origin,
            };
            format!("`{}` ({origin})", show_fact(cx, quoter, q))
        })
        .collect();
    facts.extend(facts_left.tail(
        "fact",
        "facts",
        "about other values, which share none with the goal directly or through another fact",
    ));
    d = d.with_note(if stated.is_empty() {
        "facts: none in scope".to_string()
    } else {
        format!("facts: {}", facts.join(", "))
    });
    if !quoter.atoms.is_empty() {
        let mut atoms: Vec<String> = atoms_shown
            .iter()
            .map(|&i| format!("`{}`", atom_name(i)))
            .collect();
        atoms.extend(atoms_left.tail("atom", "atoms", "that no fact joins to the goal"));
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
        _ if ruled_out => d.with_note(format!(
            "limit reached: the arms above rule out {} values (such as `{}`), too many for \
             `arithmetic` to use, and without them it finds no proof; nothing is claimed about \
             the goal. Settle some first (`match` on a comparison, or a lemma for part of the \
             goal)",
            left_out.len(),
            show_fact(cx, quoter, &left_out[0])
        )),
        Failure::Integer(_) | Failure::Rational(_) if alone == Alone::Readable => {
            d.with_note(format!(
                "nothing is claimed about the whole goal, a disjunction: neither side follows by \
                 itself, and `arithmetic` takes a side that is itself made of several comparisons \
                 by cases only within {} splits. Settle some first (`match` on a comparison)",
                search::LIMITS.splits
            ))
        }
        Failure::Integer(values) if !values.is_empty() => d.with_note(format!(
            "an integer model of the arithmetic abstraction (it may not be a real counterexample{}): {}",
            match alone {
                Alone::No => "",
                Alone::Unread | Alone::Readable => {
                    "; it is of this side of the goal, and `arithmetic` doesn't read the other, \
                     which may hold"
                }
            },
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

#[cfg(test)]
mod tests {
    use super::*;

    fn set(atoms: &[usize]) -> BTreeSet<usize> {
        atoms.iter().copied().collect()
    }

    #[test]
    fn a_fact_is_joined_to_the_goal_directly_or_through_another() {
        // Goal about atom 0; facts: {0, 1}, {1, 2}, {3, 4}, {2, 5}.
        let groups = [set(&[0, 1]), set(&[1, 2]), set(&[3, 4]), set(&[2, 5])];
        let reach = Reach::new(6, &set(&[0]), &groups);
        assert_eq!(reach.groups, [Some(1), Some(2), None, Some(3)]);
        assert_eq!(
            reach.atoms,
            [Some(0), Some(1), Some(2), None, None, Some(3)]
        );
    }

    #[test]
    fn a_short_list_is_shown_whole_and_in_its_own_order() {
        let groups = [set(&[3, 4]), set(&[1, 2]), set(&[0, 1])];
        let reach = Reach::new(5, &set(&[0]), &groups);
        let (shown, left) = reach.shown(&reach.groups, 3, false);
        assert_eq!(shown, [0, 1, 2]);
        assert_eq!(left.tail("fact", "facts", "about other values"), None);
    }

    #[test]
    fn a_long_list_shows_the_nearest_and_counts_the_rest() {
        let groups = [
            set(&[3, 4]),
            set(&[1, 2]),
            set(&[0, 1]),
            set(&[2, 5]),
            set(&[6]),
        ];
        let reach = Reach::new(7, &set(&[0]), &groups);
        let (shown, left) = reach.shown(&reach.groups, 2, false);
        assert_eq!(shown, [2, 1]);
        assert_eq!(
            left.tail("fact", "facts", "about other values").unwrap(),
            "… and 1 more fact joined to the goal and 2 facts about other values (left out for \
             length: `--full-goals` lists them)"
        );
        let (shown, left) = reach.shown(&reach.groups, 3, false);
        assert_eq!(shown, [2, 1, 3]);
        assert_eq!(
            left.tail("fact", "facts", "about other values").unwrap(),
            "… and 2 facts about other values (left out for length: `--full-goals` lists them)"
        );
        let (shown, left) = reach.shown(&reach.groups, 2, true);
        assert_eq!(shown, [0, 1, 2, 3, 4]);
        assert_eq!(left.tail("fact", "facts", "about other values"), None);
    }

    #[test]
    fn with_nothing_joined_the_first_are_shown() {
        let groups = [set(&[1]), set(&[2]), set(&[3])];
        let reach = Reach::new(4, &set(&[0]), &groups);
        let (shown, left) = reach.shown(&reach.groups, 2, false);
        assert_eq!(shown, [0, 1]);
        assert_eq!(
            left.tail("fact", "facts", "about other values").unwrap(),
            "… and 1 more fact (left out for length: `--full-goals` lists them); no fact shares a \
             value with the goal"
        );
    }

    #[test]
    fn a_goal_without_atoms_has_everything_near() {
        let groups = [set(&[1]), set(&[2]), set(&[3])];
        let reach = Reach::new(4, &set(&[]), &groups);
        let (shown, left) = reach.shown(&reach.groups, 2, false);
        assert_eq!(shown, [0, 1]);
        assert_eq!(
            left.tail("fact", "facts", "about other values").unwrap(),
            "… and 1 more fact (left out for length: `--full-goals` lists them)"
        );
    }
}

//! One linear search: reading the context, the facts the divisions and `natAbs` terms add, and the search with its certificate.

use super::*;
use crate::unread::{Against, Named, read_fact};

/// The hypotheses in scope and `extra`, read.
pub(super) fn read_context<'l>(cx: &mut Ctx, lib: &'l Lib, extra: &[Extra]) -> Result<Reader<'l>> {
    let mut reader = Reader {
        lib,
        facts: Vec::new(),
        disjunctions: Vec::new(),
        skipped: Vec::new(),
        waiting: Vec::new(),
        given: 0..0,
    };
    for level in 0..cx.level() {
        // In a case `cases` made, a hypothesis it has copied is read as its
        // latest copy only: the earlier ones say less (`cases.rs`).
        if cx.cases.is_some() && crate::cases::stale(cx, level) {
            continue;
        }
        if crate::spared_facts::left_out(cx, level) || lib.turned.borrow().contains(&level) {
            continue;
        }
        let name = cx
            .name_of_level(level)
            .map_or_else(|| cx.names[level].to_string(), str::to_string);
        // The fact of an `if` whose test was given no name, or of a guard
        // (`| n if n < 5`), has none to show.
        // Nor has what the left of an `&&` says on its right.
        let test = (cx.guard_written.iter()).any(|(guarded, _)| *guarded == level);
        let name = match name.as_str() {
            crate::check::TEST_FACT => "the `if`'s test".to_string(),
            "_" if test => "the `if`'s test".to_string(),
            "_" if cx.guard_facts.contains(&level) => "known here".to_string(),
            _ => name,
        };
        let proof = Term::Var(cx.level() - 1 - level);
        let ty = cx.types[level].clone();
        if cx.lets[level].is_some()
            && let Some(note) = waiting_note(cx, lib, &name, &ty)?
        {
            reader.waiting.push(note);
        }
        if let Some(note) = unknown_type_note(cx, &name, &ty)? {
            reader.waiting.push(note);
        }
        reader.read_unless_too_large(cx, proof, &ty, &name)?;
    }
    for (name, term, ty) in cx.visible_locals()? {
        if let Some(note) = unknown_type_note(cx, &name, &ty)? {
            reader.waiting.push(note);
        }
        reader.read_unless_too_large(cx, term, &ty, &name)?;
    }
    let first_given = reader.facts.len();
    for e in extra {
        let before = reader.facts.len() + reader.disjunctions.len();
        reader.read(cx, e.term.clone(), &e.ty, &e.name, 0)?;
        if reader.facts.len() + reader.disjunctions.len() == before {
            reader.waiting.push(format!(
                "`arithmetic` couldn't use {}: `{}` isn't an arithmetic fact it reads",
                e.written
                    .as_ref()
                    .map_or_else(|| e.name.clone(), |text| format!("listed fact `{text}`")),
                cx.show(&e.ty)
            ));
        }
    }
    reader.given = first_given..reader.facts.len();
    if lib.record_fields.get() {
        read_records(cx, &mut reader)?;
    }
    Ok(reader)
}

/// Whether a record in scope has a proof field `arithmetic` reads as a fact
/// ([`read_records`]): whether trying again with them could go differently.
pub(super) fn records_have_facts(cx: &mut Ctx, lib: &Lib) -> Result<bool> {
    let mut reader = Reader {
        lib,
        facts: Vec::new(),
        disjunctions: Vec::new(),
        skipped: Vec::new(),
        waiting: Vec::new(),
        given: 0..0,
    };
    read_records(cx, &mut reader)?;
    Ok(!reader.facts.is_empty() || !reader.disjunctions.is_empty())
}

/// Reads the proof fields of the records in scope into `reader`
/// ([`Reader::read_record`]), after everything written as a fact, and says
/// so in the failure's notes if [`RECORD_FACTS`] cut them short.
fn read_records(cx: &mut Ctx, reader: &mut Reader) -> Result<()> {
    let mut left = FieldsLeft {
        fields: RECORD_FACTS,
        cut: false,
    };
    for level in 0..cx.level() {
        if cx.cases.is_some() && crate::cases::stale(cx, level) {
            continue;
        }
        let name = cx
            .name_of_level(level)
            .map_or_else(|| cx.names[level].to_string(), str::to_string);
        let value = Term::Var(cx.level() - 1 - level);
        let ty = cx.types[level].clone();
        reader.read_record(cx, value, &ty, &name, 0, &mut left)?;
    }
    for (name, term, ty) in cx.visible_locals()? {
        reader.read_record(cx, term, &ty, &name, 0, &mut left)?;
    }
    if left.cut {
        reader.waiting.push(format!(
            "`arithmetic` read the first {RECORD_FACTS} proof fields of the records in scope and no more: name a field it needs (`let ok := weight.ok`) or list it (`arithmetic [weight.ok]`)"
        ));
    }
    Ok(())
}

/// How many proof fields of the records in scope one `arithmetic` reads
/// ([`Reader::read_record`]). A proof's context seldom has a dozen records;
/// the limit is for a generated one with hundreds, where reading them all
/// would cost more than the fields are likely to be worth.
pub(super) const RECORD_FACTS: usize = 64;

/// How many more proof fields [`Reader::read_record`] reads, and whether it
/// has met one past the last.
pub(super) struct FieldsLeft {
    pub(super) fields: usize,
    pub(super) cut: bool,
}

/// The evaluation steps a row of the search counts as, about what it costs.
const STEPS_PER_ROW: u64 = 10;

/// How far into records within records the proof fields are read: a
/// parcel's weight's bound, not further.
pub(super) const RECORD_DEPTH: usize = 2;

/// `name => body`, with `body` made with `name: p` in scope and `extra`
/// moved under the binder.
pub(super) fn assuming(
    cx: &mut Ctx,
    name: &str,
    p: &Value,
    extra: &[Extra],
    body: impl FnOnce(&mut Ctx, &[Extra]) -> Result<Term>,
) -> Result<Term> {
    let mut shifted = Vec::new();
    for e in extra {
        shifted.push(Extra {
            term: e.term.shift(&cx.g(), 1, 0)?,
            ty: e.ty.clone(),
            name: e.name.clone(),
            written: e.written.clone(),
        });
    }
    let mark = cx.mark();
    cx.bind_hidden(name.into(), p.clone());
    let made = body(cx, &shifted);
    cx.reset(mark);
    Ok(Term::Lam(
        name.into(),
        Icit::Explicit,
        Rc::new(made?),
        ProofMark::Unknown,
    ))
}

/// For each atom in `sizes`, by the law that says what it is and the law's
/// arguments, that law as a fact given by term, leaving out those already in
/// `extra`: `Int.natAbsDichotomy t` for the atom `Int.natAbs t`, and
/// `Int.toNatCases t` for `Int.toNat t`, `Nat.modCases x y` for a remainder
/// `x % y`. The first's type is
/// `(0 ≤ t ∧ (Int.natAbs t).toInt = t) ∨ (t < 0 ∧ (Int.natAbs t).toInt = 0 - t)`,
/// proved in std by cases on `t` (`OfNat n`: both sides are `byComputing`; `NegSucc
/// n`: likewise), so the kernel checks the fact like any lemma application.
pub(super) fn size_cases(
    cx: &mut Ctx,
    lib: &Lib,
    extra: &[Extra],
    sizes: &[(DefId, Vec<Value>)],
) -> Result<Vec<Extra>> {
    let mut known = Vec::new();
    for e in extra {
        known.push(cx.quote_or_written(&e.ty)?);
    }
    let mut made = Vec::new();
    for (law, of) in sizes {
        let args = (of.iter())
            .map(|t| both(cx, t))
            .collect::<Result<Vec<_>>>()?;
        let (term, ty) = lemma(cx, *law, &args)?;
        let quoted = cx.quote_or_written(&ty)?;
        if known.iter().any(|k| crate::matching::same(k, &quoted)) {
            continue;
        }
        known.push(quoted);
        let arguments = (of.iter())
            .map(|t| remainder::in_brackets(cx.show(t)))
            .collect::<Vec<_>>()
            .join(" ");
        let law = match *law {
            law if law == lib.to_nat_cases => "Int.toNatCases",
            law if law == lib.mod_cases => "Nat.modCases",
            _ => "Int.natAbsDichotomy",
        };
        made.push(Extra {
            term,
            ty,
            name: format!("`{law} {arguments}`"),
            written: None,
        });
    }
    Ok(made)
}

/// Proves a linear goal (or `Void`) from the facts `reader` read. `sizes`
/// gets the law and the argument `t` of each atom `Int.natAbs t`, and in the
/// further tries ([`knowing_products`]) of each `Int.toNat t` and `x % y`, for
/// [`size_cases`] should this fail.
///
/// A fact that holds a number too large for the search is left out where the
/// definition fails without ([`Checks::allowed_alone`]), and named if the proof
/// then fails; else it is an error (SW-3831).
///
/// [`Checks::allowed_alone`]: crate::further::Checks::allowed_alone
pub(super) fn linear_once(
    cx: &mut Ctx,
    lib: &Lib,
    goal: &Goal,
    expected: &Value,
    span: Span,
    reader: Reader,
    sizes: &mut Vec<(DefId, Vec<Value>)>,
) -> Result<Term> {
    let mut left_out = Vec::new();
    let result = linear(cx, lib, goal, expected, span, reader, sizes, &mut left_out);
    if left_out.is_empty() {
        return result;
    }
    let further = &cx.e.decl.further;
    further.tried(span, result.is_ok(), 0);
    result.map_err(|e| {
        if crate::undo::fatal(&e) {
            return e;
        }
        further.says_more(span);
        let names = (left_out.iter())
            .map(|name| in_ticks(name))
            .collect::<Vec<_>>()
            .join(", ");
        e.with_note(format!(
            "not used, since a number in it is too large for the search: {names}"
        ))
    })
}

/// A fact's name in a message: in backticks unless it has its own, or is a
/// phrase (`the `if`'s test`).
fn in_ticks(origin: &str) -> String {
    if origin.contains(['`', ' ']) {
        origin.to_string()
    } else {
        format!("`{origin}`")
    }
}

/// Leaves out the fact `origin`, or gives `error` where that isn't tried.
fn leave_out(
    cx: &Ctx,
    span: Span,
    origin: &str,
    error: Diagnostic,
    left_out: &mut Vec<String>,
) -> Result<()> {
    let total = crate::known_arms::steps(cx.e);
    if (cx.e.decl.further).allowed_alone(span, total, 0).is_none() {
        return Err(error.with_note(format!("the number is in {}", in_ticks(origin))));
    }
    if !left_out.iter().any(|name| name == origin) {
        left_out.push(origin.to_string());
    }
    Ok(())
}

/// [`quote_or_leave_out`] of a fact in scope, left out too if it is too large to
/// compute ([`crate::unread`]).
fn quote_unless_too_large(
    cx: &mut Ctx,
    lib: &Lib,
    quoter: &mut Quoter,
    fact: &Fact,
    span: Span,
    left_out: &mut Vec<String>,
) -> Result<Option<Sides>> {
    let named = (&fact.prop, Named::Text(&fact.origin));
    let quoted = read_fact(cx, named, Against::Goal, |cx| {
        quote_or_leave_out(cx, lib, quoter, fact, span, left_out)
    })?;
    Ok(quoted.flatten())
}

/// [`quote_fact`], with `fact` left out if a number in it is too large.
fn quote_or_leave_out(
    cx: &mut Ctx,
    lib: &Lib,
    quoter: &mut Quoter,
    fact: &Fact,
    span: Span,
    left_out: &mut Vec<String>,
) -> Result<Option<Sides>> {
    lib.too_large.set(false);
    match quote_fact(cx, lib, quoter, fact, span) {
        Err(e) if lib.too_large.get() => {
            leave_out(cx, span, &fact.origin, e, left_out)?;
            Ok(None)
        }
        quoted => quoted,
    }
}

/// [`linear_once`], with the names of the facts it left out in `left_out`.
#[allow(clippy::too_many_arguments)]
fn linear(
    cx: &mut Ctx,
    lib: &Lib,
    goal: &Goal,
    expected: &Value,
    span: Span,
    reader: Reader,
    sizes: &mut Vec<(DefId, Vec<Value>)>,
    left_out: &mut Vec<String>,
) -> Result<Term> {
    let mut quoter = Quoter::default();
    let unknown = |what: &str| {
        Diagnostic::error("E-ARITHMETIC", "`arithmetic` needs to know the goal")
            .with_label(span, format!("{what} still has unknowns the compiler hasn't worked out"))
            .with_note("give the missing arguments, or a type annotation, so the goal is known before `arithmetic`")
    };
    let sides = match goal {
        Goal::Le(a, b) | Goal::Eq(a, b) => {
            let a = quoter
                .quote(cx, lib, a, span)?
                .map_err(|_| unknown("the goal"))?;
            let b = quoter
                .quote(cx, lib, b, span)?
                .map_err(|_| unknown("the goal"))?;
            Some(Sides::Nat(a, b))
        }
        Goal::ILe(a, b)
        | Goal::ILt(a, b)
        | Goal::INotLe(a, b)
        | Goal::INotLt(a, b)
        | Goal::IEq(a, b) => {
            let a = quoter
                .quote_int(cx, lib, a, span)?
                .map_err(|_| unknown("the goal"))?;
            let b = quoter
                .quote_int(cx, lib, b, span)?
                .map_err(|_| unknown("the goal"))?;
            Some(Sides::Int(a, b))
        }
        Goal::Void => None,
    };
    let mut quoted: Vec<Quoted> = Vec::new();
    for (i, fact) in reader.facts.into_iter().enumerate() {
        let sides = match reader.given.contains(&i) {
            true => quote_or_leave_out(cx, lib, &mut quoter, &fact, span, left_out)?,
            false => quote_unless_too_large(cx, lib, &mut quoter, &fact, span, left_out)?,
        };
        if let Some(sides) = sides {
            quoted.push(Quoted {
                fact,
                t: None,
                sides,
            });
        }
    }
    // What each division or `Fin.toNat` atom is: on `Nat`, `q = x / k` has
    // `q * k ≤ x` and `x < (q + 1) * k`; on `Int`, `x / k` and `x % k` have
    // `k * (x / k) + x % k = x`, `0 ≤ x % k` and `x % k < |k|`; a `Fin.toNat`
    // has its bound and, over `Fin.ofNatLt`, its value. Quoting these may
    // find more atoms and divisions.
    let (mut next_division, mut next_int_division, mut next_fin) = (0, 0, 0);
    let mut next_product = 0;
    loop {
        let facts = if next_division < quoter.divisions.len() {
            let division = quoter.divisions[next_division].clone();
            next_division += 1;
            division_facts(cx, lib, &quoter, &division)?
        } else if next_int_division < quoter.int_divisions.len() {
            let division = quoter.int_divisions[next_int_division].clone();
            next_int_division += 1;
            int_division_facts(cx, lib, &division)?
        } else if next_fin < quoter.atoms.len() {
            let value = quoter.atoms[next_fin].value.clone();
            next_fin += 1;
            match &lib.fins {
                Some(fins) => fin_facts(cx, lib, &value, fins)?,
                None => Vec::new(),
            }
        } else if lib.products.get() != Products::Atoms && next_product < quoter.products.len() {
            let (_, x, y, int) = quoter.products[next_product].clone();
            next_product += 1;
            let mut facts = match lib.products.get() {
                Products::Multiples | Products::Remainders => {
                    scaled_facts(cx, lib, &quoter, &x, &y, int)?
                }
                _ => Vec::new(),
            };
            if !int {
                facts.extend(quotient_facts(cx, lib, &quoter, &x, &y)?);
            }
            facts
        } else {
            break;
        };
        for fact in facts {
            if let Some(sides) = quote_or_leave_out(cx, lib, &mut quoter, &fact, span, left_out)? {
                quoted.push(Quoted {
                    fact,
                    t: None,
                    sides,
                });
            }
        }
    }
    for atom in &quoter.atoms {
        if let Some([t]) = call_args(&atom.value, lib.nat_abs).as_deref() {
            sizes.push((lib.nat_abs_dichotomy, vec![t.clone()]));
        } else if lib.products.get() != Products::Atoms
            && let Some([t]) = call_args(&atom.value, lib.to_nat).as_deref()
        {
            sizes.push((lib.to_nat_cases, vec![t.clone()]));
        }
    }
    if lib.products.get() == Products::Remainders {
        let remainders = remainder::remainders(cx, lib, &quoter)?;
        sizes.extend(remainders.into_iter().map(|of| (lib.mod_cases, of)));
    }
    // What each operation atom is, proved by `byComputing`: the environment holds
    // the atom's own term.
    for op in quoter.ops.clone() {
        let atom = &quoter.atoms[op.t];
        let nat = Rc::new(Value::Data(lib.nat, Vec::new().into()));
        let prop = Value::Eq(
            nat.into(),
            Rc::new(atom.value.clone()).into(),
            Rc::new(atom.value.clone()).into(),
        );
        let fact = Fact {
            kind: Kind::Op(op.kind),
            int: false,
            a: atom.value.clone(),
            b: atom.value.clone(),
            proof: Term::Refl,
            prop,
            origin: format!("what `{}` is", atom_name(cx, &quoter, op.t)),
        };
        quoted.push(Quoted {
            fact,
            t: Some(NTerm::var(op.t)),
            sides: Sides::Nat(op.a, op.b),
        });
    }
    // `x * y` and `y * x` are two atoms, related by `Nat.mulComm x y` (or
    // `Int.mulComm`).
    for (k, (i, x, y, int)) in quoter.products.iter().enumerate() {
        let (tx, ty) = (cx.quote_or_written(x)?, cx.quote_or_written(y)?);
        for (j, x2, y2, int2) in &quoter.products[k + 1..] {
            let same = crate::matching::same;
            if int != int2
                || !(same(&tx, &cx.quote_or_written(y2)?) && same(&ty, &cx.quote_or_written(x2)?))
            {
                continue;
            }
            let (which, name) = if *int {
                (lib.int_mul_comm, "Int.mulComm")
            } else {
                (lib.mul_comm, "Nat.mulComm")
            };
            let (proof, prop) = lemma(cx, which, &[both(cx, x)?, both(cx, y)?])?;
            let fact = Fact {
                kind: Kind::Eq,
                int: *int,
                a: quoter.atoms[*i].value.clone(),
                b: quoter.atoms[*j].value.clone(),
                proof,
                prop,
                origin: format!("`{name} {} {}`", cx.show(x), cx.show(y)),
            };
            let sides = if *int {
                Sides::Int(ITerm::var(*i), ITerm::var(*j))
            } else {
                Sides::Nat(NTerm::var(*i), NTerm::var(*j))
            };
            quoted.push(Quoted {
                fact,
                t: None,
                sides,
            });
        }
    }
    let n = quoter.atoms.len();
    let too_large = || {
        Diagnostic::error(
            "E-ARITHMETIC",
            "`arithmetic` can't handle numbers this large",
        )
        .with_label(
            span,
            "a number in the goal or a fact is too large for the search",
        )
    };
    let mut fitting = Vec::with_capacity(quoted.len());
    for q in quoted {
        if q.rows(n).is_some() && q.cases(n).is_some() {
            fitting.push(q);
        } else {
            leave_out(cx, span, &q.fact.origin, too_large(), left_out)?;
        }
    }
    let mut quoted = fitting;
    // The facts' rows, flattened, and which fact each comes from.
    let mut rows: Vec<(Source, Row)> = Vec::new();
    let mut fact_of_row: Vec<(usize, usize)> = Vec::new();
    for (f, q) in quoted.iter().enumerate() {
        for (offset, row) in q.rows(n).ok_or_else(too_large)?.into_iter().enumerate() {
            rows.push((Source::Input(rows.len()), row));
            fact_of_row.push((f, offset));
        }
    }
    let mut cases: Vec<Case> = Vec::new();
    for (f, q) in quoted.iter().enumerate() {
        if let Some((left, right)) = q.cases(n).ok_or_else(too_large)? {
            cases.push(Case {
                fact: f,
                left,
                right,
            });
        }
    }
    let ints: Vec<bool> = quoter.atoms.iter().map(|a| a.int).collect();
    let mut certs: Vec<Cert> = Vec::new();
    // The facts of the arms ([`arm_facts`]) go after this many others.
    let stated = quoted.len();
    for neg in negations(goal, sides.as_ref(), n).ok_or_else(too_large)? {
        let mut problem_rows = rows.clone();
        if let Some(neg) = &neg {
            problem_rows.push((Source::NegGoal, neg.clone()));
        }
        let mut problem = Problem {
            n,
            rows: problem_rows,
            cases: cases.clone(),
            ints: ints.clone(),
        };
        let made = std::cell::Cell::new(0);
        let limits = search::Limits {
            chains: lib.chains.get(),
            ..lib.limits
        };
        let refuted = search::refute_counted(&problem, limits, &made);
        if matches!(refuted, Err(search::Failure::Depth)) {
            lib.too_deep.set(true);
        }
        if matches!(
            refuted,
            Err(search::Failure::Depth | search::Failure::Budget)
        ) {
            lib.cut_short.set(true);
        }
        // The rows cost no evaluation steps, and each case split searches
        // again: with the records' facts, they count towards the limit that
        // try has ([`super::with_records`]).
        if lib.record_fields.get() {
            (cx.g().machine.budget).spend(made.get() as u64 * STEPS_PER_ROW)?;
        }
        // Harder searches only after the first has failed, so that every
        // proof it finds stays as it is; out of depth, only once chains have
        // failed too ([`super::prove_with_chains`]).
        let (rational, gave_up) = match &refuted {
            Err(search::Failure::Rational(_)) => (true, true),
            Err(search::Failure::Integer(_)) => (false, true),
            Err(search::Failure::Depth) => (limits.chains, limits.chains),
            _ => (false, false),
        };
        let again = |problem: &Problem| {
            search::refute_counted(problem, limits.settling(), &std::cell::Cell::new(0))
        };
        let mut refuted = refuted;
        let mut arms_left_out = Vec::new();
        if rational && !quoter.divisions.is_empty() {
            refuted = again(&problem).or(refuted);
        }
        if gave_up && refuted.is_err() && lib.arms {
            if quoted.len() == stated {
                let facts = arm_facts(cx, lib, &quoter)?;
                // In the `t` of a `cases`, a failure tells it to go on
                // splitting, so these wait for its last tries.
                let left = !facts.is_empty()
                    && (crate::cases::left_to_last_try(cx)
                        || match &lib.auto_goal {
                            Some(goal) => crate::literal_facts::proves(cx, goal)?,
                            None => false,
                        });
                if !left {
                    quoted.extend(facts);
                }
            }
            for (f, q) in quoted.iter().enumerate().skip(stated) {
                if let Some((left, right)) = q.cases(n).ok_or_else(too_large)? {
                    problem.cases.push(Case {
                        fact: f,
                        left,
                        right,
                    });
                }
            }
            if quoted.len() > stated {
                let mut found = again(&problem);
                // In a further try, more of the arms, once it found nothing
                // with as many as before.
                if lib.products.get() != Products::Atoms
                    && matches!(found, Err(search::Failure::Budget | search::Failure::Depth))
                {
                    let made = std::cell::Cell::new(0);
                    found = search::refute_counted(&problem, limits.long_settling(), &made);
                }
                match found {
                    Err(search::Failure::Budget | search::Failure::Depth) => {
                        lib.cut_short.set(true);
                        lib.met.set(Met {
                            long_match: true,
                            ..lib.met.get()
                        });
                        arms_left_out = quoted.split_off(stated);
                    }
                    // Proved, or a model that agrees with the arms' facts.
                    better => refuted = better,
                }
            }
        }
        match refuted {
            Ok(cert) => {
                if !search::replay(&problem, &cert) {
                    return Err(internal(
                        span,
                        "the search's certificate doesn't replay".into(),
                    ));
                }
                certs.push(cert);
            }
            Err(failure) => {
                remainder::note_products(cx, lib, &quoter);
                let what = if neg.is_some() {
                    "the facts and the goal's negation"
                } else {
                    "the facts"
                };
                // Shown only now: a goal can be large to print, and most
                // calls succeed.
                let shown = show_goal(cx, &quoter, goal, sides.as_ref(), expected);
                let error = failed(
                    cx,
                    &shown,
                    what,
                    &quoted,
                    &arms_left_out,
                    &quoter,
                    &reader.skipped,
                    &reader.waiting,
                    &failure,
                    sides.as_ref(),
                    lib.alone.get(),
                    span,
                );
                return Err(crate::silent::noted(cx, "arithmetic", expected, error));
            }
        }
    }
    // Arms' facts have no rows, so a certificate uses one only as cases.
    let mut split_on = BTreeSet::new();
    for cert in &certs {
        used_inputs(
            cert,
            &mut BTreeSet::new(),
            &mut split_on,
            &mut BTreeSet::new(),
        );
    }
    for &f in split_on.range(stated..) {
        let prop = quoted[f].fact.prop.clone();
        let Some(proof) = crate::literal_facts::prove(cx, &prop)? else {
            return Err(internal(
                span,
                format!("no proof of `{}`, a fact of the arm", cx.show(&prop)),
            ));
        };
        quoted[f].fact.proof = proof;
    }
    emit(
        cx,
        lib,
        goal,
        expected,
        sides,
        &quoted,
        &fact_of_row,
        &quoter,
        &certs,
        span,
    )
}

/// What the `match` arms around the proof say the `Nat` atoms are not:
/// after `| 10 => …`, the `n` of a catch-all arm is marked apart from 10
/// (docs/proposals/catch-all-facts.md). There is no hypothesis to read, only
/// the mark. The proofs are left as `rfl` stand-ins: the search doesn't look
/// at them, and most searches with such facts fail, so only the ones a
/// certificate uses are made (`literal_facts::prove`).
fn arm_facts(cx: &Ctx, lib: &Lib, quoter: &Quoter) -> Result<Vec<Quoted>> {
    let g = cx.g();
    let mut facts = Vec::new();
    for (i, atom) in quoter.atoms.iter().enumerate() {
        if atom.int {
            continue;
        }
        for k in stitchwort_core::value::apart_of(&atom.value)
            .numbers(&g)
            .iter()
        {
            let nat = Value::Data(lib.nat, Vec::new().into());
            let literal = Value::Nat(Rc::new(k.clone()));
            let equal = values_equal(&nat, &atom.value, &literal);
            let prop = Term::app(Term::Def(lib.not), cx.quote_folded(&equal)?);
            facts.push(Quoted {
                fact: Fact {
                    kind: Kind::Ne,
                    int: false,
                    a: atom.value.clone(),
                    b: literal,
                    proof: Term::Refl,
                    prop: cx.eval(&prop)?,
                    origin: "the arms above".to_string(),
                },
                t: None,
                sides: Sides::Nat(NTerm::var(i), NTerm::lit(k.clone())),
            });
        }
    }
    Ok(facts)
}

/// The facts saying what `x / k` and `x % k` are on `Int`, for a number `k`
/// other than 0, from `Int.divAddMod x k`, `Int.modNonneg x k` and
/// `Int.modLtAbs x k`. The last two take `k ≠ 0`, by `Int.neZeroOfNatAbs k
/// rfl`.
pub(super) fn int_division_facts(cx: &Ctx, lib: &Lib, division: &IntDivision) -> Result<Vec<Fact>> {
    let numerator = both(cx, &division.numerator)?;
    let divisor = both(cx, &division.divisor)?;
    let (nonzero, _) = lemma(
        cx,
        lib.int_ne_zero,
        &[divisor.clone(), (Term::Refl, Value::Refl)],
    )?;
    let nonzero = (nonzero.clone(), cx.eval(&nonzero)?);
    let law = [numerator.clone(), divisor.clone()];
    let bounds = [numerator, divisor, nonzero];
    let origin = format!(
        "what `{} / {}` and `{} % {}` are",
        cx.show(&division.numerator),
        cx.show(&division.divisor),
        cx.show(&division.numerator),
        cx.show(&division.divisor)
    );
    let mut reader = Reader {
        lib,
        facts: Vec::new(),
        disjunctions: Vec::new(),
        skipped: Vec::new(),
        waiting: Vec::new(),
        given: 0..0,
    };
    for (which, args) in [
        (lib.int_div_add_mod, &law[..]),
        (lib.int_mod_nonneg, &bounds[..]),
        (lib.int_mod_lt_abs, &bounds[..]),
    ] {
        let (proof, prop) = lemma(cx, which, args)?;
        reader.read(cx, proof, &prop, &origin, 0)?;
    }
    Ok(reader.facts)
}

/// The facts a `Fin.toNat` atom gives (`Fin/Fin.sw`): for `Fin.toNat i`
/// with `i: Fin k`, `Fin.toNat i < k` (`Fin.toNatLt`), and when `i` is
/// `Fin.ofNatLt n j h`, `Fin.toNat i = j` (`Fin.toNatOfNatLt`). Both lemmas
/// are std theorems, so the kernel checks the facts like any hypothesis.
pub(super) fn fin_facts(cx: &Ctx, lib: &Lib, value: &Value, fins: &Fins) -> Result<Vec<Fact>> {
    let to_nat = call_args(value, fins.to_nat);
    let Some([k, i]) = to_nat.as_deref() else {
        return Ok(Vec::new());
    };
    let mut reader = Reader {
        lib,
        facts: Vec::new(),
        disjunctions: Vec::new(),
        skipped: Vec::new(),
        waiting: Vec::new(),
        given: 0..0,
    };
    let (proof, prop) = lemma(cx, fins.to_nat_lt, &[both(cx, k)?, both(cx, i)?])?;
    reader.read(
        cx,
        proof,
        &prop,
        &format!("`Fin.toNatLt` for `{}`", cx.show(value)),
        0,
    )?;
    let of_nat_lt = call_args(i, fins.of_nat_lt);
    if let Some([n, j, h]) = of_nat_lt.as_deref() {
        let (proof, prop) = lemma(
            cx,
            fins.to_nat_of_nat_lt,
            &[both(cx, n)?, both(cx, j)?, both(cx, h)?],
        )?;
        reader.read(
            cx,
            proof,
            &prop,
            &format!("`Fin.toNatOfNatLt` for `{}`", cx.show(value)),
            0,
        )?;
    }
    Ok(reader.facts)
}

/// The facts saying what `division`'s atom `q = x / k` is, from
/// `Nat.divFuelLe x x k` and `Nat.divFuelBound x x k`, or for `k = 0` from
/// `Nat.divFuelZero`.
pub(super) fn division_facts(
    cx: &Ctx,
    lib: &Lib,
    quoter: &Quoter,
    division: &Division,
) -> Result<Vec<Fact>> {
    let number = |k: BigUint| (nat_term(k.clone()), Value::Nat(Rc::new(k)));
    let numerator = both(cx, &division.numerator)?;
    let fuel = both(cx, &division.fuel)?;
    let origin = format!("what `{}` is", atom_name(cx, quoter, division.q));
    let mut reader = Reader {
        lib,
        facts: Vec::new(),
        disjunctions: Vec::new(),
        skipped: Vec::new(),
        waiting: Vec::new(),
        given: 0..0,
    };
    // `x / 0`: the atom is `Nat.divFuel f x 0`, and `Nat.divFuelZero f x`
    // proves it is 0 (by cases on the fuel `f`: `Nat.divFuel 0 x 0` is 0,
    // and `Nat.divFuel (f + 1) x 0` takes a `Nat.divStep` that stops at the
    // divisor 0). Then `x % 0`, which computes to `x - (x / 0) * 0`, is `x`.
    if division.divisor == BigUint::default() {
        let (proof, prop) = lemma(cx, lib.div_fuel_zero, &[fuel, numerator])?;
        reader.read(cx, proof, &prop, &origin, 0)?;
        return Ok(reader.facts);
    }
    let divisor = number(division.divisor.clone());
    let low = lemma(
        cx,
        lib.div_fuel_le,
        &[fuel.clone(), numerator.clone(), divisor.clone()],
    )?;
    let nonzero = lemma(cx, lib.succ_not_zero, &[number(&division.divisor - 1u32)])?;
    // The bound needs the fuel to be enough, `numerator <= fuel`: by
    // `Nat.leRefl` when they're the same, and by `Nat.leAddLeft k x` when the
    // fuel is `k` more (`n + 1 <= n + 2` computes to `n <= 1 + n`).
    // Otherwise only the lower bound is a fact.
    let same = crate::matching::same;
    let enough_fuel = if same(
        &cx.quote_or_written(&division.numerator)?,
        &cx.quote_or_written(&division.fuel)?,
    ) {
        Some(lemma(cx, lib.le_refl, std::slice::from_ref(&numerator))?)
    } else {
        let (k, base) = stitchwort_core::native::view(&cx.g(), &division.numerator)?;
        let (k_fuel, base_fuel) = stitchwort_core::native::view(&cx.g(), &division.fuel)?;
        match (base, base_fuel) {
            (Some(base), Some(base_fuel))
                if k_fuel >= k
                    && same(
                        &cx.quote_or_written(&base)?,
                        &cx.quote_or_written(&base_fuel)?,
                    ) =>
            {
                let more = number(&k_fuel - &k);
                Some(lemma(cx, lib.le_add_left, &[more, both(cx, &base)?])?)
            }
            _ => None,
        }
    };
    let high = match enough_fuel {
        Some(enough_fuel) => Some(lemma(
            cx,
            lib.div_fuel_bound,
            &[fuel, numerator, divisor, nonzero, enough_fuel],
        )?),
        None => None,
    };
    for (proof, prop) in std::iter::once(low).chain(high) {
        reader.read(cx, proof, &prop, &origin, 0)?;
    }
    Ok(reader.facts)
}

//! `algebra` (docs/syntax.md, "algebra"; docs/proposals/proof-automation.md
//! §6.2): a proof of an equation between `Nat`s, `Int`s or numbers of a
//! commutative ring (docs/proposals/ring-algebra.md) whose two sides are
//! equal as polynomials in their atoms.
//!
//! ```text
//! ring               -- a = b
//! ring [h1, h2]      -- a = b, given h1: l1 = r1 and h2: l2 = r2
//! ring [4 * h1, -h2] -- with coefficients: any `Nat` or `Int` expression
//! ```
//!
//! The proof is an application of a theorem from `Std.Ring`
//! (std/Ring/Sound.sw):
//!
//! ```text
//! Std.Ring.proveNat (MkEnv [nat atoms] [int atoms]) a b rfl
//! Std.Ring.proveNatWith env a b [MkPair l1 r1, …] rfl (Both h1 (… Trivial))
//! ```
//!
//! (and `proveInt`, `proveIntWith` at `Int`; at any other type with a
//! `CommutativeRing` instance, `Std.Ring.prove [a] [ring] (MkREnv [nat atoms]
//! [atoms]) a b rfl` and `proveWith`, std/Ring/Generic.sw), where `a` and `b` are the goal's
//! sides as syntax over numbered atoms, and `byComputing` is the kernel running the
//! library's normaliser on both and finding the same normal form. With
//! hypotheses, the sides checked are `a + (r1 + …)` and `b + (l1 + …)`, and
//! the theorem cancels the two sums. A hypothesis with a coefficient `c` is
//! passed as `c * l = c * r` (`Std.Ring.scaleNat`, `scaleInt`) and one with a
//! `-` turned round (`Std.Ring.flipNat`, `flipInt`), so the check is that
//! `a - b` is the combination `Σ cᵢ (lᵢ - rᵢ)`. Nothing here is trusted: a
//! mistake is a type error.
//!
//! **Reading** follows the value, as `arithmetic`'s does, so the syntax's meaning
//! computes to exactly the side it reads: a number is `NNum`, `k + x` (what
//! `Succ` makes) is `NSucc` or `NAdd (NNum k)`, a stuck `a + b` or `a * b` is
//! `NAdd` or `NMul`; at `Int`, `Int.add`, `Int.mul`, `Int.neg` and `Int.sub`
//! are `ZAdd`, `ZMul`, `ZNeg` and `ZSub`, and `OfNat e` and `NegSucc e` read
//! `e` as a `Nat` side. A call that is kept folded (docs/proposals/folded-calls.md)
//! is read as what it unfolds to when that is arithmetic (`Nat.pow x 2`,
//! `Nat.toInt n`, `writeTimes k b (Succ n)`), and is otherwise an atom
//! written as the call (`multiplier k n`, `Nat.pow 10 k`). Anything else is an
//! atom: two subterms are one atom if they're the same term, or if a bounded
//! conversion check says so. In a commutative ring, the interfaces' methods
//! at the ring's own dictionaries (`Add.add`, `Mul.one`,
//! `CommutativeRing.pow x 3`, …) and `Mod n`'s and `Rat`'s functions (`Mod.add`,
//! `Mod.ofNat`, …) are read where they are calls, before anything unfolds:
//! `Mod.add x y` unfolds to a record.
//!
//! **Truncated subtraction** is an atom. Where the sides differ, a `Nat` `a - b`
//! with `a = c + b` as polynomials is replaced by `c`: the equation
//! `a - b = c` (`Std.Ring.subNat`) is added as a hypothesis, with the
//! coefficient that makes up the difference (`subtractions`).
//!
//! **Checking** happens here first, with the same normal form computed in
//! Rust, so a failure can show both normal forms and their difference over
//! the atoms by name (`E-ALGEBRA`). On success the term is checked here the way
//! the kernel will (the library's normal forms convert, and the theorem's
//! statement is the goal), so a bug is reported as an internal error naming
//! `algebra`.

use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::LazyLock;

use num_bigint::{BigInt, BigUint, Sign};
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Elim, Head, force};
use stitchwort_core::{DataId, DefId, Icit, Term, Value};
use stitchwort_syntax::ast::{self, Expr};
use stitchwort_syntax::{Diagnostic, Span};

use crate::Global;
use crate::check::{Ctx, Result, builtin_ctor, builtin_data, builtin_def, check};
use crate::term_util::apps;

/// The library names the emitted proofs use: the pre-pass loads their files
/// wherever `algebra` is written (`module.rs`, `free_names`).
const LIBRARY: &[&str] = &[
    "Std.Ring.proveNat",
    "Std.Ring.proveInt",
    "Std.Ring.proveNatWith",
    "Std.Ring.proveIntWith",
    "Std.Ring.NExpr.poly",
    "Std.Ring.ZExpr.poly",
];

pub(crate) static LIBRARY_NAMES: LazyLock<Vec<ast::Name>> = LazyLock::new(|| names(LIBRARY));

/// The names `algebra` at a type with a `CommutativeRing` instance uses
/// (std/Ring/Generic.sw). A program loads them wherever `algebra` is
/// written; a library file gets them as an edge of its own in the library
/// index ([`INSTANCE_NAMES`]), unless that would be a cycle, since the
/// interface's instances are built on files that use `algebra`
/// ([`crate::module::RING_MARKER`]).
const GENERIC: &[&str] = &[
    "Std.CommutativeRing",
    "Std.Ring.prove",
    "Std.Ring.proveWith",
    "Std.Ring.RExpr.poly",
    "Std.Ring.flipIn",
    "Std.Ring.scaleIn",
];

pub(crate) static GENERIC_NAMES: LazyLock<Vec<ast::Name>> = LazyLock::new(|| names(GENERIC));

/// The `CommutativeRing` instances other than `Int`'s, by name. A library
/// file that writes `algebra` and is built on the file of one of these
/// loads std/Ring/Generic.sw too ([`crate::library::LibraryIndex`]), so it
/// can use `algebra` at that type. A new instance is listed here.
pub(crate) const INSTANCE_NAMES: &[&str] =
    &["Std.Rat.instCommutativeRing", "Std.Mod.instCommutativeRing"];

fn names(texts: &[&str]) -> Vec<ast::Name> {
    texts
        .iter()
        .map(|text| ast::Name {
            text: (*text).to_string(),
            span: Span::NOWHERE,
        })
        .collect()
}

/// `algebra` where nothing says what it should prove.
pub(crate) fn no_goal(_cx: &Ctx, expr: &Expr) -> Diagnostic {
    Diagnostic::error("E-ALGEBRA", "`algebra` needs to know what it proves")
        .with_label(expr.span(), "the expected type isn't known here")
        .with_note("give it a type: `(algebra: a * (b + c) = a * b + a * c)`")
}

/// `algebra` against the goal `expected`. Outside a split of a `cases`, one
/// that fails while the goal holds an unknown the declaration will still
/// settle waits for it, whole, and tries again, as `rewrite` and `cases`
/// do (`queue::tactic_or_wait`; stage 7, rule 2, in
/// docs/proposals/postponement.md). Inside a split it runs as before, as
/// `cases` does there.
pub(crate) fn check_ring(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    if cx.cases.is_some() {
        return counted_ring(cx, expr, expected);
    }
    crate::queue::tactic_or_wait(cx, expr, expected, counted_ring)
}

/// `algebra`, counted where the goal holds an unknown the declaration will
/// still settle (`queue::counted_search`).
fn counted_ring(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    crate::queue::counted_search(cx, expected, crate::queue::Search::Ring, |cx| {
        ring_goal(cx, expr, expected)
    })
}

/// [`check_ring`]'s `algebra` itself.
fn ring_goal(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let Expr::Ring { facts, span } = expr else {
        unreachable!("only called on `algebra`")
    };
    let span = *span;
    let lib = Lib::new(cx, span)?;
    let goal = force(&cx.g(), expected.clone())?;
    let not_equation = |cx: &Ctx| {
        Diagnostic::error(
            "E-ALGEBRA",
            format!("`algebra` can't prove `{}`", cx.show(expected)),
        )
        .with_label(
            span,
            "this goal isn't an equation between `Nat`s, `Int`s or numbers of a commutative ring",
        )
        .with_note(
            "`algebra` proves `a = b` where `a` and `b` are `Nat`s, `Int`s, `Mod n`s, or values of a type with a `CommutativeRing` instance, built from `+`, `*`, numbers and atoms (and `-` except at `Nat`) that are equal as polynomials",
        )
    };
    let Some((sort, goal_ty, l, r)) = equation(cx, &lib, &goal)? else {
        return Err(not_equation(cx));
    };
    let mut reader = Reader::default();
    if sort == Sort::Ring {
        let Some(generic) = &lib.generic else {
            return Err(not_equation(cx).with_note(
                "in a library file, `algebra` at this type needs `Std.Ring.prove` loaded (std/Ring/Generic.sw)",
            ));
        };
        match ring_instance(cx, generic, &goal_ty)? {
            Some(dict) => {
                reader.ring = Some(RingAt::new(cx, generic, &goal_ty, dict)?);
            }
            None => {
                return Err(not_equation(cx).with_note(format!(
                    "`{}` has no `CommutativeRing` instance: one gives it `algebra`, with the laws that multiplying commutes (`mulComm`) and distributes over adding (`mulAdd`), and its `ofNat` and `pow` (std/Ring/CommutativeRing.sw)",
                    cx.show(&goal_ty)
                )));
            }
        }
    }
    // Each entry is a sum of terms `c * h` (docs/syntax.md, algebra); a term
    // with a `-` written in its entry is used as written, the others either
    // way round.
    let mut hyps: Vec<Hyp> = Vec::new();
    let mut free: Vec<bool> = Vec::new();
    for fact in facts {
        let mut terms = Vec::new();
        let mut minus = false;
        split_fact(fact, false, Vec::new(), &mut minus, &mut terms);
        for term in terms {
            let (proof, ty) = crate::Elaborator::settled_fact(cx, term.proof)?;
            let forced = force(&cx.g(), ty.clone())?;
            let same_type = match equation(cx, &lib, &forced)? {
                Some((s, hty, hl, hr)) if s == sort => {
                    (sort != Sort::Ring || cx.unify(&hty, &goal_ty)?).then_some((hl, hr))
                }
                _ => None,
            };
            let (hl, hr) = match same_type {
                Some(sides) => sides,
                None => {
                    let name = match sort {
                        Sort::Ring => cx.show(&goal_ty),
                        _ => sort.name().to_string(),
                    };
                    if coefficient_after(cx, &lib, sort, &goal_ty, &term) {
                        return Err(Diagnostic::error(
                            "E-ALGEBRA",
                            "`algebra` takes the coefficient before its hypothesis: `c * h`",
                        )
                        .with_label(
                            term.proof.span(),
                            "this number is the coefficient; the equation it scales goes before it",
                        )
                        .with_note("write `algebra [c * h]`, not `algebra [h * c]`"));
                    }
                    let mut d = Diagnostic::error(
                        "E-ALGEBRA",
                        format!(
                            "`algebra` takes equations between `{name}`s, and this is `{}`",
                            cx.show(&ty)
                        ),
                    )
                    .with_label(term.proof.span(), "not an equation of the goal's type")
                    .with_note(format!(
                        "each hypothesis of `algebra [h1, h2]` proves `l = r` between `{name}`s, like the goal"
                    ));
                    if !term.coefficients.is_empty() {
                        d = d.with_note("a coefficient goes before its hypothesis: `c * h`");
                    }
                    return Err(d);
                }
            };
            let mut h = Hyp {
                proof,
                ty,
                l: hl,
                r: hr,
                span: term.proof.span(),
            };
            if term.negative {
                h = flipped(cx, &lib, sort, &reader, h)?;
            }
            if !term.coefficients.is_empty() {
                h = scaled(cx, &lib, sort, &reader, &term.coefficients, h)?;
            }
            hyps.push(h);
            free.push(!minus);
        }
    }

    // Reading products unfolded as products is only for a smaller proof.
    // Such a reading fails to match its goal only where `Nat.add` doesn't
    // yet compute `m + 0` to `m` (rule R3, core/src/nat_add.rs, off until
    // the prelude binds `Nat.addSucc`), which a last copy's product needs
    // (`SumEnd::Copy`). Then everything the first reading did is undone and
    // the sides are read again as sums, as before products were read; the
    // facts are elaborated once, before either.
    let snapshot = crate::undo::Snapshot::take(cx);
    let first = Reader {
        ring: reader.ring.clone(),
        products: true,
        ..Reader::default()
    };
    match read_and_prove(
        cx,
        &lib,
        sort,
        expected,
        span,
        (&l, &r),
        hyps.clone(),
        &free,
        first,
    ) {
        Err(d) if d.kind == stitchwort_syntax::Kind::WrongProof => {
            snapshot.restore(cx);
            read_and_prove(
                cx,
                &lib,
                sort,
                expected,
                span,
                (&l, &r),
                hyps,
                &free,
                reader,
            )
        }
        result => result,
    }
}

/// The sides `l` and `r` of the goal and the facts' sides read with
/// `reader`, compared as polynomials, and the proof made from them.
#[allow(clippy::too_many_arguments)]
fn read_and_prove(
    cx: &mut Ctx,
    lib: &Lib,
    sort: Sort,
    expected: &Value,
    span: Span,
    (l, r): (&Value, &Value),
    hyps: Vec<Hyp>,
    free: &[bool],
    mut reader: Reader,
) -> Result<Term> {
    let unknown = |cx: &Ctx| {
        Diagnostic::error(
            "E-ALGEBRA",
            format!("`algebra` needs to know the goal `{}`", cx.show(expected)),
        )
        .with_label(span, "part of the goal's arithmetic isn't known yet")
        .with_note("give the missing parts, for example with a type on a `let` or an argument")
    };
    let Ok(a) = reader.read(cx, lib, sort, l)? else {
        return Err(unknown(cx));
    };
    let Ok(b) = reader.read(cx, lib, sort, r)? else {
        return Err(unknown(cx));
    };
    let mut sides = Vec::new();
    for h in &hyps {
        let (Ok(hl), Ok(hr)) = (
            reader.read(cx, lib, sort, &h.l)?,
            reader.read(cx, lib, sort, &h.r)?,
        ) else {
            return Err(Diagnostic::error(
                "E-ALGEBRA",
                format!(
                    "`algebra` needs to know the hypothesis `{}`",
                    cx.show(&h.ty)
                ),
            )
            .with_label(h.span, "part of this equation isn't known yet"));
        };
        sides.push((hl, hr));
    }

    // The sides checked: with hypotheses, `a + (r1 + …)` and `b + (l1 + …)`.
    // A hypothesis written without a `-` may be needed either way round
    // (`l = r` or `r = l`), so with a few of them every orientation is tried,
    // as polynomials.
    let (pa, pb) = (a.poly(), b.poly());
    let hyp_polys: Vec<(Poly, Poly)> = sides.iter().map(|(l, r)| (l.poly(), r.poly())).collect();
    let free: Vec<usize> = (0..hyps.len()).filter(|&i| free[i]).collect();
    let flipped_at = |flips: u32, i: usize| {
        free.iter()
            .position(|&f| f == i)
            .is_some_and(|k| flips & (1 << k) != 0)
    };
    let checked = |flips: u32| -> (Poly, Poly) {
        hyp_polys
            .iter()
            .enumerate()
            .fold((pa.clone(), pb.clone()), |(left, right), (i, (l, r))| {
                if flipped_at(flips, i) {
                    (left.add(l), right.add(r))
                } else {
                    (left.add(r), right.add(l))
                }
            })
    };
    let tries: u32 = if free.len() <= MAX_FLIPPED_HYPS {
        1 << free.len()
    } else {
        1
    };
    let direct = (0..tries).find(|&flips| {
        let (left, right) = checked(flips);
        left == right
    });
    let (flips, subtractions) = match direct {
        Some(flips) => (flips, Vec::new()),
        None => {
            let (left, right) = checked(0);
            let error = different(
                cx,
                &reader,
                sort,
                expected,
                &left,
                &right,
                !hyps.is_empty(),
                span,
            );
            let over = (0..tries).map(|flips| {
                let (left, right) = checked(flips);
                left.add(&right.neg())
            });
            match subtractions(cx, lib, sort, &mut reader, over, span)? {
                Some(found) => found,
                None => return Err(error),
            }
        }
    };
    let mut flipped_hyps = Vec::with_capacity(hyps.len());
    for (i, (h, side)) in hyps.into_iter().zip(sides.iter_mut()).enumerate() {
        if flipped_at(flips, i) {
            flipped_hyps.push(flipped(cx, lib, sort, &reader, h)?);
            std::mem::swap(&mut side.0, &mut side.1);
        } else {
            flipped_hyps.push(h);
        }
    }
    let mut hyps = flipped_hyps;
    for h in subtractions {
        let (Ok(l), Ok(r)) = (
            reader.read(cx, lib, sort, &h.l)?,
            reader.read(cx, lib, sort, &h.r)?,
        ) else {
            unreachable!("a subtraction's sides are of terms already read")
        };
        sides.push((l, r));
        hyps.push(h);
    }
    emit(
        cx, lib, sort, expected, &reader, &a, &b, &sides, &hyps, span,
    )
}

/// The largest polynomial [`subtractions`] multiplies out, in monomials, and
/// the largest number it puts in front of an equation, whose copies the
/// checker writes out.
const MAX_SUBTRACTION: usize = 256;
const MAX_SUBTRACTION_COPIES: u32 = 64;

/// A `Nat` subtraction `x` that is an atom, whose left side is its right side
/// plus `rest` as polynomials: so `x = rest`.
struct Subtraction {
    a: Value,
    b: Value,
    x: Value,
    var: usize,
    rest: Poly,
}

/// Where the sides differ by one of the polynomials `over` (one for each way
/// round of the hypotheses, in order) only since a `Nat` subtraction is an
/// atom, `(h + k) - h` for `k`: the first such way, and the equations that
/// make up the difference, each `x = rest` with its coefficient. A `rewrite`
/// makes these: with `let k := q - h` and `e: q = h + k`, `rewrite e` reaches
/// the `q` in `k`'s value too.
///
/// Nothing is proved unless the polynomials say that it can be.
fn subtractions(
    cx: &mut Ctx,
    lib: &Lib,
    sort: Sort,
    reader: &mut Reader,
    over: impl Iterator<Item = Poly>,
    span: Span,
) -> Result<Option<(u32, Vec<Hyp>)>> {
    if sort != Sort::Nat {
        return Ok(None);
    }
    let mut known = Vec::new();
    let mut next = 0;
    // Reading a subtraction's sides adds the atoms inside it, which are
    // looked at in turn.
    while let Some(atom) = reader.atoms.get(next) {
        let var = 2 * reader.index[next];
        next += 1;
        if atom.sort != Sort::Nat || atom.unsupported != Some(SUBTRACTION) {
            continue;
        }
        let x = atom.value.clone();
        let Some((_, args)) = def_args(&force(&cx.g(), x.clone())?) else {
            continue;
        };
        let [a, b] = args.as_slice() else { continue };
        let (Ok(left), Ok(right)) = (
            reader.read(cx, lib, sort, a)?,
            reader.read(cx, lib, sort, b)?,
        ) else {
            continue;
        };
        if left.size().saturating_add(right.size()) > MAX_SUBTRACTION {
            continue;
        }
        let rest = left.poly().add(&right.poly().neg());
        if rest.0.values().all(|c| c.sign() != Sign::Minus) {
            known.push(Subtraction {
                a: a.clone(),
                b: b.clone(),
                x,
                var,
                rest,
            });
        }
    }
    if known.is_empty() {
        return Ok(None);
    }
    for (flips, difference) in (0..).zip(over) {
        let Some(uses) = made_up(difference, &known) else {
            continue;
        };
        let mut hyps = Vec::new();
        for (s, coefficient) in uses {
            let h = subtraction_fact(cx, lib, reader, s, span)?;
            for (negative, part) in coefficient.by_sign() {
                if part.0.is_empty() {
                    continue;
                }
                let mut h = h.clone();
                if part != Poly::constant(BigInt::from(1)) {
                    let c = part.as_term(cx, lib, reader)?;
                    h = scaled_by(cx, lib, sort, reader, vec![c], h)?;
                }
                if negative {
                    h = flipped(cx, lib, sort, reader, h)?;
                }
                hyps.push(h);
            }
        }
        return Ok(Some((flips, hyps)));
    }
    Ok(None)
}

/// `difference` as a sum of `coefficient * (x - rest)` over `known`, if it is
/// one.
fn made_up(mut difference: Poly, known: &[Subtraction]) -> Option<Vec<(&Subtraction, Poly)>> {
    let mut uses = Vec::new();
    // What replaces an atom holds only atoms inside it, so each is replaced
    // for good once those that hold it are; the bound is for the others.
    for _ in 0..=2 * known.len() {
        if difference.0.is_empty() {
            return Some(uses);
        }
        let s = known.iter().find(|s| difference.mentions(s.var))?;
        let (coefficient, left) = difference.divided(s.var, &s.rest)?;
        let copies = coefficient.0.get(&Vec::new());
        if copies.is_some_and(|c| c.magnitude() > &BigUint::from(MAX_SUBTRACTION_COPIES)) {
            return None;
        }
        uses.push((s, coefficient));
        difference = left;
    }
    None
}

/// `x = rest` for a [`Subtraction`], by `Std.Ring.subNat`.
fn subtraction_fact(
    cx: &mut Ctx,
    lib: &Lib,
    reader: &Reader,
    s: &Subtraction,
    span: Span,
) -> Result<Hyp> {
    let nat = Rc::new(Value::Data(lib.nat, Vec::new().into()));
    let equation = |l: &Value, r: &Value| {
        Value::Eq(
            nat.clone().into(),
            Rc::new(l.clone()).into(),
            Rc::new(r.clone()).into(),
        )
    };
    let rest = s.rest.as_term(cx, lib, reader)?;
    let (a, b) = (cx.quote_unfolded(&s.a)?, cx.quote_unfolded(&s.b)?);
    let sum = cx.eval(&apps(Term::Def(lib.add), vec![rest.clone(), b.clone()]))?;
    let mut sides = Reader::default();
    let (Ok(left), Ok(right)) = (
        sides.read(cx, lib, Sort::Nat, &s.a)?,
        sides.read(cx, lib, Sort::Nat, &sum)?,
    ) else {
        unreachable!("a subtraction's sides were read before")
    };
    let splits = emit(
        cx,
        lib,
        Sort::Nat,
        &equation(&s.a, &sum),
        &sides,
        &left,
        &right,
        &[],
        &[],
        span,
    )?;
    let r = cx.eval(&rest)?;
    Ok(Hyp {
        proof: apps(Term::Def(lib.sub_nat), vec![a, b, rest, splits]),
        ty: equation(&s.x, &r),
        l: s.x.clone(),
        r,
        span,
    })
}

/// One term of an entry of `algebra [..]`: `-c1 * c2 * h` is `h` with the
/// coefficients `c1`, `c2`, negated.
struct Scaled<'a> {
    negative: bool,
    coefficients: Vec<&'a Expr>,
    proof: &'a Expr,
}

/// The terms of an entry: sums and differences of `c * h` and `-h`, with
/// `minus` set when a `-` is written.
fn split_fact<'a>(
    expr: &'a Expr,
    negative: bool,
    coefficients: Vec<&'a Expr>,
    minus: &mut bool,
    out: &mut Vec<Scaled<'a>>,
) {
    match expr {
        Expr::Neg(e, _, _) => {
            *minus = true;
            split_fact(e, !negative, coefficients, minus, out);
        }
        Expr::Binary(ast::BinOp::Add, a, b, _) => {
            split_fact(a, negative, coefficients.clone(), minus, out);
            split_fact(b, negative, coefficients, minus, out);
        }
        Expr::Binary(ast::BinOp::Sub, a, b, _) => {
            *minus = true;
            split_fact(a, negative, coefficients.clone(), minus, out);
            split_fact(b, !negative, coefficients, minus, out);
        }
        Expr::Binary(ast::BinOp::Mul, c, e, _) => {
            let (mut c, mut negative) = (&**c, negative);
            while let Expr::Neg(inner, _, _) = c {
                *minus = true;
                negative = !negative;
                c = inner;
            }
            let mut coefficients = coefficients;
            coefficients.push(c);
            split_fact(e, negative, coefficients, minus, out);
        }
        _ => out.push(Scaled {
            negative,
            coefficients,
            proof: expr,
        }),
    }
}

/// Whether `term` is `h * c`, a hypothesis of the goal's type times a number,
/// so that `c * h` would work: the factors are the wrong way round, which is
/// what the message should say.
fn coefficient_after(cx: &mut Ctx, lib: &Lib, sort: Sort, goal_ty: &Value, term: &Scaled) -> bool {
    if term.coefficients.len() != 1 || !matches!(*term.proof, Expr::Num(..)) {
        return false;
    }
    let Ok((_, ty)) = crate::check::infer(cx, term.coefficients[0]) else {
        return false;
    };
    let Ok(ty) = force(&cx.g(), ty) else {
        return false;
    };
    let Ok(Some((s, hty, _, _))) = equation(cx, lib, &ty) else {
        return false;
    };
    s == sort && (sort != Sort::Ring || cx.unify(&hty, goal_ty).unwrap_or(false))
}

/// `h: l = r` turned round to `r = l`.
fn flipped(cx: &Ctx, lib: &Lib, sort: Sort, reader: &Reader, h: Hyp) -> Result<Hyp> {
    let mut head = Term::Def(match sort {
        Sort::Nat => lib.flip_nat,
        Sort::Int => lib.flip_int,
        Sort::Ring => lib.generic().flip,
    });
    // A ring's operations are quoted as the calls they are: `Mod.add x y`
    // unfolded is a record, which reads back as an atom.
    let quote = |v: &Value| match reader.ring {
        Some(_) => cx.quote_folded(v),
        None => cx.quote_unfolded(v),
    };
    if let Some(ring) = &reader.ring {
        head = Term::app_icit(head, ring.ty.clone(), Icit::Implicit);
    }
    let proof = apps(head, vec![quote(&h.l)?, quote(&h.r)?, h.proof]);
    let Value::Eq(t, l, r) = force(&cx.g(), h.ty)? else {
        unreachable!("a hypothesis is an equation")
    };
    Ok(Hyp {
        proof,
        ty: Value::Eq(t, r, l),
        l: h.r,
        r: h.l,
        span: h.span,
    })
}

/// `h: l = r` times the product of `coefficients`: `c * l = c * r`.
fn scaled(
    cx: &mut Ctx,
    lib: &Lib,
    sort: Sort,
    reader: &Reader,
    coefficients: &[&Expr],
    h: Hyp,
) -> Result<Hyp> {
    let Value::Eq(t, _, _) = force(&cx.g(), h.ty.clone())? else {
        unreachable!("a hypothesis is an equation")
    };
    let mut terms = Vec::new();
    for e in coefficients {
        terms.push(check(cx, e, &t)?);
    }
    scaled_by(cx, lib, sort, reader, terms, h)
}

/// [`scaled`], with the coefficients elaborated.
fn scaled_by(
    cx: &mut Ctx,
    lib: &Lib,
    sort: Sort,
    reader: &Reader,
    terms: Vec<Term>,
    h: Hyp,
) -> Result<Hyp> {
    let Value::Eq(t, _, _) = force(&cx.g(), h.ty.clone())? else {
        unreachable!("a hypothesis is an equation")
    };
    if let Some(ring) = &reader.ring {
        return ring.scaled(cx, lib.generic(), terms, h);
    }
    let (mul, scale) = match sort {
        Sort::Nat => (lib.mul, lib.scale_nat),
        _ => (lib.int_mul, lib.scale_int),
    };
    let c = terms
        .into_iter()
        .reduce(|acc, term| apps(Term::Def(mul), vec![acc, term]))
        .expect("at least one coefficient");
    let (l, r) = (cx.quote_unfolded(&h.l)?, cx.quote_unfolded(&h.r)?);
    let new_l = cx.eval(&apps(Term::Def(mul), vec![c.clone(), l.clone()]))?;
    let new_r = cx.eval(&apps(Term::Def(mul), vec![c.clone(), r.clone()]))?;
    Ok(Hyp {
        proof: apps(Term::Def(scale), vec![c, l, r, h.proof]),
        ty: Value::Eq(
            t,
            Rc::new(new_l.clone()).into(),
            Rc::new(new_r.clone()).into(),
        ),
        l: new_l,
        r: new_r,
        span: h.span,
    })
}

/// What a hypothesis `algebra [h]` was given.
#[derive(Clone)]
struct Hyp {
    proof: Term,
    ty: Value,
    l: Value,
    r: Value,
    span: Span,
}

/// The type an equation is between.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Sort {
    Nat,
    Int,
    /// Any other type: `algebra` there needs a `CommutativeRing` instance.
    Ring,
}

impl Sort {
    fn name(self) -> &'static str {
        match self {
            Sort::Nat => "Nat",
            Sort::Int => "Int",
            Sort::Ring => "CommutativeRing",
        }
    }
}

/// `l = r`, with the type it's at.
fn equation(cx: &Ctx, lib: &Lib, value: &Value) -> Result<Option<(Sort, Value, Value, Value)>> {
    let Value::Eq(ty, l, r) = value else {
        return Ok(None);
    };
    let ty = force(&cx.g(), (**ty).clone())?;
    let sort = match &ty {
        Value::Data(d, _) if *d == lib.nat => Sort::Nat,
        Value::Data(d, _) if *d == lib.int => Sort::Int,
        Value::Sort(_) | Value::Pi(..) | Value::Neutral(Head::Meta(_), _) => return Ok(None),
        _ => Sort::Ring,
    };
    Ok(Some((sort, ty, (**l).clone(), (**r).clone())))
}

/// The definitions and constructors the proof is made of.
struct Lib {
    prove_nat: DefId,
    prove_int: DefId,
    prove_nat_with: DefId,
    prove_int_with: DefId,
    flip_nat: DefId,
    flip_int: DefId,
    scale_nat: DefId,
    sub_nat: DefId,
    scale_int: DefId,
    npoly: DefId,
    zpoly: DefId,
    mk_env: (DataId, usize),
    natom: (DataId, usize),
    nnum: (DataId, usize),
    nadd: (DataId, usize),
    nmul: (DataId, usize),
    nsucc: (DataId, usize),
    zatom: (DataId, usize),
    zadd: (DataId, usize),
    zmul: (DataId, usize),
    zneg: (DataId, usize),
    zsub: (DataId, usize),
    zofnat: (DataId, usize),
    znegsucc: (DataId, usize),
    // The core's.
    add: DefId,
    mul: DefId,
    sub: DefId,
    div: DefId,
    modulo: DefId,
    int_add: DefId,
    int_mul: DefId,
    int_neg: DefId,
    int_sub: DefId,
    int_div: DefId,
    int_mod: DefId,
    nat: DataId,
    int: DataId,
    and: DataId,
    unit: DataId,
    nil: (DataId, usize),
    cons: (DataId, usize),
    mk_pair: (DataId, usize),
    of_nat: (DataId, usize),
    neg_succ: (DataId, usize),
    /// What `algebra` at a commutative ring uses, if its library is loaded
    /// ([`GENERIC`]).
    generic: Option<Generic>,
}

/// The library for `algebra` at a type with a `CommutativeRing` instance
/// (std/Ring/Generic.sw), and the operations it reads.
struct Generic {
    interface: DataId,
    prove: DefId,
    prove_with: DefId,
    rpoly: DefId,
    flip: DefId,
    scale: DefId,
    mk_renv: (DataId, usize),
    ratom: (DataId, usize),
    rnat: (DataId, usize),
    rzero: (DataId, usize),
    rone: (DataId, usize),
    radd: (DataId, usize),
    rmul: (DataId, usize),
    rneg: (DataId, usize),
    rsub: (DataId, usize),
    rpow: (DataId, usize),
    /// The dictionary paths from a `CommutativeRing` to its `Add`, `Sub`,
    /// `Neg` and `Mul`: `CommutativeRing.neg`, `Neg.sub`, `Sub.add`,
    /// `CommutativeRing.mul`.
    ring_neg: DefId,
    neg_sub: DefId,
    sub_add: DefId,
    ring_mul: DefId,
    /// Each operation `algebra` reads, by the definition it's a call of:
    /// the interfaces' methods (`Add.add`, taking the type and the
    /// dictionary first) and `Mod n`'s own functions (taking `n` first),
    /// which is what `+` on `Mod n` is.
    ops: Vec<(DefId, Op)>,
}

/// An operation of a commutative ring, as a call: how many arguments come
/// before the operands (implicit ones), and which dictionary it takes, if
/// it is a method.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Op {
    kind: OpKind,
    leading: usize,
    dict: Option<Dict>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum OpKind {
    Add,
    Mul,
    Sub,
    Neg,
    Zero,
    One,
    OfNat,
    Pow,
}

impl OpKind {
    fn operands(self) -> usize {
        match self {
            OpKind::Add | OpKind::Mul | OpKind::Sub | OpKind::Pow => 2,
            OpKind::Neg | OpKind::OfNat => 1,
            OpKind::Zero | OpKind::One => 0,
        }
    }
}

/// Which of the ring's dictionaries a method takes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Dict {
    Add,
    Sub,
    Neg,
    Mul,
    Ring,
}

impl Generic {
    fn new(cx: &Ctx) -> Option<Generic> {
        let def = |key: &str| match cx.e.named(key) {
            Some((Global::Def(id), _)) => Some(*id),
            _ => None,
        };
        let ctor = |key: &str| match cx.e.named(key) {
            Some((Global::Ctor(d, i), _)) => Some((*d, *i)),
            _ => None,
        };
        let interface = crate::interfaces::library_interface(cx.e, "Std.CommutativeRing")?;
        // A method is a call of its name or, where its dictionary is a
        // variable, of the projection it unfolds to, `Add.%add`.
        let method = |key: &str, kind: OpKind, dict: Dict| {
            let (namespace, field) = key.rsplit_once('.').expect("a method has a namespace");
            [def(key), def(&format!("{namespace}.%{field}"))].map(|id| {
                id.map(|id| {
                    (
                        id,
                        Op {
                            kind,
                            leading: 2,
                            dict: Some(dict),
                        },
                    )
                })
            })
        };
        let mut ops: Vec<(DefId, Op)> = [
            method("Std.Add.add", OpKind::Add, Dict::Add),
            method("Std.Add.zero", OpKind::Zero, Dict::Add),
            method("Std.Sub.sub", OpKind::Sub, Dict::Sub),
            method("Std.Neg.neg", OpKind::Neg, Dict::Neg),
            method("Std.Mul.mul", OpKind::Mul, Dict::Mul),
            method("Std.Mul.one", OpKind::One, Dict::Mul),
            method("Std.CommutativeRing.ofNat", OpKind::OfNat, Dict::Ring),
            method("Std.CommutativeRing.pow", OpKind::Pow, Dict::Ring),
        ]
        .into_iter()
        .flatten()
        .flatten()
        .collect();
        // `Mod n`'s and `Rat`'s operations, kept as calls where their `+` is
        // written: reading them stops there, since each unfolds to a record.
        // `Mod`'s take `n` first.
        for (key, kind, leading) in [
            ("Std.Mod.add", OpKind::Add, 1),
            ("Std.Mod.mul", OpKind::Mul, 1),
            ("Std.Mod.sub", OpKind::Sub, 1),
            ("Std.Mod.neg", OpKind::Neg, 1),
            ("Std.Mod.zero", OpKind::Zero, 1),
            ("Std.Mod.one", OpKind::One, 1),
            ("Std.Mod.ofNat", OpKind::OfNat, 1),
            ("Std.Mod.pow", OpKind::Pow, 1),
            ("Std.Rat.add", OpKind::Add, 0),
            ("Std.Rat.mul", OpKind::Mul, 0),
            ("Std.Rat.sub", OpKind::Sub, 0),
            ("Std.Rat.neg", OpKind::Neg, 0),
            ("Std.Rat.zero", OpKind::Zero, 0),
            ("Std.Rat.one", OpKind::One, 0),
            ("Std.Rat.ofNat", OpKind::OfNat, 0),
            ("Std.Rat.pow", OpKind::Pow, 0),
        ] {
            if let Some(id) = def(key) {
                ops.push((
                    id,
                    Op {
                        kind,
                        leading,
                        dict: None,
                    },
                ));
            }
        }
        Some(Generic {
            interface,
            prove: def("Std.Ring.prove")?,
            prove_with: def("Std.Ring.proveWith")?,
            rpoly: def("Std.Ring.RExpr.poly")?,
            flip: def("Std.Ring.flipIn")?,
            scale: def("Std.Ring.scaleIn")?,
            mk_renv: ctor("Std.Ring.REnv.MkREnv")?,
            ratom: ctor("Std.Ring.RExpr.RAtom")?,
            rnat: ctor("Std.Ring.RExpr.RNat")?,
            rzero: ctor("Std.Ring.RExpr.RZero")?,
            rone: ctor("Std.Ring.RExpr.ROne")?,
            radd: ctor("Std.Ring.RExpr.RAdd")?,
            rmul: ctor("Std.Ring.RExpr.RMul")?,
            rneg: ctor("Std.Ring.RExpr.RNeg")?,
            rsub: ctor("Std.Ring.RExpr.RSub")?,
            rpow: ctor("Std.Ring.RExpr.RPow")?,
            ring_neg: def("Std.CommutativeRing.neg")?,
            neg_sub: def("Std.Neg.sub")?,
            sub_add: def("Std.Sub.add")?,
            ring_mul: def("Std.CommutativeRing.mul")?,
            ops,
        })
    }

    fn op(&self, id: DefId) -> Option<Op> {
        self.ops.iter().find(|(d, _)| *d == id).map(|(_, op)| *op)
    }
}

/// The ring `algebra` works in: the goal's type, its `CommutativeRing`
/// dictionary, and the dictionaries of its operations, as terms and values.
#[derive(Clone)]
struct RingAt {
    ty: Term,
    dict: Term,
    dicts: Vec<(Dict, Value)>,
}

impl RingAt {
    fn new(cx: &Ctx, generic: &Generic, ty: &Value, dict: Term) -> Result<RingAt> {
        let ty = cx.quote_folded(ty)?;
        let field = |f: DefId, d: Term| {
            Term::app_icit(
                Term::app_icit(Term::Def(f), ty.clone(), Icit::Implicit),
                d,
                Icit::Auto,
            )
        };
        let neg = field(generic.ring_neg, dict.clone());
        let sub = field(generic.neg_sub, neg.clone());
        let add = field(generic.sub_add, sub.clone());
        let mul = field(generic.ring_mul, dict.clone());
        let mut dicts = Vec::new();
        for (which, term) in [
            (Dict::Ring, dict.clone()),
            (Dict::Neg, neg),
            (Dict::Sub, sub),
            (Dict::Add, add),
            (Dict::Mul, mul),
        ] {
            dicts.push((which, cx.eval(&term)?));
        }
        Ok(RingAt { ty, dict, dicts })
    }

    /// Whether `value` is the ring's dictionary `which`.
    fn is_dict(&self, cx: &Ctx, which: Dict, value: &Value) -> Result<bool> {
        let Some((_, expected)) = self.dicts.iter().find(|(d, _)| *d == which) else {
            return Ok(false);
        };
        let ok = stitchwort_core::value::conv(&cx.g(), cx.env.len(), expected, value)?;
        Ok(ok)
    }

    /// `h: l = r` times the product of `coefficients`: `c * l = c * r`, by
    /// `Ring.scaleIn`, whose statement gives the sides.
    fn scaled(
        &self,
        cx: &mut Ctx,
        generic: &Generic,
        coefficients: Vec<Term>,
        h: Hyp,
    ) -> Result<Hyp> {
        let mut terms = coefficients.into_iter();
        let mut c = terms.next().expect("at least one coefficient");
        let mul_value = &self
            .dicts
            .iter()
            .find(|(d, _)| *d == Dict::Mul)
            .expect("the ring has a `Mul`")
            .1;
        let mul_dict = cx.quote_folded(mul_value)?;
        let mul = generic
            .ops
            .iter()
            .find(|(_, op)| op.kind == OpKind::Mul && op.dict.is_some())
            .map(|(id, _)| *id)
            .expect("`Mul.mul` is loaded with `CommutativeRing`");
        for term in terms {
            c = apps(
                Term::Def(mul),
                vec![
                    (self.ty.clone(), Icit::Implicit),
                    (mul_dict.clone(), Icit::Auto),
                    (c, Icit::Explicit),
                    (term, Icit::Explicit),
                ],
            );
        }
        let (l, r) = (cx.quote_folded(&h.l)?, cx.quote_folded(&h.r)?);
        let args = vec![
            (self.ty.clone(), Icit::Implicit),
            (self.dict.clone(), Icit::Auto),
            (c, Icit::Explicit),
            (l, Icit::Explicit),
            (r, Icit::Explicit),
        ];
        let g = cx.g();
        let mut ty = g.def(generic.scale).ty_value().clone();
        for (arg, _) in &args {
            let Value::Pi(_, _, _, cod, _) = force(&g, ty)? else {
                return Err(internal(
                    h.span,
                    "`Std.Ring.scaleIn` has fewer parameters than expected".into(),
                ));
            };
            ty = cod.apply(&g, cx.eval(arg)?)?;
        }
        let Value::Pi(_, _, _, cod, _) = force(&g, ty)? else {
            return Err(internal(
                h.span,
                "`Std.Ring.scaleIn` has fewer parameters than expected".into(),
            ));
        };
        let ty = force(&g, cod.apply(&g, Value::Refl)?)?;
        let Value::Eq(_, new_l, new_r) = &ty else {
            return Err(internal(
                h.span,
                "`Std.Ring.scaleIn` doesn't prove an equation".into(),
            ));
        };
        let (new_l, new_r) = ((**new_l).clone(), (**new_r).clone());
        Ok(Hyp {
            proof: apps(
                Term::Def(generic.scale),
                [args, vec![(h.proof, Icit::Explicit)]].concat(),
            ),
            ty,
            l: new_l,
            r: new_r,
            span: h.span,
        })
    }
}

/// The `CommutativeRing` instance for `ty`, if it has one.
fn ring_instance(cx: &mut Ctx, generic: &Generic, ty: &Value) -> Result<Option<Term>> {
    let goal = Value::Data(generic.interface, vec![ty.clone()].into());
    if crate::interfaces::findable(cx, &goal)?.is_some() {
        return Ok(None);
    }
    let meta = crate::check::implicit_arg(cx, Icit::Auto, &goal);
    match cx.e.solve_tree(&meta, true) {
        Ok(()) => {}
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(_) => return Ok(None),
    }
    let dict = force(&cx.g(), cx.eval(&meta)?)?;
    if let Value::Neutral(Head::Meta(_), _) = dict {
        return Ok(None);
    }
    Ok(Some(cx.quote_folded(&dict)?))
}

impl Lib {
    fn new(cx: &Ctx, span: Span) -> Result<Lib> {
        let missing = |key: &str| {
            crate::library_needs::before_the_library(cx, "algebra", span)
                .unwrap_or_else(|| internal(span, crate::library_needs::unavailable(cx, key)))
        };
        let def = |key: &str| match cx.e.named(key) {
            Some((Global::Def(id), _)) => Ok(*id),
            _ => Err(missing(key)),
        };
        let ctor = |key: &str| match cx.e.named(key) {
            Some((Global::Ctor(d, i), _)) => Ok((*d, *i)),
            _ => Err(missing(key)),
        };
        Ok(Lib {
            prove_nat: def("Std.Ring.proveNat")?,
            prove_int: def("Std.Ring.proveInt")?,
            prove_nat_with: def("Std.Ring.proveNatWith")?,
            prove_int_with: def("Std.Ring.proveIntWith")?,
            flip_nat: def("Std.Ring.flipNat")?,
            flip_int: def("Std.Ring.flipInt")?,
            scale_nat: def("Std.Ring.scaleNat")?,
            sub_nat: def("Std.Ring.subNat")?,
            scale_int: def("Std.Ring.scaleInt")?,
            npoly: def("Std.Ring.NExpr.poly")?,
            zpoly: def("Std.Ring.ZExpr.poly")?,
            mk_env: ctor("Std.Ring.Env.MkEnv")?,
            natom: ctor("Std.Ring.NExpr.NAtom")?,
            nnum: ctor("Std.Ring.NExpr.NNum")?,
            nadd: ctor("Std.Ring.NExpr.NAdd")?,
            nmul: ctor("Std.Ring.NExpr.NMul")?,
            nsucc: ctor("Std.Ring.NExpr.NSucc")?,
            zatom: ctor("Std.Ring.ZExpr.ZAtom")?,
            zadd: ctor("Std.Ring.ZExpr.ZAdd")?,
            zmul: ctor("Std.Ring.ZExpr.ZMul")?,
            zneg: ctor("Std.Ring.ZExpr.ZNeg")?,
            zsub: ctor("Std.Ring.ZExpr.ZSub")?,
            zofnat: ctor("Std.Ring.ZExpr.ZOfNat")?,
            znegsucc: ctor("Std.Ring.ZExpr.ZNegSucc")?,
            add: builtin_def(cx, Builtin::Add)?,
            mul: builtin_def(cx, Builtin::Mul)?,
            sub: builtin_def(cx, Builtin::Sub)?,
            div: builtin_def(cx, Builtin::Div)?,
            modulo: builtin_def(cx, Builtin::Mod)?,
            int_add: builtin_def(cx, Builtin::IntAdd)?,
            int_mul: builtin_def(cx, Builtin::IntMul)?,
            int_neg: builtin_def(cx, Builtin::IntNeg)?,
            int_sub: builtin_def(cx, Builtin::IntSub)?,
            int_div: builtin_def(cx, Builtin::IntDiv)?,
            int_mod: builtin_def(cx, Builtin::IntMod)?,
            nat: builtin_data(cx, Builtin::Nat)?,
            int: builtin_data(cx, Builtin::Int)?,
            and: builtin_data(cx, Builtin::And)?,
            unit: builtin_data(cx, Builtin::Unit)?,
            nil: builtin_ctor(cx, Builtin::Nil)?,
            cons: builtin_ctor(cx, Builtin::Cons)?,
            mk_pair: builtin_ctor(cx, Builtin::MkPair)?,
            of_nat: builtin_ctor(cx, Builtin::OfNat)?,
            neg_succ: builtin_ctor(cx, Builtin::NegSucc)?,
            generic: Generic::new(cx),
        })
    }

    /// The commutative-ring library, once a goal has been found to need it.
    fn generic(&self) -> &Generic {
        self.generic
            .as_ref()
            .expect("`Sort::Ring` is only chosen with the library loaded")
    }

    fn ctor(&self, which: (DataId, usize), fields: Vec<Term>) -> Term {
        Term::ctor(which.0, which.1, fields)
    }

    fn list(&self, items: Vec<Term>) -> Term {
        let mut list = self.ctor(self.nil, Vec::new());
        for item in items.into_iter().rev() {
            list = self.ctor(self.cons, vec![item, list]);
        }
        list
    }
}

fn nat_term(n: impl Into<BigUint>) -> Term {
    Term::Nat(Rc::new(n.into()))
}

pub(crate) fn internal(span: Span, message: String) -> Diagnostic {
    Diagnostic::error(
        "E-ALGEBRA-INTERNAL",
        "`algebra` made a proof that doesn't check",
    )
    .with_kind(stitchwort_syntax::Kind::WrongProof)
    .with_label(span, message)
    .with_note("this is a bug in the compiler's `algebra`, not in the program")
}

/// One part of a [`Side`], an operand or an operation. A `Sort` in it says which of the library's
/// syntaxes (`Std.Ring`'s `NExpr`, `ZExpr` and `RExpr`) it belongs to.
#[derive(Clone, Debug)]
enum Part {
    /// The atom of this number among its sort's.
    Atom(Sort, usize),
    /// A `Nat` literal.
    Num(BigUint),
    Succ,
    Add(Sort),
    Mul(Sort),
    Neg(Sort),
    Sub(Sort),
    /// A `Nat` side as an `Int` or a ring's element.
    OfNat(Sort),
    NegSucc,
    /// The ring's own zero and one.
    Zero,
    One,
    Pow(BigUint),
}

/// Starts reading `k` `Succ`s around what is read into `parts` next: `Succ`
/// for one, `k + …` for more. The operation to put after it.
fn succs(k: BigUint, parts: &mut Vec<Part>) -> Part {
    if k == BigUint::from(1u32) {
        return Part::Succ;
    }
    parts.push(Part::Num(k));
    Part::Add(Sort::Nat)
}

/// What reading a side still has to do, the next thing last. A value can be
/// nested as deeply as it computes to (`sumTo 5000`, whichever operand of its
/// `+` is the rest; `571 * w`, which unfolds one copy at a time), so it is
/// read with this list, taking no stack for a level.
enum Todo {
    /// Read this value as a side of this sort.
    Read(Sort, Value),
    /// Put this part, so many times.
    Put(Part, usize),
    /// Put these parts.
    Append(Vec<Part>),
    /// The parts from `start` on are the left operand of `copies` sums:
    /// repeat them.
    Copies { start: usize, copies: usize },
    /// The parts from `start` on are the right factor of a product, read
    /// first so that its atoms are numbered first. Its left one goes before
    /// them: `copies + 1`, or `copies` and `end`.
    Product {
        start: usize,
        copies: usize,
        end: Option<Value>,
    },
}

/// Puts in `todo` the reading of `operands`, of sort `sort`, and then `part`.
fn operation(todo: &mut Vec<Todo>, part: Part, sort: Sort, operands: &[Value]) {
    todo.push(Todo::Put(part, 1));
    todo.extend(operands.iter().rev().map(|v| Todo::Read(sort, v.clone())));
}

/// The operation that `Int.add`, `Int.mul`, `Int.neg` or `Int.sub` (`id`),
/// applied to `args`, is.
fn int_op(lib: &Lib, id: DefId, args: &[Value]) -> Option<Part> {
    match args {
        [_, _] if id == lib.int_add => Some(Part::Add(Sort::Int)),
        [_, _] if id == lib.int_mul => Some(Part::Mul(Sort::Int)),
        [_, _] if id == lib.int_sub => Some(Part::Sub(Sort::Int)),
        [_] if id == lib.int_neg => Some(Part::Neg(Sort::Int)),
        _ => None,
    }
}

/// How a sum `a + (a + (… + rest))` of copies of `a` ends.
enum SumEnd {
    /// `rest` is `a` too: the sum is `(copies + 1) * a`, which `Nat.mul`
    /// computes to it. That relies on rule R3 of `Nat.add`, `m + 0 → m`
    /// (core/src/nat_add.rs): `1 * a` is `a + 0`, which is `a` only by it.
    Copy,
    /// `rest` is `m * a`: the sum is `(copies + m) * a`.
    Times(Value),
    /// Anything else: the sum is no product.
    Other,
}

/// How many copies of `a` the sum `a + b` starts with, how it ends, and
/// what follows the copies (`rest`). A product with `Succ`s on its left
/// reaches `algebra` as such a sum, since `Nat.mul (Succ m) a` computes to
/// `a + Nat.mul m a`: `(571 + t) * w` to `w + (w + (… + t * w))`, 571
/// copies of `w`, and `571 * w` (unless `w` is a variable, when the call
/// is kept folded) to 570 copies of `w` and then `w`. The copies are
/// compared by [`alike_values`], without computing, and whatever a test
/// switches off, since the proof term is built from the answer.
///
/// [`alike_values`]: stitchwort_core::value::alike_values
fn repeated_sum(cx: &Ctx, lib: &Lib, a: &Value, b: &Value) -> Result<(usize, SumEnd, Value)> {
    let g = cx.g();
    let alike = stitchwort_core::value::alike_values;
    let mut copies = 1;
    let mut rest = b.clone();
    let mut forced = force(&g, rest.clone())?;
    while let Some((id, args)) = def_args(&forced)
        && id == lib.add
        && let [first, second] = args.as_slice()
        && alike(first, a)
    {
        copies += 1;
        rest = second.clone();
        forced = force(&g, rest.clone())?;
    }
    let end = match def_args(&forced) {
        Some((id, args)) if id == lib.mul && args.len() == 2 && alike(&args[1], a) => {
            SumEnd::Times(args[0].clone())
        }
        _ if alike(&rest, a) || alike(&forced, a) => SumEnd::Copy,
        // A copy written as a call whose unfolding `rest` is (`sq x` against
        // `x * x`).
        _ if alike(&force(&g, a.clone())?, &forced) => SumEnd::Copy,
        _ => SumEnd::Other,
    };
    Ok((copies, end, rest))
}

/// A side read as syntax: its parts in postfix order, each operation after its
/// operands. A value that computes to a sum can be a chain of thousands of
/// links (`sumTo 5000`), so the side is kept flat: as a tree, turning it into
/// a polynomial or a term and freeing it would take stack for every link.
#[derive(Clone, Debug)]
struct Side(Vec<Part>);

impl Side {
    fn zero(sort: Sort) -> Side {
        let zero = Part::Num(BigUint::default());
        Side(match sort {
            Sort::Nat => vec![zero],
            Sort::Int => vec![zero, Part::OfNat(Sort::Int)],
            Sort::Ring => vec![Part::Zero],
        })
    }

    fn poly(&self) -> Poly {
        const OPERAND: &str = "an operation comes after its operands";
        let one = || Poly::constant(BigInt::from(1));
        let mut done: Vec<Poly> = Vec::new();
        for op in &self.0 {
            let poly = match op {
                Part::Atom(Sort::Nat, i) => Poly::var(2 * i),
                Part::Atom(Sort::Int | Sort::Ring, i) => Poly::var(2 * i + 1),
                Part::Num(k) => Poly::constant(BigInt::from(k.clone())),
                Part::Zero => Poly::default(),
                Part::One => one(),
                Part::OfNat(_) => continue,
                Part::Add(_) | Part::Mul(_) | Part::Sub(_) => {
                    let b = done.pop().expect(OPERAND);
                    let a = done.pop().expect(OPERAND);
                    match op {
                        Part::Add(_) => a.add(&b),
                        Part::Mul(_) => a.mul(&b),
                        _ => a.add(&b.neg()),
                    }
                }
                Part::Succ => done.pop().expect(OPERAND).add(&one()),
                Part::NegSucc => done.pop().expect(OPERAND).add(&one()).neg(),
                Part::Neg(_) => done.pop().expect(OPERAND).neg(),
                Part::Pow(k) => {
                    let base = done.pop().expect(OPERAND);
                    let mut p = one();
                    let mut i = BigUint::default();
                    while &i < k {
                        p = base.mul(&p);
                        i += 1u32;
                    }
                    p
                }
            };
            done.push(poly);
        }
        done.pop().expect("a side is one expression")
    }

    /// At most how many monomials [`Side::poly`] has.
    fn size(&self) -> usize {
        let mut done: Vec<usize> = Vec::new();
        for op in &self.0 {
            let size = match op {
                Part::Atom(..) | Part::Num(_) | Part::One => 1,
                Part::Zero => 0,
                Part::OfNat(_) | Part::Neg(_) => continue,
                Part::Add(_) | Part::Sub(_) | Part::Mul(_) => {
                    let b = done.pop().unwrap_or(0);
                    let a = done.pop().unwrap_or(0);
                    match op {
                        Part::Mul(_) => a.saturating_mul(b),
                        _ => a.saturating_add(b),
                    }
                }
                Part::Succ | Part::NegSucc => done.pop().unwrap_or(0).saturating_add(1),
                Part::Pow(_) => usize::MAX,
            };
            done.push(size);
        }
        done.pop().unwrap_or(0)
    }

    fn term(&self, lib: &Lib) -> Term {
        let mut done: Vec<Term> = Vec::new();
        for op in &self.0 {
            // The constructor, how many operands it takes, and its literal
            // argument, which comes last.
            let (ctor, operands, literal) = match op {
                Part::Atom(sort, i) => {
                    let ctor = match sort {
                        Sort::Nat => lib.natom,
                        Sort::Int => lib.zatom,
                        Sort::Ring => lib.generic().ratom,
                    };
                    (ctor, 0, Some(nat_term(*i as u64)))
                }
                Part::Num(k) => (lib.nnum, 0, Some(nat_term(k.clone()))),
                Part::Succ => (lib.nsucc, 1, None),
                Part::Add(Sort::Nat) => (lib.nadd, 2, None),
                Part::Add(Sort::Int) => (lib.zadd, 2, None),
                Part::Add(Sort::Ring) => (lib.generic().radd, 2, None),
                Part::Mul(Sort::Nat) => (lib.nmul, 2, None),
                Part::Mul(Sort::Int) => (lib.zmul, 2, None),
                Part::Mul(Sort::Ring) => (lib.generic().rmul, 2, None),
                Part::Neg(Sort::Ring) => (lib.generic().rneg, 1, None),
                Part::Neg(_) => (lib.zneg, 1, None),
                Part::Sub(Sort::Ring) => (lib.generic().rsub, 2, None),
                Part::Sub(_) => (lib.zsub, 2, None),
                Part::OfNat(Sort::Ring) => (lib.generic().rnat, 1, None),
                Part::OfNat(_) => (lib.zofnat, 1, None),
                Part::NegSucc => (lib.znegsucc, 1, None),
                Part::Zero => (lib.generic().rzero, 0, None),
                Part::One => (lib.generic().rone, 0, None),
                Part::Pow(k) => (lib.generic().rpow, 1, Some(nat_term(k.clone()))),
            };
            let mut fields = done.split_off(done.len() - operands);
            fields.extend(literal);
            done.push(lib.ctor(ctor, fields));
        }
        done.pop().expect("a side is one expression")
    }
}

/// A polynomial: monomials (sorted variable lists, `Nat` atom `i` as `2i`,
/// `Int` atom `j` as `2j + 1`, as in the library) with nonzero coefficients.
/// The same normal form as `Std.Ring`'s, up to the order of the monomials.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
struct Poly(BTreeMap<Vec<usize>, BigInt>);

impl Poly {
    fn constant(c: BigInt) -> Poly {
        let mut p = Poly::default();
        p.insert(Vec::new(), c);
        p
    }

    fn var(v: usize) -> Poly {
        Poly(BTreeMap::from([(vec![v], BigInt::from(1))]))
    }

    fn insert(&mut self, vars: Vec<usize>, c: BigInt) {
        let entry = self.0.entry(vars).or_default();
        *entry += c;
        if *entry == BigInt::default() {
            self.0.retain(|_, c| *c != BigInt::default());
        }
    }

    fn add(&self, other: &Poly) -> Poly {
        let mut p = self.clone();
        for (vars, c) in &other.0 {
            p.insert(vars.clone(), c.clone());
        }
        p
    }

    fn mul(&self, other: &Poly) -> Poly {
        let mut p = Poly::default();
        for (va, ca) in &self.0 {
            for (vb, cb) in &other.0 {
                let mut vars = va.clone();
                vars.extend(vb);
                vars.sort_unstable();
                p.insert(vars, ca * cb);
            }
        }
        p
    }

    fn neg(&self) -> Poly {
        Poly(self.0.iter().map(|(v, c)| (v.clone(), -c)).collect())
    }

    fn mentions(&self, var: usize) -> bool {
        self.0.keys().any(|vars| vars.contains(&var))
    }

    /// `(q, r)` with `self = q * (var - rest) + r`, where `r` is `self` with
    /// `rest` for `var`; `None` if they are large.
    fn divided(&self, var: usize, rest: &Poly) -> Option<(Poly, Poly)> {
        let (mut q, mut r) = (Poly::default(), Poly::default());
        for (vars, c) in &self.0 {
            let others: Vec<usize> = vars.iter().copied().filter(|v| *v != var).collect();
            let term = Poly(BTreeMap::from([(others.clone(), c.clone())]));
            // `x^k - rest^k = (x - rest) * (x^(k-1) + x^(k-2) * rest + …)`.
            let mut quotient = Poly::default();
            let mut power = Poly::constant(BigInt::from(1));
            for _ in others.len()..vars.len() {
                quotient = quotient.mul(&Poly::var(var)).add(&power);
                power = power.mul(rest);
                if quotient.0.len() + power.0.len() > MAX_SUBTRACTION {
                    return None;
                }
            }
            q = q.add(&term.mul(&quotient));
            r = r.add(&term.mul(&power));
            if q.0.len() + r.0.len() > MAX_SUBTRACTION {
                return None;
            }
        }
        Some((q, r))
    }

    /// The monomials with positive coefficients, then those with negative
    /// ones, negated (`true`).
    fn by_sign(&self) -> [(bool, Poly); 2] {
        [false, true].map(|negative| {
            let part = (self.0.iter())
                .filter(|(_, c)| (c.sign() == Sign::Minus) == negative)
                .map(|(v, c)| (v.clone(), if negative { -c } else { c.clone() }))
                .collect();
            (negative, Poly(part))
        })
    }

    /// `self`, a polynomial in `Nat` atoms with no negative coefficient, as a
    /// term. A number comes second in a product, where it isn't unfolded into
    /// that many copies.
    fn as_term(&self, cx: &Ctx, lib: &Lib, reader: &Reader) -> Result<Term> {
        let mut monos = Vec::new();
        for (vars, c) in self.0.iter().rev() {
            let mut factors = Vec::new();
            for &v in vars {
                factors.push(cx.quote_unfolded(&reader.at_var(v).value)?);
            }
            if vars.is_empty() || *c != BigInt::from(1) {
                factors.push(nat_term(c.magnitude().clone()));
            }
            let product = (factors.into_iter())
                .reduce(|a, b| apps(Term::Def(lib.mul), vec![a, b]))
                .expect("a monomial has a factor");
            monos.push(product);
        }
        Ok((monos.into_iter())
            .reduce(|a, b| apps(Term::Def(lib.add), vec![a, b]))
            .unwrap_or_else(|| nat_term(0u32)))
    }
}

/// Why `a - b` on `Nat` is an atom.
/// With up to this many hypotheses, `algebra [..]` tries each one both ways round
/// (`2^n` polynomial comparisons); with more, only as written.
const MAX_FLIPPED_HYPS: usize = 6;

const SUBTRACTION: &str = "truncated subtraction isn't one of `algebra`'s operations";

/// Reading stopped at an unsolved metavariable.
struct Unknown;

/// An atom: a `Nat` or `Int` subterm `algebra` doesn't look inside.
struct Atom {
    value: Value,
    term: Term,
    sort: Sort,
    /// Why it's an atom, when it looks like arithmetic `algebra` doesn't do.
    unsupported: Option<&'static str>,
}

#[derive(Default)]
struct Reader {
    atoms: Vec<Atom>,
    /// Each atom's number in its sort's list.
    index: Vec<usize>,
    nats: usize,
    /// `Int` atoms, or the ring's: whichever the goal is between.
    ints: usize,
    /// The ring, when the goal is in one ([`Sort::Ring`]).
    ring: Option<RingAt>,
    /// A method of the ring's interfaces was met at a dictionary that isn't
    /// the ring's own, so it was left as an atom.
    other_dict: bool,
    /// Whether a `Nat` sum that is a product unfolded is read as the
    /// product ([`Reader::read_repeated_sum`]). On for the first reading,
    /// off for the second, made only when the first's proof didn't match
    /// its goal (`ring_goal`).
    products: bool,
}

/// The largest exponent `algebra` multiplies out: a power is a product of
/// that many copies of its base's normal form.
const MAX_EXPONENT: u32 = 64;

/// A definition applied to all its explicit and implicit arguments, kept as
/// the call (`Value::Call`) or stuck (`Value::Neutral`).
fn def_args(value: &Value) -> Option<(DefId, Vec<Value>)> {
    match value {
        Value::Neutral(Head::Def(id), spine) => {
            let args: Option<Vec<Value>> = spine
                .iter()
                .map(|e| match e {
                    Elim::App(v, _) => Some(v.clone()),
                    Elim::J { .. } | Elim::Proj(..) => None,
                })
                .collect();
            Some((*id, args?))
        }
        Value::Call(id, spine, _) if !stitchwort_core::value::is_call_field(spine) => Some((
            *id,
            stitchwort_core::value::call_args(spine)
                .into_iter()
                .map(|(v, _)| v)
                .collect(),
        )),
        _ => None,
    }
}

impl Reader {
    fn read(
        &mut self,
        cx: &Ctx,
        lib: &Lib,
        sort: Sort,
        value: &Value,
    ) -> Result<std::result::Result<Side, Unknown>> {
        let mut parts = Vec::new();
        let mut todo = vec![Todo::Read(sort, value.clone())];
        while let Some(next) = todo.pop() {
            let known = match next {
                Todo::Read(Sort::Nat, value) => {
                    self.read_nat(cx, lib, &value, &mut parts, &mut todo)?
                }
                Todo::Read(Sort::Int, value) => {
                    self.read_int(cx, lib, &value, &mut parts, &mut todo)?
                }
                Todo::Read(Sort::Ring, value) => {
                    self.read_ring(cx, lib, &value, &mut parts, &mut todo)?
                }
                Todo::Put(part, times) => {
                    parts.extend(std::iter::repeat_n(part, times));
                    Ok(())
                }
                Todo::Append(read) => {
                    parts.extend(read);
                    Ok(())
                }
                Todo::Copies { start, copies } => {
                    let copy = parts[start..].to_vec();
                    for _ in 1..copies {
                        parts.extend_from_slice(&copy);
                    }
                    Ok(())
                }
                Todo::Product { start, copies, end } => {
                    let mut factor = parts.split_off(start);
                    factor.push(Part::Mul(Sort::Nat));
                    todo.push(Todo::Append(factor));
                    match end {
                        None => parts.push(Part::Num(BigUint::from(copies + 1))),
                        Some(m) => {
                            let add = succs(BigUint::from(copies), &mut parts);
                            todo.push(Todo::Put(add, 1));
                            todo.push(Todo::Read(Sort::Nat, m));
                        }
                    }
                    Ok(())
                }
            };
            if let Err(u) = known {
                return Ok(Err(u));
            }
        }
        Ok(Ok(Side(parts)))
    }

    /// One step of reading a side in the ring. An operation is read where it
    /// is a call, before anything is unfolded: `Mod.add x y` unfolds to a
    /// record, which isn't arithmetic `algebra` knows. A value that is no
    /// operation is forced and looked at again (a `let`, a solved unknown);
    /// anything else is an atom, written as the call where it was one.
    fn read_ring(
        &mut self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
        parts: &mut Vec<Part>,
        todo: &mut Vec<Todo>,
    ) -> Result<std::result::Result<(), Unknown>> {
        if self.ring_op(cx, lib, value, todo)? || self.unfold_ring_call(cx, lib, value, todo)? {
            return Ok(Ok(()));
        }
        let forced = force(&cx.g(), value.clone())?;
        if let Value::Neutral(Head::Meta(_), _) = forced {
            return Ok(Err(Unknown));
        }
        if !matches!(value, Value::Call(..)) && self.ring_op(cx, lib, &forced, todo)? {
            return Ok(Ok(()));
        }
        let atom = if matches!(value, Value::Call(..)) {
            value.clone()
        } else {
            forced
        };
        let atom = self.atom(cx, lib, Sort::Ring, atom)?;
        parts.push(Part::Atom(Sort::Ring, atom));
        Ok(Ok(()))
    }

    /// A call of the user's own function, unfolded once and read if its body
    /// starts with one of the ring's operations (`double x` for
    /// `def double x := x + x`): whether it was. `Mod`'s own functions are
    /// never unfolded (each is a record), nor are the operations themselves,
    /// whose failure to read has a reason (another dictionary, an exponent
    /// too large).
    fn unfold_ring_call(
        &mut self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
        todo: &mut Vec<Todo>,
    ) -> Result<bool> {
        let Value::Call(id, spine, _) = value else {
            return Ok(false);
        };
        if stitchwort_core::value::is_call_field(spine) {
            return Ok(false);
        }
        let g = cx.g();
        let path = g.def(*id).path();
        if lib.generic().op(*id).is_some()
            || path.starts_with("Std.Mod.")
            || path.starts_with("Std.Rat.")
        {
            return Ok(false);
        }
        let unfolded = stitchwort_core::value::unfold_once(&g, *id, spine.clone())?;
        self.ring_op(cx, lib, &unfolded, todo)
    }

    /// Whether `value` is one of the ring's operations, with its operands,
    /// and (a method) with the ring's own dictionary; it is put in `todo`.
    fn ring_op(
        &mut self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
        todo: &mut Vec<Todo>,
    ) -> Result<bool> {
        let Some((id, args)) = def_args(value) else {
            return Ok(false);
        };
        let Some(op) = lib.generic().op(id) else {
            return Ok(false);
        };
        if args.len() != op.leading + op.kind.operands() {
            return Ok(false);
        }
        let ring = self.ring.as_ref().expect("reading a ring side");
        if let Some(which) = op.dict
            && !ring.is_dict(cx, which, &args[1])?
        {
            self.other_dict = true;
            return Ok(false);
        }
        let operands = &args[op.leading..];
        let (part, sort, operands) = match op.kind {
            OpKind::Add => (Part::Add(Sort::Ring), Sort::Ring, operands),
            OpKind::Mul => (Part::Mul(Sort::Ring), Sort::Ring, operands),
            OpKind::Sub => (Part::Sub(Sort::Ring), Sort::Ring, operands),
            OpKind::Neg => (Part::Neg(Sort::Ring), Sort::Ring, operands),
            OpKind::Zero => (Part::Zero, Sort::Ring, operands),
            OpKind::One => (Part::One, Sort::Ring, operands),
            OpKind::OfNat => (Part::OfNat(Sort::Ring), Sort::Nat, operands),
            OpKind::Pow => {
                let exponent = force(&cx.g(), operands[1].clone())?;
                let (k, base) = stitchwort_core::native::view(&cx.g(), &exponent)?;
                if base.is_some() || k > BigUint::from(MAX_EXPONENT) {
                    return Ok(false);
                }
                (Part::Pow(k), Sort::Ring, &operands[..1])
            }
        };
        operation(todo, part, sort, operands);
        Ok(true)
    }

    /// A folded call is read as its unfolding when that is arithmetic, and
    /// is otherwise an atom written as the call: `Some(atom value)`.
    fn unfold(
        &self,
        cx: &Ctx,
        lib: &Lib,
        sort: Sort,
        value: &Value,
    ) -> Result<(Value, Option<Value>)> {
        if !matches!(value, Value::Call(..)) {
            return Ok((force(&cx.g(), value.clone())?, None));
        }
        let forced = force(&cx.g(), value.clone())?;
        let arithmetic = match sort {
            Sort::Nat => {
                matches!(forced, Value::Nat(_) | Value::NatAdd(..))
                    || matches!(&forced, Value::Ctor(d, _, _) if *d == lib.nat)
                    || matches!(def_args(&forced), Some((id, _)) if id == lib.add || id == lib.mul)
            }
            Sort::Int => {
                matches!(&forced, Value::Ctor(d, _, _) if *d == lib.int)
                    || matches!(def_args(&forced), Some((id, _))
                        if [lib.int_add, lib.int_mul, lib.int_neg, lib.int_sub].contains(&id))
            }
            // A ring side is read by `read_ring`, which doesn't unfold.
            Sort::Ring => false,
        };
        Ok(if arithmetic {
            (forced, None)
        } else {
            (forced, Some(value.clone()))
        })
    }

    /// One step of reading a `Nat` side.
    fn read_nat(
        &mut self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
        parts: &mut Vec<Part>,
        todo: &mut Vec<Todo>,
    ) -> Result<std::result::Result<(), Unknown>> {
        let (value, folded) = self.unfold(cx, lib, Sort::Nat, value)?;
        if let Some(call) = folded {
            let atom = self.atom(cx, lib, Sort::Nat, call)?;
            parts.push(Part::Atom(Sort::Nat, atom));
            return Ok(Ok(()));
        }
        let (k, base) = stitchwort_core::native::view(&cx.g(), &value)?;
        let Some(base) = base else {
            parts.push(Part::Num(k));
            return Ok(Ok(()));
        };
        if k != BigUint::default() {
            todo.push(Todo::Put(succs(k, parts), 1));
            todo.push(Todo::Read(Sort::Nat, base));
            return Ok(Ok(()));
        }
        let base = force(&cx.g(), base)?;
        if let Value::Neutral(Head::Meta(_), _) = base {
            return Ok(Err(Unknown));
        }
        if let Some((id, args)) = def_args(&base)
            && let [a, b] = args.as_slice()
        {
            if id == lib.add {
                self.read_sum(cx, lib, a, b, parts.len(), todo)?;
                return Ok(Ok(()));
            }
            if id == lib.mul {
                operation(todo, Part::Mul(Sort::Nat), Sort::Nat, &args);
                return Ok(Ok(()));
            }
        }
        let atom = self.atom(cx, lib, Sort::Nat, base)?;
        parts.push(Part::Atom(Sort::Nat, atom));
        Ok(Ok(()))
    }

    /// The sum `a + b`, whose parts will start at `start`. One that
    /// [`repeated_sum`] finds to be a product unfolded is read as the
    /// product, `NMul count a`, which evaluates back to that same sum, so
    /// the reflected side stays as shallow as the product was written rather
    /// than as deep as its copies of `a`. Any other is read as the sum it
    /// is, `a` read once for all its copies; so is every sum when
    /// [`Reader::products`] is off.
    fn read_sum(
        &self,
        cx: &Ctx,
        lib: &Lib,
        a: &Value,
        b: &Value,
        start: usize,
        todo: &mut Vec<Todo>,
    ) -> Result<()> {
        let (copies, end, rest) = repeated_sum(cx, lib, a, b)?;
        let end = match end {
            SumEnd::Copy if self.products => Some(None),
            SumEnd::Times(m) if self.products => Some(Some(m)),
            _ => None,
        };
        if let Some(end) = end {
            todo.push(Todo::Product { start, copies, end });
        } else {
            todo.push(Todo::Put(Part::Add(Sort::Nat), copies));
            todo.push(Todo::Read(Sort::Nat, rest));
            todo.push(Todo::Copies { start, copies });
        }
        todo.push(Todo::Read(Sort::Nat, a.clone()));
        Ok(())
    }

    /// One step of reading an `Int` side.
    fn read_int(
        &mut self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
        parts: &mut Vec<Part>,
        todo: &mut Vec<Todo>,
    ) -> Result<std::result::Result<(), Unknown>> {
        // `Int.add a b` and friends kept as calls are read without unfolding.
        if let Value::Call(..) = value
            && let Some((id, args)) = def_args(value)
            && let Some(part) = int_op(lib, id, &args)
        {
            operation(todo, part, Sort::Int, &args);
            return Ok(Ok(()));
        }
        let (value, folded) = self.unfold(cx, lib, Sort::Int, value)?;
        if let Some(call) = folded {
            let atom = self.atom(cx, lib, Sort::Int, call)?;
            parts.push(Part::Atom(Sort::Int, atom));
            return Ok(Ok(()));
        }
        if let Value::Neutral(Head::Meta(_), _) = value {
            return Ok(Err(Unknown));
        }
        if let Value::Ctor(d, c, fields) = &value
            && *d == lib.int
            && let [n] = fields.as_ref()
        {
            let part = if (*d, *c) == lib.of_nat {
                Part::OfNat(Sort::Int)
            } else {
                debug_assert_eq!((*d, *c), lib.neg_succ);
                Part::NegSucc
            };
            operation(todo, part, Sort::Nat, std::slice::from_ref(n));
            return Ok(Ok(()));
        }
        if let Some((id, args)) = def_args(&value)
            && let Some(part) = int_op(lib, id, &args)
        {
            operation(todo, part, Sort::Int, &args);
            return Ok(Ok(()));
        }
        let atom = self.atom(cx, lib, Sort::Int, value)?;
        parts.push(Part::Atom(Sort::Int, atom));
        Ok(Ok(()))
    }

    /// The atom `value` is, adding it if it's new; its number in its sort's
    /// list.
    fn atom(&mut self, cx: &Ctx, lib: &Lib, sort: Sort, value: Value) -> Result<usize> {
        let term = cx.quote_unfolded(&value)?;
        for (i, a) in self.atoms.iter().enumerate() {
            if a.sort == sort && crate::matching::same(&a.term, &term) {
                return Ok(self.index[i]);
            }
        }
        for (i, a) in self.atoms.iter().enumerate() {
            if a.sort == sort && crate::omega::same_atom(cx, &a.value, &value) {
                return Ok(self.index[i]);
            }
        }
        let g = cx.g();
        let forced = force(&g, value.clone())?;
        let unsupported = match def_args(&forced) {
            Some((id, _)) if id == lib.sub => Some(SUBTRACTION),
            Some((id, _)) if id == lib.div || id == lib.int_div => {
                Some("division isn't one of `algebra`'s operations")
            }
            Some((id, _)) if id == lib.modulo || id == lib.int_mod => {
                Some("a remainder isn't one of `algebra`'s operations")
            }
            _ if def_args(&value).is_some_and(|(id, _)| &**g.def(id).path() == "Std.Nat.pow") => {
                Some("a power is multiplied out only when its exponent is a number")
            }
            _ if def_args(&value).is_some_and(|(id, _)| {
                [
                    "Std.Mod.pow",
                    "Std.Rat.pow",
                    "Std.CommutativeRing.pow",
                    "Std.CommutativeRing.%pow",
                ]
                .contains(&&**g.def(id).path())
            }) =>
            {
                Some("a power is multiplied out only when its exponent is a number, at most 64")
            }
            _ => None,
        };
        let n = match sort {
            Sort::Nat => &mut self.nats,
            Sort::Int | Sort::Ring => &mut self.ints,
        };
        let i = *n;
        *n += 1;
        self.atoms.push(Atom {
            value,
            term,
            sort,
            unsupported,
        });
        self.index.push(i);
        Ok(i)
    }

    /// The atom at variable `v` (`2i` for `Nat` atom `i`, `2j + 1` for `Int`
    /// atom `j`).
    fn at_var(&self, v: usize) -> &Atom {
        let (sort, i) = if v.is_multiple_of(2) {
            (Sort::Nat, v / 2)
        } else if self.ring.is_some() {
            (Sort::Ring, v / 2)
        } else {
            (Sort::Int, v / 2)
        };
        let k = (0..self.atoms.len())
            .find(|&k| self.atoms[k].sort == sort && self.index[k] == i)
            .expect("every variable is an atom");
        &self.atoms[k]
    }

    /// The atoms of `sort`, in order, as terms for the environment.
    fn env_list(&self, cx: &Ctx, lib: &Lib, sort: Sort) -> Result<Term> {
        let mut items = Vec::new();
        for (a, _) in self
            .atoms
            .iter()
            .zip(&self.index)
            .filter(|(a, _)| a.sort == sort)
        {
            items.push(cx.quote_folded(&a.value)?);
        }
        Ok(lib.list(items))
    }
}

/// An atom as a message shows it, in brackets when it has an operator.
fn atom_text(cx: &Ctx, atom: &Atom) -> String {
    let s = cx.show(&atom.value);
    // An operator outside brackets: `a - b`, but not `Nat.pow 10 (k + 1)`.
    let mut depth = 0i32;
    let mut top = String::new();
    for ch in s.chars() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            _ if depth == 0 => top.push(ch),
            _ => {}
        }
    }
    let operator = [
        " + ", " - ", " * ", " / ", " % ", " |> ", " && ", " || ", "=>", "if ",
    ]
    .iter()
    .any(|op| top.contains(op));
    if operator || s.starts_with('-') {
        format!("({s})")
    } else {
        s
    }
}

/// A monomial as source syntax, without its sign: `2 * b * m`, `x * x`, `3`.
fn mono_text(cx: &Ctx, reader: &Reader, vars: &[usize], c: &BigInt) -> String {
    let magnitude = c.magnitude();
    let mut parts: Vec<String> = Vec::new();
    if vars.is_empty() || *magnitude != BigUint::from(1u32) {
        parts.push(magnitude.to_string());
    }
    for &v in vars {
        parts.push(atom_text(cx, reader.at_var(v)));
    }
    parts.join(" * ")
}

/// A polynomial as source syntax, highest degree first: `b * m * p + 2 * b`.
fn poly_text(cx: &Ctx, reader: &Reader, p: &Poly) -> String {
    let mut monos: Vec<(&Vec<usize>, &BigInt)> = p.0.iter().collect();
    if monos.is_empty() {
        return "0".into();
    }
    monos.sort_by(|(a, _), (b, _)| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
    let mut out = String::new();
    for (k, (vars, c)) in monos.into_iter().enumerate() {
        let negative = c.sign() == Sign::Minus;
        let text = mono_text(cx, reader, vars, c);
        match (k, negative) {
            (0, false) => out.push_str(&text),
            (0, true) => {
                out.push('-');
                out.push_str(&text);
            }
            (_, false) => {
                out.push_str(" + ");
                out.push_str(&text);
            }
            (_, true) => {
                out.push_str(" - ");
                out.push_str(&text);
            }
        }
    }
    out
}

/// `E-ALGEBRA`: the two sides' normal forms differ.
#[allow(clippy::too_many_arguments)]
fn different(
    cx: &Ctx,
    reader: &Reader,
    sort: Sort,
    expected: &Value,
    left: &Poly,
    right: &Poly,
    with_hyps: bool,
    span: Span,
) -> Diagnostic {
    let diff = left.add(&right.neg());
    let pick = |positive: bool| -> Poly {
        Poly(
            diff.0
                .iter()
                .filter(|(_, c)| (c.sign() == Sign::Plus) == positive)
                .map(|(v, c)| (v.clone(), if positive { c.clone() } else { -c }))
                .collect(),
        )
    };
    let (more, less) = (pick(true), pick(false));
    let mut parts = Vec::new();
    if !more.0.is_empty() {
        parts.push(format!("`{}` more", poly_text(cx, reader, &more)));
    }
    if !less.0.is_empty() {
        parts.push(format!("`{}` less", poly_text(cx, reader, &less)));
    }
    let mut d = Diagnostic::error(
        "E-ALGEBRA",
        format!("`algebra` can't prove `{}`", cx.show(expected)),
    )
    .with_label(span, "the two sides are different polynomials");
    if with_hyps {
        d = d.with_note(
            "with the hypotheses `l = r` added, each times its coefficient, the left side plus every `r` against the right side plus every `l`:",
        );
    }
    d = d
        .with_note(format!("left:  {}", poly_text(cx, reader, left)))
        .with_note(format!("right: {}", poly_text(cx, reader, right)))
        .with_note(format!("the left side has {}", parts.join(" and ")));
    if with_hyps {
        d = d.with_note(format!(
            "left over: `{}`, the goal's left minus its right, minus each coefficient times its hypothesis's `l - r`; it has to be 0",
            poly_text(cx, reader, &diff)
        ));
    }
    for atom in reader.atoms.iter().filter(|a| a.unsupported.is_some()) {
        d = d.with_note(format!(
            "`{}` is an unknown to `algebra`: {}",
            cx.show(&atom.value),
            atom.unsupported.unwrap_or_default()
        ));
    }
    if sort == Sort::Ring && reader.other_dict {
        d = d.with_note(
            "the goal has `+`, `*` or other operations at an instance that isn't the one inside the type's `CommutativeRing` instance, so `algebra` reads them as unknowns; make the `CommutativeRing` instance's `Add` and `Mul` the type's own",
        );
    }
    let subtraction = |a: &&Atom| a.unsupported == Some(SUBTRACTION);
    if sort == Sort::Nat && reader.atoms.iter().any(|a| subtraction(&a)) {
        d = d.with_note(
            "`arithmetic` knows about `-` between `Nat`s, given the facts that bound it",
        );
    }
    d
}

/// `f a1 … an`.
/// Writes the proof and checks it the way the kernel will.
#[allow(clippy::too_many_arguments)]
fn emit(
    cx: &mut Ctx,
    lib: &Lib,
    sort: Sort,
    expected: &Value,
    reader: &Reader,
    a: &Side,
    b: &Side,
    sides: &[(Side, Side)],
    hyps: &[Hyp],
    span: Span,
) -> Result<Term> {
    let env = match sort {
        Sort::Ring => lib.ctor(
            lib.generic().mk_renv,
            vec![
                reader.env_list(cx, lib, Sort::Nat)?,
                reader.env_list(cx, lib, Sort::Ring)?,
            ],
        ),
        _ => lib.ctor(
            lib.mk_env,
            vec![
                reader.env_list(cx, lib, Sort::Nat)?,
                reader.env_list(cx, lib, Sort::Int)?,
            ],
        ),
    };
    let (ta, tb) = (a.term(lib), b.term(lib));
    let poly = match sort {
        Sort::Nat => lib.npoly,
        Sort::Int => lib.zpoly,
        Sort::Ring => lib.generic().rpoly,
    };
    let add = match sort {
        Sort::Nat => lib.nadd,
        Sort::Int => lib.zadd,
        Sort::Ring => lib.generic().radd,
    };
    // The sides the normal forms are of.
    let (checked_a, checked_b) = if sides.is_empty() {
        (ta.clone(), tb.clone())
    } else {
        let sum = |pick: &dyn Fn(&(Side, Side)) -> Term| -> Term {
            let zero = Side::zero(sort).term(lib);
            sides
                .iter()
                .rev()
                .fold(zero, |acc, s| lib.ctor(add, vec![pick(s), acc]))
        };
        (
            lib.ctor(add, vec![ta.clone(), sum(&|(_, r)| r.term(lib))]),
            lib.ctor(add, vec![tb.clone(), sum(&|(l, _)| l.term(lib))]),
        )
    };
    let na = cx.eval(&Term::app(Term::Def(poly), checked_a))?;
    let nb = cx.eval(&Term::app(Term::Def(poly), checked_b))?;
    if !cx.unify(&na, &nb)? {
        return Err(internal(
            span,
            "the library's normal forms of the two sides differ, but the compiler's agree".into(),
        ));
    }
    let (prove, prove_with) = match sort {
        Sort::Nat => (lib.prove_nat, lib.prove_nat_with),
        Sort::Int => (lib.prove_int, lib.prove_int_with),
        Sort::Ring => (lib.generic().prove, lib.generic().prove_with),
    };
    let mut args: Vec<(Term, Icit)> = Vec::new();
    if let Some(ring) = &reader.ring {
        args.push((ring.ty.clone(), Icit::Implicit));
        args.push((ring.dict.clone(), Icit::Auto));
    }
    args.extend([env, ta, tb].map(|t| (t, Icit::Explicit)));
    let (term, which) = if sides.is_empty() {
        let term = apps(
            Term::Def(prove),
            [args.clone(), vec![(Term::Refl, Icit::Explicit)]].concat(),
        );
        (term, prove)
    } else {
        let pairs = lib.list(
            sides
                .iter()
                .map(|(l, r)| lib.ctor(lib.mk_pair, vec![l.term(lib), r.term(lib)]))
                .collect(),
        );
        let mut proofs = Term::ctor(lib.unit, 0, Vec::new());
        for h in hyps.iter().rev() {
            proofs = Term::ctor(lib.and, 0, vec![h.proof.clone(), proofs]);
        }
        args.push((pairs, Icit::Explicit));
        let term = apps(
            Term::Def(prove_with),
            [
                args.clone(),
                vec![(Term::Refl, Icit::Explicit), (proofs, Icit::Explicit)],
            ]
            .concat(),
        );
        (term, prove_with)
    };
    // The statement the theorem proves, and (with hypotheses) what their
    // proofs must prove; neither depends on `ok`.
    let g = cx.g();
    let shape = || {
        internal(
            span,
            "`Std.Ring.prove…` has fewer parameters than expected".into(),
        )
    };
    let mut ty = g.def(which).ty_value().clone();
    for (arg, _) in &args {
        let Value::Pi(_, _, _, cod, _) = force(&g, ty)? else {
            return Err(shape());
        };
        ty = cod.apply(&g, cx.eval(arg)?)?;
    }
    let Value::Pi(_, _, dom, cod, _) = force(&g, ty)? else {
        return Err(shape());
    };
    ty = cod.apply(&g, cx.fresh_var(&dom))?;
    if !sides.is_empty() {
        let Value::Pi(_, _, dom, cod, _) = force(&g, ty)? else {
            return Err(shape());
        };
        let mut meaning = force(&g, (*dom).clone())?;
        for h in hyps {
            let Value::Data(d, params) = &meaning else {
                return Err(shape());
            };
            if *d != lib.and || params.len() != 2 {
                return Err(shape());
            }
            if !cx.unify(&params[0], &h.ty)? {
                return Err(internal(
                    span,
                    format!(
                        "the hypothesis `{}` is quoted as `{}`",
                        cx.show(&h.ty),
                        cx.show(&params[0])
                    ),
                ));
            }
            meaning = force(&g, params[1].clone())?;
        }
        ty = cod.apply(&g, cx.fresh_var(&dom))?;
    }
    // A goal stuck on an unknown solved since (`?1 x`, in a field projection,
    // say) computes once read again.
    if !cx.unify(&ty, expected)? && !cx.unify(&ty, &cx.eval(&cx.quote_folded(expected)?)?)? {
        return Err(internal(
            span,
            format!(
                "the quoted goal means `{}`, not the goal `{}`",
                cx.show(&ty),
                cx.show(expected)
            ),
        ));
    }
    Ok(term)
}

#[cfg(test)]
mod tests {
    use super::*;
    use stitchwort_syntax::SourceMap;

    /// The terms of an entry, each as `(negative, coefficients, hypothesis)`
    /// in source text, and whether a `-` was written.
    fn split(text: &str) -> (Vec<(bool, Vec<String>, String)>, bool) {
        let mut sources = SourceMap::new();
        let file = sources.add("test", text);
        let expr = stitchwort_syntax::parse_expression(file, text).expect("parses");
        let source = |e: &Expr| {
            let span = e.span();
            text[span.start as usize..span.end as usize].to_string()
        };
        let mut terms = Vec::new();
        let mut minus = false;
        split_fact(&expr, false, Vec::new(), &mut minus, &mut terms);
        let terms = terms
            .iter()
            .map(|t| {
                (
                    t.negative,
                    t.coefficients.iter().map(|c| source(c)).collect(),
                    source(t.proof),
                )
            })
            .collect();
        (terms, minus)
    }

    fn term(negative: bool, coefficients: &[&str], proof: &str) -> (bool, Vec<String>, String) {
        (
            negative,
            coefficients.iter().map(|c| c.to_string()).collect(),
            proof.to_string(),
        )
    }

    #[test]
    fn a_bare_hypothesis_is_one_term() {
        assert_eq!(split("h"), (vec![term(false, &[], "h")], false));
        assert_eq!(
            split("Eq.flipped h"),
            (vec![term(false, &[], "Eq.flipped h")], false)
        );
    }

    #[test]
    fn coefficients_go_in_front() {
        assert_eq!(split("4 * h"), (vec![term(false, &["4"], "h")], false));
        assert_eq!(
            split("2 * x * h"),
            (vec![term(false, &["2 * x"], "h")], false)
        );
        assert_eq!(
            split("2 * (x * h)"),
            (vec![term(false, &["2", "x"], "h")], false)
        );
    }

    #[test]
    fn a_minus_negates_and_is_noted() {
        assert_eq!(split("-h"), (vec![term(true, &[], "h")], true));
        assert_eq!(split("-4 * h"), (vec![term(true, &["4"], "h")], true));
        assert_eq!(split("-(-h)"), (vec![term(false, &[], "h")], true));
    }

    #[test]
    fn sums_and_differences_are_several_terms() {
        assert_eq!(
            split("3 * h1 - h2 + x * h3"),
            (
                vec![
                    term(false, &["3"], "h1"),
                    term(true, &[], "h2"),
                    term(false, &["x"], "h3")
                ],
                true
            )
        );
    }
}

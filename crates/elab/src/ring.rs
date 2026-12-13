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
        Err(d) if d.code == INTERNAL => {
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
    let Some(flips) = (0..tries).find(|&flips| {
        let (left, right) = checked(flips);
        left == right
    }) else {
        let (left, right) = checked(0);
        return Err(different(
            cx,
            &reader,
            sort,
            expected,
            &left,
            &right,
            !hyps.is_empty(),
            span,
        ));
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
    let hyps = flipped_hyps;
    emit(
        cx, lib, sort, expected, &reader, &a, &b, &sides, &hyps, span,
    )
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
            internal(
                span,
                format!("`{key}` isn't available (the library file that declares it isn't loaded)"),
            )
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

/// The code of [`internal`]'s error.
const INTERNAL: &str = "E-ALGEBRA-INTERNAL";

fn internal(span: Span, message: String) -> Diagnostic {
    Diagnostic::error(INTERNAL, "`algebra` made a proof that doesn't check")
        .with_label(span, message)
        .with_note("this is a bug in the compiler's `algebra`, not in the program")
}

/// A side read as syntax: `Nat`-valued or `Int`-valued.
#[derive(Clone, Debug)]
enum N {
    Atom(usize),
    Num(BigUint),
    Add(Box<N>, Box<N>),
    Mul(Box<N>, Box<N>),
    Succ(Box<N>),
}

/// A link of a `Nat` chain being read, around the rest of the chain.
enum NatLink {
    /// `k` `Succ`s: `N::Succ` for one, `k + rest` for more.
    Succs(BigUint),
    /// The sum of this left operand and the rest.
    Add(N),
    /// The product of this left operand and the rest.
    Mul(N),
}

impl NatLink {
    fn wrap(self, rest: N) -> N {
        match self {
            NatLink::Succs(k) if k == BigUint::from(1u32) => N::Succ(Box::new(rest)),
            NatLink::Succs(k) => N::Add(Box::new(N::Num(k)), Box::new(rest)),
            NatLink::Add(a) => N::Add(Box::new(a), Box::new(rest)),
            NatLink::Mul(a) => N::Mul(Box::new(a), Box::new(rest)),
        }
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

/// What a step of reading a `Nat` side found.
enum NatStep {
    /// The whole of what was left.
    Done(N),
    /// A link, and the value the rest of the chain is.
    Link(NatLink, Value),
    /// `count` links adding the same left operand, and the rest.
    Sums(N, usize, Value),
}

#[derive(Clone, Debug)]
enum Z {
    Atom(usize),
    Add(Box<Z>, Box<Z>),
    Mul(Box<Z>, Box<Z>),
    Neg(Box<Z>),
    Sub(Box<Z>, Box<Z>),
    OfNat(N),
    NegSucc(N),
}

/// A side in a commutative ring (`Std.Ring.RExpr`).
#[derive(Clone, Debug)]
enum R {
    Atom(usize),
    Nat(N),
    Zero,
    One,
    Add(Box<R>, Box<R>),
    Mul(Box<R>, Box<R>),
    Neg(Box<R>),
    Sub(Box<R>, Box<R>),
    Pow(Box<R>, BigUint),
}

#[derive(Clone, Debug)]
enum Side {
    N(N),
    Z(Z),
    R(R),
}

impl Side {
    fn zero(sort: Sort) -> Side {
        match sort {
            Sort::Nat => Side::N(N::Num(BigUint::default())),
            Sort::Int => Side::Z(Z::OfNat(N::Num(BigUint::default()))),
            Sort::Ring => Side::R(R::Zero),
        }
    }

    fn poly(&self) -> Poly {
        match self {
            Side::N(n) => n.poly(),
            Side::Z(z) => z.poly(),
            Side::R(r) => r.poly(),
        }
    }

    fn term(&self, lib: &Lib) -> Term {
        match self {
            Side::N(n) => n.term(lib),
            Side::Z(z) => z.term(lib),
            Side::R(r) => r.term(lib),
        }
    }
}

impl R {
    // Depth: the side's own nesting, as `N::poly` and `Z::poly`.
    fn poly(&self) -> Poly {
        match self {
            R::Atom(i) => Poly::var(2 * i + 1),
            R::Nat(n) => n.poly(),
            R::Zero => Poly::default(),
            R::One => Poly::constant(BigInt::from(1)),
            R::Add(a, b) => a.poly().add(&b.poly()),
            R::Mul(a, b) => a.poly().mul(&b.poly()),
            R::Neg(a) => a.poly().neg(),
            R::Sub(a, b) => a.poly().add(&b.poly().neg()),
            R::Pow(a, k) => {
                let base = a.poly();
                let mut p = Poly::constant(BigInt::from(1));
                let mut i = BigUint::default();
                while &i < k {
                    p = base.mul(&p);
                    i += 1u32;
                }
                p
            }
        }
    }

    // Depth: the side's own nesting, as `N::term` and `Z::term`.
    fn term(&self, lib: &Lib) -> Term {
        let g = lib.generic();
        let ctor = |which: (DataId, usize), fields: Vec<Term>| Term::ctor(which.0, which.1, fields);
        match self {
            R::Atom(i) => ctor(g.ratom, vec![nat_term(*i as u64)]),
            R::Nat(n) => ctor(g.rnat, vec![n.term(lib)]),
            R::Zero => ctor(g.rzero, Vec::new()),
            R::One => ctor(g.rone, Vec::new()),
            R::Add(a, b) => ctor(g.radd, vec![a.term(lib), b.term(lib)]),
            R::Mul(a, b) => ctor(g.rmul, vec![a.term(lib), b.term(lib)]),
            R::Neg(a) => ctor(g.rneg, vec![a.term(lib)]),
            R::Sub(a, b) => ctor(g.rsub, vec![a.term(lib), b.term(lib)]),
            R::Pow(a, k) => ctor(g.rpow, vec![a.term(lib), nat_term(k.clone())]),
        }
    }
}

impl N {
    fn poly(&self) -> Poly {
        match self {
            N::Atom(i) => Poly::var(2 * i),
            N::Num(k) => Poly::constant(BigInt::from(k.clone())),
            N::Add(a, b) => a.poly().add(&b.poly()),
            N::Mul(a, b) => a.poly().mul(&b.poly()),
            N::Succ(a) => a.poly().add(&Poly::constant(BigInt::from(1))),
        }
    }

    fn term(&self, lib: &Lib) -> Term {
        match self {
            N::Atom(i) => lib.ctor(lib.natom, vec![nat_term(*i as u64)]),
            N::Num(k) => lib.ctor(lib.nnum, vec![nat_term(k.clone())]),
            N::Add(a, b) => lib.ctor(lib.nadd, vec![a.term(lib), b.term(lib)]),
            N::Mul(a, b) => lib.ctor(lib.nmul, vec![a.term(lib), b.term(lib)]),
            N::Succ(a) => lib.ctor(lib.nsucc, vec![a.term(lib)]),
        }
    }
}

impl Z {
    fn poly(&self) -> Poly {
        match self {
            Z::Atom(i) => Poly::var(2 * i + 1),
            Z::Add(a, b) => a.poly().add(&b.poly()),
            Z::Mul(a, b) => a.poly().mul(&b.poly()),
            Z::Neg(a) => a.poly().neg(),
            Z::Sub(a, b) => a.poly().add(&b.poly().neg()),
            Z::OfNat(n) => n.poly(),
            Z::NegSucc(n) => n.poly().add(&Poly::constant(BigInt::from(1))).neg(),
        }
    }

    fn term(&self, lib: &Lib) -> Term {
        match self {
            Z::Atom(i) => lib.ctor(lib.zatom, vec![nat_term(*i as u64)]),
            Z::Add(a, b) => lib.ctor(lib.zadd, vec![a.term(lib), b.term(lib)]),
            Z::Mul(a, b) => lib.ctor(lib.zmul, vec![a.term(lib), b.term(lib)]),
            Z::Neg(a) => lib.ctor(lib.zneg, vec![a.term(lib)]),
            Z::Sub(a, b) => lib.ctor(lib.zsub, vec![a.term(lib), b.term(lib)]),
            Z::OfNat(n) => lib.ctor(lib.zofnat, vec![n.term(lib)]),
            Z::NegSucc(n) => lib.ctor(lib.znegsucc, vec![n.term(lib)]),
        }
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
        Ok(match sort {
            Sort::Nat => self.read_nat(cx, lib, value)?.map(Side::N),
            Sort::Int => self.read_int(cx, lib, value)?.map(Side::Z),
            Sort::Ring => self.read_ring(cx, lib, value)?.map(Side::R),
        })
    }

    /// A side in the ring. An operation is read where it is a call, before
    /// anything is unfolded: `Mod.add x y` unfolds to a record, which isn't
    /// arithmetic `algebra` knows. A value that is no operation is forced
    /// and looked at again (a `let`, a solved unknown); anything else is
    /// an atom, written as the call where it was one.
    fn read_ring(
        &mut self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
    ) -> Result<std::result::Result<R, Unknown>> {
        if let Some(r) = self.ring_op(cx, lib, value)? {
            return Ok(r);
        }
        if let Some(r) = self.unfold_ring_call(cx, lib, value)? {
            return Ok(r);
        }
        let forced = force(&cx.g(), value.clone())?;
        if let Value::Neutral(Head::Meta(_), _) = forced {
            return Ok(Err(Unknown));
        }
        if !matches!(value, Value::Call(..))
            && let Some(r) = self.ring_op(cx, lib, &forced)?
        {
            return Ok(r);
        }
        let atom = if matches!(value, Value::Call(..)) {
            value.clone()
        } else {
            forced
        };
        Ok(Ok(R::Atom(self.atom(cx, lib, Sort::Ring, atom)?)))
    }

    /// A call of the user's own function, unfolded once and read if its body
    /// starts with one of the ring's operations (`double x` for
    /// `def double x := x + x`). `Mod`'s own functions are never unfolded
    /// (each is a record), nor are the operations themselves, whose
    /// failure to read has a reason (another dictionary, an exponent too
    /// large).
    fn unfold_ring_call(
        &mut self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
    ) -> Result<Option<std::result::Result<R, Unknown>>> {
        let Value::Call(id, spine, _) = value else {
            return Ok(None);
        };
        if stitchwort_core::value::is_call_field(spine) {
            return Ok(None);
        }
        let g = cx.g();
        let path = g.def(*id).path();
        if lib.generic().op(*id).is_some()
            || path.starts_with("Std.Mod.")
            || path.starts_with("Std.Rat.")
        {
            return Ok(None);
        }
        let unfolded = stitchwort_core::value::unfold_once(&g, *id, spine.clone())?;
        match def_args(&unfolded) {
            Some((head, _)) if lib.generic().op(head).is_some() => self.ring_op(cx, lib, &unfolded),
            _ => Ok(None),
        }
    }

    /// `value` read as one of the ring's operations, if it is one with its
    /// operands, and (a method) with the ring's own dictionary.
    fn ring_op(
        &mut self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
    ) -> Result<Option<std::result::Result<R, Unknown>>> {
        let Some((id, args)) = def_args(value) else {
            return Ok(None);
        };
        let Some(op) = lib.generic().op(id) else {
            return Ok(None);
        };
        if args.len() != op.leading + op.kind.operands() {
            return Ok(None);
        }
        let ring = self.ring.as_ref().expect("reading a ring side");
        if let Some(which) = op.dict
            && !ring.is_dict(cx, which, &args[1])?
        {
            self.other_dict = true;
            return Ok(None);
        }
        let operands = &args[op.leading..];
        macro_rules! side {
            ($v:expr) => {
                match self.read_ring(cx, lib, $v)? {
                    Ok(r) => Box::new(r),
                    Err(u) => return Ok(Some(Err(u))),
                }
            };
        }
        Ok(Some(Ok(match op.kind {
            OpKind::Add => R::Add(side!(&operands[0]), side!(&operands[1])),
            OpKind::Mul => R::Mul(side!(&operands[0]), side!(&operands[1])),
            OpKind::Sub => R::Sub(side!(&operands[0]), side!(&operands[1])),
            OpKind::Neg => R::Neg(side!(&operands[0])),
            OpKind::Zero => R::Zero,
            OpKind::One => R::One,
            OpKind::OfNat => match self.read_nat(cx, lib, &operands[0])? {
                Ok(n) => R::Nat(n),
                Err(u) => return Ok(Some(Err(u))),
            },
            OpKind::Pow => {
                let exponent = force(&cx.g(), operands[1].clone())?;
                let (k, base) = stitchwort_core::native::view(&cx.g(), &exponent)?;
                if base.is_some() || k > BigUint::from(MAX_EXPONENT) {
                    return Ok(None);
                }
                R::Pow(side!(&operands[0]), k)
            }
        })))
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

    /// A `Nat` side. Chains are read by a loop rather than a level of
    /// recursion a link: `Nat.mul` unfolds a literal factor one copy at a
    /// time (`571 * w` to `w + 570 * w`), and `Nat.add` a literal summand
    /// one `Succ` at a time, so either would nest as deep as the number.
    /// Only a sum's or product's left operand is read by recursion; the
    /// side read, and the order its atoms are met, are a recursive read's.
    // Depth: the nesting of left operands of sums and products.
    fn read_nat(
        &mut self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
    ) -> Result<std::result::Result<N, Unknown>> {
        let mut outer: Vec<NatLink> = Vec::new();
        let mut value = value.clone();
        let innermost = loop {
            match self.read_nat_link(cx, lib, &value)? {
                Ok(NatStep::Done(n)) => break n,
                Ok(NatStep::Link(link, rest)) => {
                    outer.push(link);
                    value = rest;
                }
                Ok(NatStep::Sums(a, count, rest)) => {
                    outer.extend(std::iter::repeat_n(a, count).map(NatLink::Add));
                    value = rest;
                }
                Err(u) => return Ok(Err(u)),
            }
        };
        Ok(Ok(outer
            .into_iter()
            .rev()
            .fold(innermost, |inner, link| link.wrap(inner))))
    }

    /// One step of [`Reader::read_nat`]: `value` read whole, or the
    /// outermost link of a chain (its left operand read) and the rest.
    // Depth: the nesting of left operands, through `read_nat`.
    #[inline(never)]
    fn read_nat_link(
        &mut self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
    ) -> Result<std::result::Result<NatStep, Unknown>> {
        let (value, folded) = self.unfold(cx, lib, Sort::Nat, value)?;
        if let Some(call) = folded {
            return Ok(Ok(NatStep::Done(N::Atom(self.atom(
                cx,
                lib,
                Sort::Nat,
                call,
            )?))));
        }
        let (k, base) = stitchwort_core::native::view(&cx.g(), &value)?;
        let Some(base) = base else {
            return Ok(Ok(NatStep::Done(N::Num(k))));
        };
        if k != BigUint::default() {
            return Ok(Ok(NatStep::Link(NatLink::Succs(k), base)));
        }
        let base = force(&cx.g(), base)?;
        if let Value::Neutral(Head::Meta(_), _) = base {
            return Ok(Err(Unknown));
        }
        if let Some((id, args)) = def_args(&base)
            && id == lib.add
            && let [a, b] = args.as_slice()
        {
            let (copies, end, rest) = repeated_sum(cx, lib, a, b)?;
            return self.read_repeated_sum(cx, lib, a, copies, end, rest);
        }
        if let Some((id, args)) = def_args(&base)
            && id == lib.mul
            && let [a, b] = args.as_slice()
        {
            let a = match self.read_nat(cx, lib, a)? {
                Ok(t) => t,
                Err(u) => return Ok(Err(u)),
            };
            return Ok(Ok(NatStep::Link(NatLink::Mul(a), b.clone())));
        }
        Ok(Ok(NatStep::Done(N::Atom(self.atom(
            cx,
            lib,
            Sort::Nat,
            base,
        )?))))
    }

    /// A sum that [`repeated_sum`] found starts with `copies` copies of
    /// `a`. One that is a product unfolded is read as the product, `NMul
    /// count a`, which evaluates back to that same sum, so the reflected
    /// side stays as shallow as the product was written rather than
    /// `copies` deep. Any other is read as the sum it is, `a` read once for
    /// all its copies; so is every sum when [`Reader::products`] is off.
    fn read_repeated_sum(
        &mut self,
        cx: &Ctx,
        lib: &Lib,
        a: &Value,
        copies: usize,
        end: SumEnd,
        rest: Value,
    ) -> Result<std::result::Result<NatStep, Unknown>> {
        let a = match self.read_nat(cx, lib, a)? {
            Ok(t) => t,
            Err(u) => return Ok(Err(u)),
        };
        if !self.products || matches!(end, SumEnd::Other) {
            return Ok(Ok(NatStep::Sums(a, copies, rest)));
        }
        let count = match end {
            SumEnd::Other => unreachable!("read as a sum above"),
            SumEnd::Copy => N::Num(BigUint::from(copies + 1)),
            SumEnd::Times(m) => match self.read_nat(cx, lib, &m)? {
                Ok(m) => NatLink::Succs(BigUint::from(copies)).wrap(m),
                Err(u) => return Ok(Err(u)),
            },
        };
        Ok(Ok(NatStep::Done(N::Mul(Box::new(count), Box::new(a)))))
    }

    fn read_int(
        &mut self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
    ) -> Result<std::result::Result<Z, Unknown>> {
        // `Int.add a b` and friends kept as calls are read without unfolding.
        if let Value::Call(..) = value
            && let Some((id, args)) = def_args(value)
            && let Some(z) = self.int_op(cx, lib, id, &args)?
        {
            return Ok(z);
        }
        let (value, folded) = self.unfold(cx, lib, Sort::Int, value)?;
        if let Some(call) = folded {
            return Ok(Ok(Z::Atom(self.atom(cx, lib, Sort::Int, call)?)));
        }
        if let Value::Neutral(Head::Meta(_), _) = value {
            return Ok(Err(Unknown));
        }
        if let Value::Ctor(d, c, fields) = &value
            && *d == lib.int
            && let [n] = fields.as_ref()
        {
            let n = match self.read_nat(cx, lib, n)? {
                Ok(t) => t,
                Err(u) => return Ok(Err(u)),
            };
            return Ok(Ok(if (*d, *c) == lib.of_nat {
                Z::OfNat(n)
            } else {
                debug_assert_eq!((*d, *c), lib.neg_succ);
                Z::NegSucc(n)
            }));
        }
        if let Some((id, args)) = def_args(&value)
            && let Some(z) = self.int_op(cx, lib, id, &args)?
        {
            return Ok(z);
        }
        Ok(Ok(Z::Atom(self.atom(cx, lib, Sort::Int, value)?)))
    }

    /// `Int.add`, `Int.mul`, `Int.neg` or `Int.sub` applied to `args`.
    fn int_op(
        &mut self,
        cx: &Ctx,
        lib: &Lib,
        id: DefId,
        args: &[Value],
    ) -> Result<Option<std::result::Result<Z, Unknown>>> {
        let binary = [lib.int_add, lib.int_mul, lib.int_sub];
        if binary.contains(&id)
            && let [a, b] = args
        {
            let a = match self.read_int(cx, lib, a)? {
                Ok(t) => Box::new(t),
                Err(u) => return Ok(Some(Err(u))),
            };
            let b = match self.read_int(cx, lib, b)? {
                Ok(t) => Box::new(t),
                Err(u) => return Ok(Some(Err(u))),
            };
            return Ok(Some(Ok(if id == lib.int_add {
                Z::Add(a, b)
            } else if id == lib.int_mul {
                Z::Mul(a, b)
            } else {
                Z::Sub(a, b)
            })));
        }
        if id == lib.int_neg
            && let [a] = args
        {
            return Ok(Some(match self.read_int(cx, lib, a)? {
                Ok(t) => Ok(Z::Neg(Box::new(t))),
                Err(u) => Err(u),
            }));
        }
        Ok(None)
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

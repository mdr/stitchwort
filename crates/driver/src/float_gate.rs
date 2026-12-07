//! The first gate of `Float`'s stage 1a (docs/proposals/float.md §3.4, D731):
//! the kernel's float natives agree with the definitions they replace as
//! whole terms, proofs included, and their results are the same records the
//! literal elaborator builds.
//!
//! Each check runs in a fresh session per mode of evaluation ([`Mode`]), and
//! compares normal forms (terms read back from values), never just `.bits`
//! or a `DecEq` answer, which would hide a difference in a proof field. The
//! same normal forms are then compared across the modes. It lives here,
//! rather than in a test, so the browser playground's WebAssembly build can
//! run it too (`stitchwort_web::float_gate`): the gate is to pass on both
//! kernels.

use std::rc::Rc;
use std::time::Duration;

use stitchwort_core::budget::Instant;

use num_bigint::BigInt;
use stitchwort_core::float::{self, FloatNative};
use stitchwort_core::native::nat_value;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{apply, eval, quote};
use stitchwort_core::{DefId, Ev, Limits, Term, Value};

use crate::driver::Session;

/// Which natives the kernel uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Every native on: how programs are checked.
    NativesOn,
    /// The float natives off, the number natives on: the float definitions
    /// unfold, and compute on their bits with the number natives.
    FloatNativesOff,
    /// Every native off (the test cache's `n0` mode).
    AllNativesOff,
}

impl Mode {
    pub fn name(self) -> &'static str {
        match self {
            Mode::NativesOn => "natives on",
            Mode::FloatNativesOff => "float natives off",
            Mode::AllNativesOff => "all natives off",
        }
    }
}

/// The program the checks are about. Its theorems are §3.4's `byComputing` rows,
/// checked by the kernel as the program loads; its definitions are the
/// terms whose normal forms are compared.
pub const PROGRAM: &str = r#"import Std (Float)

theorem sumHalves: (0.5 + 0.25: Float) = 0.75 := byComputing
theorem sumTenths: (0.1 + 0.2: Float) = 0.30000000000000004 := byComputing
theorem plusNegative: (0.0 + (-1.0): Float) = -1.0 := byComputing
theorem minusToNegative: (1.0 - 2.0: Float) = -1.0 := byComputing
theorem negNegLiteral: Float.neg (Float.neg 1.5) = 1.5 := byComputing
theorem negNaN: Float.neg Float.nan = Float.nan := byComputing
theorem negNegAny (x: Float): Float.neg (Float.neg x) = x := Float.negNeg x

def sumHalvesLeft: Float := 0.5 + 0.25
def sumHalvesRight: Float := 0.75
def sumTenthsLeft: Float := 0.1 + 0.2
def sumTenthsRight: Float := 0.30000000000000004
def plusNegativeLeft: Float := 0.0 + (-1.0)
def minusToNegativeLeft: Float := 1.0 - 2.0
def negativeOne: Float := -1.0
def negNegLeft: Float := Float.neg (Float.neg 1.5)
def negNegRight: Float := 1.5
def negNaNLeft: Float := Float.neg Float.nan
def nanItself: Float := Float.nan
def decSame: Decidable ((1.5: Float) = 1.5) := Float.decEq 1.5 1.5
def decDifferent: Decidable ((1.5: Float) = -1.5) := Float.decEq 1.5 (-1.5)
def decZeros: Decidable ((0.0: Float) = -0.0) := Float.decEq 0.0 (-0.0)
def decNaN: Decidable (Float.nan = Float.nan) := Float.decEq Float.nan Float.nan
def isNaNOfNaN: Bool := Float.isNaN Float.nan
def isNaNOfOne: Bool := Float.isNaN 1.0

theorem product: (0.1 * 3.0: Float) = 0.30000000000000004 := byComputing
theorem quotient: 1.0 / 0.0 = Float.infinity := byComputing
theorem negQuotient: 1.0 / -0.0 = -Float.infinity := byComputing
theorem nanQuotient: 0.0 / 0.0 = Float.nan := byComputing
theorem remainder: (-5.5 % 2.0: Float) = -1.5 := byComputing
theorem roundBelowHalf: Float.round 0.49999999999999994 = 0.0 := byComputing
theorem roundMinusHalf: Float.round (-0.5) = -0.0 := byComputing
theorem roundMinusZero: Float.round (-0.0) = -0.0 := byComputing
theorem roundLarge: Float.round 4503599627370497 = 4503599627370497 := byComputing
theorem roundTie: Float.round (-2.5) = -2.0 := byComputing
theorem floorHalf: Float.floor (-0.5) = -1.0 := byComputing
theorem ceilHalf: Float.ceil (-0.5) = -0.0 := byComputing
theorem truncHalf: Float.trunc (-1.5) = -1.0 := byComputing
theorem sqrtFour: Float.sqrt 4.0 = 2.0 := byComputing
theorem sqrtNegative: Float.sqrt (-1.0) = Float.nan := byComputing
theorem sqrtNegZero: Float.sqrt (-0.0) = -0.0 := byComputing
theorem sqrtInfinity: Float.sqrt Float.infinity = Float.infinity := byComputing
theorem ofIntNegative: Float.ofInt (-3) = -3.0 := byComputing
theorem ofIntZero: Float.ofInt 0 = 0.0 := byComputing
theorem ofNatTie: Float.ofNat 9007199254740993 = 9007199254740992 := byComputing
theorem toIntNegZero: Float.toInt (-0.0) = Some 0 := byComputing
theorem toIntBig: Float.toInt 1e100 = Some 10000000000000000159028911097599180468360808563945281389781327557747838772170381060813469985856815104 := byComputing
theorem toIntHalf: Float.toInt 0.5 = None := byComputing
theorem zerosOrdered: (-0.0: Float) < 0.0 := byComputing
theorem nanGreatest: Float.compare Float.nan Float.infinity = Greater := byComputing
theorem ieeeZeros: Float.ieeeLt (-0.0) 0.0 = False := byComputing
theorem ieeeZerosLe: Float.ieeeLe 0.0 (-0.0) = True := byComputing
theorem sourceNaN: Float.toSource Float.nan = "Float.nan" := byComputing
theorem sourceNegZero: Float.toSource (-0.0) = "-0.0" := byComputing

def productLeft: Float := 0.1 * 3.0
def productRight: Float := 0.30000000000000004
def quotientLeft: Float := 1.0 / 0.0
def infinityItself: Float := Float.infinity
def negQuotientLeft: Float := 1.0 / -0.0
def negInfinity: Float := -Float.infinity
def remLeft: Float := -5.5 % 2.0
def remRight: Float := -1.5
def roundMinusHalfLeft: Float := Float.round (-0.5)
def negZero: Float := -0.0
def ofIntLeft: Float := Float.ofInt (-3)
def ofIntRight: Float := -3.0
def ofNatTieLeft: Float := Float.ofNat 9007199254740993
def ofNatTieRight: Float := 9007199254740992
def toIntBigLeft: Option Int := Float.toInt 1e100
def toIntNegZeroLeft: Option Int := Float.toInt (-0.0)
def toIntNegLeft: Option Int := Float.toInt (-3.0)
def toIntHalfLeft: Option Int := Float.toInt (-0.5)
def toIntNaNLeft: Option Int := Float.toInt Float.nan
def ieeeLtZeros: Bool := Float.ieeeLt (-0.0) 0.0
def ieeeLeZeros: Bool := Float.ieeeLe 0.0 (-0.0)
def ieeeLtNaN: Bool := Float.ieeeLt Float.nan 1.0
def ieeeLtOrdered: Bool := Float.ieeeLt (-1.0) 0.5
def isFiniteOfInfinity: Bool := Float.isFinite Float.infinity
def isFiniteOfOne: Bool := Float.isFinite (-1.0)
def compareZeros: Ordering := Float.compare (-0.0) 0.0
def sourceOfInfinity: Text := Float.toSource (-Float.infinity)
"#;

/// Pairs of the program's definitions whose normal forms must be the same
/// term.
const SAME: &[(&str, &str)] = &[
    ("sumHalvesLeft", "sumHalvesRight"),
    ("sumTenthsLeft", "sumTenthsRight"),
    ("plusNegativeLeft", "negativeOne"),
    ("minusToNegativeLeft", "negativeOne"),
    ("negNegLeft", "negNegRight"),
    ("negNaNLeft", "nanItself"),
    ("productLeft", "productRight"),
    ("quotientLeft", "infinityItself"),
    ("negQuotientLeft", "negInfinity"),
    ("remLeft", "remRight"),
    ("roundMinusHalfLeft", "negZero"),
    ("ofIntLeft", "ofIntRight"),
    ("ofNatTieLeft", "ofNatTieRight"),
];

/// The program's definitions whose normal forms are compared across modes.
const COMPARED: &[&str] = &[
    "sumHalvesLeft",
    "sumTenthsLeft",
    "plusNegativeLeft",
    "minusToNegativeLeft",
    "negativeOne",
    "negNegLeft",
    "negNaNLeft",
    "decSame",
    "decDifferent",
    "decZeros",
    "decNaN",
    "isNaNOfNaN",
    "isNaNOfOne",
    "productLeft",
    "quotientLeft",
    "negQuotientLeft",
    "remLeft",
    "roundMinusHalfLeft",
    "ofIntLeft",
    "ofNatTieLeft",
    "toIntBigLeft",
    "toIntNegZeroLeft",
    "toIntNegLeft",
    "toIntHalfLeft",
    "toIntNaNLeft",
    "ieeeLtZeros",
    "ieeeLeZeros",
    "ieeeLtNaN",
    "ieeeLtOrdered",
    "isFiniteOfInfinity",
    "isFiniteOfOne",
    "compareZeros",
    "sourceOfInfinity",
];

/// Bit patterns for the checks with a neutral witness: zeros, ones,
/// infinities, the NaN, the smallest subnormal, the largest finite.
pub const PATTERNS: &[u64] = &[
    0,
    float::SIGN,
    0x3FF0_0000_0000_0000,
    0xBFF0_0000_0000_0000,
    0x3FF8_0000_0000_0000,
    float::INFINITY,
    float::NEG_INFINITY,
    float::NAN,
    1,
    float::SIGN | 1,
    0x7FEF_FFFF_FFFF_FFFF,
    0xFFEF_FFFF_FFFF_FFFF,
];

/// One check's result.
#[derive(Clone, Debug)]
pub struct Check {
    pub name: String,
    pub mode: Mode,
    pub passed: bool,
    pub detail: String,
}

/// What a mode's session found: its checks, and the normal forms to compare
/// with the other modes'.
struct Run {
    checks: Vec<Check>,
    forms: Vec<(String, String)>,
}

/// How long [`run`] lets a [`Mode::AllNativesOff`] session run.
///
/// Since SW-3711 a library's own declarations load under at least the default
/// limits whatever the session's, so a work limit cannot bound them. With
/// every native off, `Float`'s `Nat` proofs count down one `Succ` at a time:
/// a run can take minutes and many GB (16 GB in a test, SW-4206). [`run`]
/// stops such a mode at this deadline instead, so no caller can run it
/// unbounded. Other modes, which finish promptly, run without a deadline as
/// before.
pub const ALL_NATIVES_OFF_DEADLINE: Duration = Duration::from_secs(30);

/// Runs every check in each of `modes`, then compares the normal forms
/// across them. `limits` bound each session (a mode that runs out fails its
/// checks, saying so). A [`Mode::AllNativesOff`] session is also stopped at
/// [`ALL_NATIVES_OFF_DEADLINE`], so a caller cannot leave it unbounded.
pub fn run(modes: &[Mode], limits: Limits) -> Vec<Check> {
    run_with_deadline(modes, limits, ALL_NATIVES_OFF_DEADLINE)
}

/// [`run`], with `natives_off_deadline` in place of
/// [`ALL_NATIVES_OFF_DEADLINE`]. The unit test uses about two seconds so it
/// need not wait out the built-in thirty.
fn run_with_deadline(modes: &[Mode], limits: Limits, natives_off_deadline: Duration) -> Vec<Check> {
    run_with(modes, limits, |mode| {
        (mode == Mode::AllNativesOff).then(|| Instant::now() + natives_off_deadline)
    })
}

/// [`run`], with each session stopped at `deadline` if it is still going.
/// A session's `limits` don't bound the library's own declarations, which
/// load under at least the default ones (SW-3711): a deadline is what stops
/// a mode whose library checks never finish.
pub fn run_until(modes: &[Mode], limits: Limits, deadline: Option<Instant>) -> Vec<Check> {
    run_with(modes, limits, |_| deadline)
}

fn run_with(
    modes: &[Mode],
    limits: Limits,
    deadline: impl Fn(Mode) -> Option<Instant>,
) -> Vec<Check> {
    let mut out = Vec::new();
    let mut runs = Vec::new();
    for &mode in modes {
        let run = run_mode(mode, limits, deadline(mode));
        out.extend(run.checks.iter().cloned());
        runs.push((mode, run));
    }
    if let Some(((first, base), rest)) = runs.split_first() {
        for (mode, run) in rest {
            for (name, form) in &run.forms {
                let Some((_, expected)) = base.forms.iter().find(|(n, _)| n == name) else {
                    continue;
                };
                out.push(Check {
                    name: format!("`{name}` is the same term as with {}", first.name()),
                    mode: *mode,
                    passed: form == expected,
                    detail: if form == expected {
                        String::new()
                    } else {
                        format!("{form} vs {expected}")
                    },
                });
            }
        }
    }
    out
}

fn check(out: &mut Vec<Check>, mode: Mode, name: String, result: Result<(), String>) {
    let (passed, detail) = match result {
        Ok(()) => (true, String::new()),
        Err(e) => (false, e),
    };
    out.push(Check {
        name,
        mode,
        passed,
        detail,
    });
}

fn def(g: &Ev, name: &str) -> Result<DefId, String> {
    g.env
        .defs()
        .iter()
        .position(|d| &**d.name() == name)
        .map(DefId)
        .ok_or_else(|| format!("no `{name}`"))
}

/// The normal form of `value`, with `level` variables in scope, as text,
/// with every constructor's proof fields written `byComputing`: which proof
/// a record holds never changes what it computes or what it equals (rule I,
/// docs/core.md "Proof irrelevance"), and a definition's witness stays a
/// stuck proof (rule F) where a native's is `byComputing`.
#[allow(clippy::disallowed_methods)] // a float-gate test's small values
fn normal(g: &Ev, level: usize, value: &Value) -> Result<String, String> {
    let term = quote(g, level, value).map_err(|e| format!("{e:?}"))?;
    let erased = term
        .rewrite_up(g, &mut |t| {
            Ok(match t {
                Term::Ctor(d, c, fields) => {
                    let sorts = &g.data(*d).ctors()[*c].field_sorts;
                    let proof = |i: usize| sorts.get(i) == Some(&stitchwort_core::Sort::Prop);
                    (0..fields.len()).any(proof).then(|| {
                        let fields = fields
                            .iter()
                            .enumerate()
                            .map(|(i, f)| {
                                if proof(i) {
                                    Rc::new(Term::Refl)
                                } else {
                                    f.clone()
                                }
                            })
                            .collect();
                        Term::Ctor(*d, *c, fields)
                    })
                }
                _ => None,
            })
        })
        .map_err(|e| format!("{e:?}"))?;
    Ok(format!("{erased:?}"))
}

fn run_mode(mode: Mode, limits: Limits, deadline: Option<Instant>) -> Run {
    let mut checks = Vec::new();
    let mut forms = Vec::new();
    let mut session = Session::new();
    session.elab.options.limits = limits;
    session.elab.kernel.machine.budget.set_deadline(deadline);
    {
        let env = &mut session.elab.kernel.env;
        env.set_disable_natives(mode == Mode::AllNativesOff);
        env.set_disable_float_natives(mode == Mode::FloatNativesOff);
    }
    if let Err(errors) = session.load("float-gate.sw", PROGRAM) {
        let detail = errors
            .iter()
            .map(|e| format!("{}: {}", e.code, e.message))
            .collect::<Vec<_>>()
            .join("; ");
        check(&mut checks, mode, "the program checks".into(), Err(detail));
        return Run { checks, forms };
    }
    check(
        &mut checks,
        mode,
        "the program checks: every `byComputing` row, and `neg (neg x) = x`".into(),
        Ok(()),
    );
    // The natives are bound, never used while checking, and used while a
    // program runs exactly when the mode says.
    {
        let g = &session.elab.ev();
        for native in FloatNative::ALL {
            let result = def(g, native.name()).and_then(|id| {
                let bound = g.env.builtins().float_native(id) == Some(native);
                let checking = g.env.builtins().float_def(id, false).is_some();
                let running = g.env.builtins().float_def(id, true).is_some();
                match (bound, checking, running, mode == Mode::NativesOn) {
                    (true, false, true, true) | (true, false, false, false) => Ok(()),
                    _ => Err(format!(
                        "bound {bound}, used while checking {checking}, while running {running}"
                    )),
                }
            });
            check(
                &mut checks,
                mode,
                format!(
                    "`{}` has its native, used only while running with natives on",
                    native.name()
                ),
                result,
            );
        }
    }
    // From here on the natives fire in evaluation, as in a run, so that the
    // normal forms below compare them with their definitions.
    session
        .elab
        .kernel
        .env
        .set_float_natives_outside_runs(mode == Mode::NativesOn);
    let g = &session.elab.ev();
    let _op = g.machine.budget.operation(limits);
    let value_of = |name: &str| -> Result<Value, String> {
        eval(g, &[], &Term::Def(def(g, name)?)).map_err(|e| format!("{e:?}"))
    };
    for (left, right) in SAME {
        let result = (|| {
            let l = normal(g, 0, &value_of(left)?)?;
            let r = normal(g, 0, &value_of(right)?)?;
            if l == r {
                Ok(())
            } else {
                Err(format!("{l} vs {r}"))
            }
        })();
        check(
            &mut checks,
            mode,
            format!("`{left}` and `{right}` normalise to the same term"),
            result,
        );
    }
    for name in COMPARED {
        if let Ok(form) = value_of(name).and_then(|v| normal(g, 0, &v)) {
            forms.push(((*name).to_string(), form));
        }
    }
    // A record with known bits and a variable for its witness.
    let Some(data) = g.env.registry().loaded_data(Builtin::Float) else {
        check(
            &mut checks,
            mode,
            "`Float` is loaded".into(),
            Err("it isn't".into()),
        );
        return Run { checks, forms };
    };
    for native in [
        FloatNative::Neg,
        FloatNative::Abs,
        FloatNative::Floor,
        FloatNative::Ceil,
        FloatNative::Trunc,
        FloatNative::Round,
        FloatNative::Sqrt,
    ] {
        for &bits in PATTERNS {
            let name = format!(
                "`{}` of `{{ bits = {bits:#x}, valid = p }}` normalises to the record with `Eq.refl True`",
                native.name()
            );
            let result = (|| {
                let id = def(g, native.name())?;
                let x = Value::Ctor(data, 0, [nat_value(bits.into()), Value::var(0)].into());
                let f = eval(g, &[], &Term::Def(id)).map_err(|e| format!("{e:?}"))?;
                let got = apply(g, f, x).map_err(|e| format!("{e:?}"))?;
                let expected = eval(g, &[], &float::literal_term(data, native.on_bits(bits)))
                    .map_err(|e| format!("{e:?}"))?;
                let (got, expected) = (normal(g, 1, &got)?, normal(g, 1, &expected)?);
                if got == expected {
                    Ok(got)
                } else {
                    Err(format!("{got} vs {expected}"))
                }
            })();
            if let Ok(form) = &result {
                forms.push((format!("{} {bits:#x}", native.name()), form.clone()));
            }
            check(&mut checks, mode, name, result.map(|_| ()));
        }
    }
    // The natives returning a `Bool` or an `Option Int`, on records with a
    // neutral witness: they compute, to what they give on the literal (the
    // witness doesn't matter), and the same term in every mode.
    let with_witness = |bits: u64, level: usize| {
        Value::Ctor(data, 0, [nat_value(bits.into()), Value::var(level)].into())
    };
    let literal =
        |bits: u64| eval(g, &[], &float::literal_term(data, bits)).map_err(|e| format!("{e:?}"));
    for native in [
        FloatNative::IsNaN,
        FloatNative::IsFinite,
        FloatNative::ToInt,
    ] {
        for &bits in PATTERNS {
            let name = format!(
                "`{}` of `{{ bits = {bits:#x}, valid = p }}` is what it is of the literal",
                native.name()
            );
            let result = (|| {
                let f = eval(g, &[], &Term::Def(def(g, native.name())?))
                    .map_err(|e| format!("{e:?}"))?;
                let got =
                    apply(g, f.clone(), with_witness(bits, 0)).map_err(|e| format!("{e:?}"))?;
                let expected = apply(g, f, literal(bits)?).map_err(|e| format!("{e:?}"))?;
                let (got, expected) = (normal(g, 1, &got)?, normal(g, 1, &expected)?);
                if got == expected && !got.contains("Def(") {
                    Ok(got)
                } else {
                    Err(format!("{got} vs {expected}"))
                }
            })();
            if let Ok(form) = &result {
                forms.push((format!("{} {bits:#x}", native.name()), form.clone()));
            }
            check(&mut checks, mode, name, result.map(|_| ()));
        }
    }
    for native in [FloatNative::IeeeLt, FloatNative::IeeeLe] {
        for &a in PATTERNS {
            for &b in PATTERNS {
                let name = format!(
                    "`{}` of `{{ bits = {a:#x}, valid = p }}` and `{{ bits = {b:#x}, valid = q }}` is what it is of the literals",
                    native.name()
                );
                let result = (|| {
                    let f = eval(g, &[], &Term::Def(def(g, native.name())?))
                        .map_err(|e| format!("{e:?}"))?;
                    let partial =
                        apply(g, f.clone(), with_witness(a, 0)).map_err(|e| format!("{e:?}"))?;
                    let got =
                        apply(g, partial, with_witness(b, 1)).map_err(|e| format!("{e:?}"))?;
                    let partial = apply(g, f, literal(a)?).map_err(|e| format!("{e:?}"))?;
                    let expected = apply(g, partial, literal(b)?).map_err(|e| format!("{e:?}"))?;
                    let (got, expected) = (normal(g, 2, &got)?, normal(g, 2, &expected)?);
                    if got == expected && !got.contains("Def(") {
                        Ok(got)
                    } else {
                        Err(format!("{got} vs {expected}"))
                    }
                })();
                if let Ok(form) = &result {
                    forms.push((format!("{} {a:#x} {b:#x}", native.name()), form.clone()));
                }
                check(&mut checks, mode, name, result.map(|_| ()));
            }
        }
    }
    // `add`, `sub`, `mul`, `div` and `rem` on records with neutral
    // witnesses: the record with `Eq.refl True` and the machine's bits, in
    // every mode.
    for native in [
        FloatNative::Add,
        FloatNative::Sub,
        FloatNative::Mul,
        FloatNative::Div,
        FloatNative::Rem,
    ] {
        for &a in PATTERNS {
            for &b in PATTERNS {
                let name = format!(
                    "`{}` of `{{ bits = {a:#x}, valid = p }}` and `{{ bits = {b:#x}, valid = q }}` normalises to the record with `Eq.refl True`",
                    native.name()
                );
                let result = (|| {
                    let f = eval(g, &[], &Term::Def(def(g, native.name())?))
                        .map_err(|e| format!("{e:?}"))?;
                    let partial = apply(g, f, with_witness(a, 0)).map_err(|e| format!("{e:?}"))?;
                    let got =
                        apply(g, partial, with_witness(b, 1)).map_err(|e| format!("{e:?}"))?;
                    let expected = literal(native.on_pair(a, b))?;
                    let (got, expected) = (normal(g, 2, &got)?, normal(g, 2, &expected)?);
                    if got == expected {
                        Ok(got)
                    } else {
                        Err(format!("{got} vs {expected}"))
                    }
                })();
                if let Ok(form) = &result {
                    forms.push((format!("{} {a:#x} {b:#x}", native.name()), form.clone()));
                }
                check(&mut checks, mode, name, result.map(|_| ()));
            }
        }
    }
    // `ofNat` and `ofInt` on numbers: the record with `Eq.refl True` and
    // the nearest double's bits, in every mode. Ties either way, and the
    // overflow threshold.
    let int = |n: &BigInt| -> Result<Value, String> {
        let ctor = |b: Builtin| g.env.registry().ctor(b).ok_or("`Int` isn't loaded");
        let (data, of_nat) = ctor(Builtin::OfNat)?;
        let (_, neg_succ) = ctor(Builtin::NegSucc)?;
        Ok(match n.to_biguint() {
            Some(m) => Value::Ctor(data, of_nat, [nat_value(m)].into()),
            None => {
                let m = (-n - BigInt::from(1)).to_biguint().expect("negative");
                Value::Ctor(data, neg_succ, [nat_value(m)].into())
            }
        })
    };
    let two = |k: u32| -> BigInt { BigInt::from(2).pow(k) };
    let one = || BigInt::from(1);
    let numbers: [BigInt; 7] = [
        BigInt::from(0),
        two(53) + one(),
        two(53) + BigInt::from(3),
        two(1024) - two(970),
        two(1024) - two(970) - one(),
        -(two(53) + one()),
        -(two(1024) - two(970)),
    ];
    for native in [FloatNative::OfNat, FloatNative::OfInt] {
        for n in &numbers {
            if native == FloatNative::OfNat && n.sign() == num_bigint::Sign::Minus {
                continue;
            }
            let name = format!(
                "`{}` of `{n}` normalises to the record with `Eq.refl True`",
                native.name()
            );
            let result = (|| {
                let f = eval(g, &[], &Term::Def(def(g, native.name())?))
                    .map_err(|e| format!("{e:?}"))?;
                let arg = match n.to_biguint() {
                    Some(m) if native == FloatNative::OfNat => nat_value(m),
                    _ => int(n)?,
                };
                let got = apply(g, f, arg).map_err(|e| format!("{e:?}"))?;
                let expected = literal(float::canonical_bits(float::int_to_f64(n)))?;
                let (got, expected) = (normal(g, 0, &got)?, normal(g, 0, &expected)?);
                if got == expected {
                    Ok(got)
                } else {
                    Err(format!("{got} vs {expected}"))
                }
            })();
            if let Ok(form) = &result {
                forms.push((format!("{} {n}", native.name()), form.clone()));
            }
            check(&mut checks, mode, name, result.map(|_| ()));
        }
    }
    Run { checks, forms }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// [`run`] bounds an `AllNativesOff` session by itself: a caller that
    /// passes no deadline still gets one (shortened here so the test is
    /// quick), and the mode ends with `E-RESOURCE`'s deadline error rather
    /// than running for minutes.
    #[test]
    fn run_stops_all_natives_off_at_its_deadline() {
        let deadline = Duration::from_secs(2);
        let margin = Duration::from_secs(5);
        let started = Instant::now();
        let checks = run_with_deadline(&[Mode::AllNativesOff], Limits::default(), deadline);
        let elapsed = started.elapsed();
        assert!(elapsed < deadline + margin, "took {elapsed:?}");
        let loaded = &checks[0];
        assert!(!loaded.passed, "{loaded:?}");
        assert!(loaded.detail.contains("E-RESOURCE"), "{loaded:?}");
        assert!(
            loaded.detail.contains("took longer than the time allowed"),
            "{loaded:?}"
        );
    }
}

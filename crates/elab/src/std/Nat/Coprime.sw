--| Coprime numbers: the gcd lemmas that need `Int` (Bézout, cancelling), kept
--| out of `Nat/Divides.sw`, which `Int/Lemmas.sw` itself uses.

--| A product is 1 only when its left factor is 1 (Mathlib's
--| `Nat.eq_one_of_mul_eq_one_right`).
theorem Nat.mulEqOneLeft ∀ (m k: Nat) (h: m * k = 1): m = 1 := match m, k with
  | Zero, _ => Void.impossible (arithmetic [h])
  | 1, _ => byComputing
  | Succ (Succ more), Zero => Void.impossible (arithmetic [Nat.mulZero (Succ (Succ more))])
  | Succ (Succ more), Succ j => Void.impossible (arithmetic [Nat.leMulRight 2 (Succ (Succ more)) (Succ j) (arithmetic)])

--| The gcd with a positive number is positive.
theorem Nat.gcdPos ∀ (a b: Nat) (positive: 0 < b): 0 < Nat.gcd a b := match Nat.gcdDivides a b with
  | Both _ (Witness y hy) =>
    if zero: Nat.gcd a b = 0 then Void.impossible (arithmetic [(rewrite zero at hy then hy: b = y * 0), Nat.mulZero y])
    else arithmetic

--| Two numbers with `s * a + t * b = 1` have gcd 1: the gcd divides the left
--| side, so it divides 1 (Mathlib's `Nat.Coprime` from `IsCoprime`).
theorem Nat.gcdOneOfBezout ∀ (a b: Nat) (s t: Int) (h: s * a.toInt + t * b.toInt = 1): Nat.gcd a b = 1 :=
  match Nat.gcdDivides a b with
    | Both (Witness x hx) (Witness y hy) =>
      let ax: a.toInt = x.toInt * (Nat.gcd a b).toInt := Eq.cong Nat.toInt hx
      let bx: b.toInt = y.toInt * (Nat.gcd a b).toInt := Eq.cong Nat.toInt hy
      let unit: (Nat.gcd a b).toInt * (s * x.toInt + t * y.toInt) = 1 := algebra [h, s * ax, t * bx]
      let sizes: Nat.gcd a b * Int.natAbs (s * x.toInt + t * y.toInt) = 1 :=
        Eq.trans (Int.natAbsMul (Nat.gcd a b).toInt (s * x.toInt + t * y.toInt)).flipped (Eq.cong Int.natAbs unit)
      Nat.mulEqOneLeft (Nat.gcd a b) (Int.natAbs (s * x.toInt + t * y.toInt)) sizes

--| Dividing two numbers by their gcd leaves numbers with gcd 1 (Mathlib's
--| `Nat.coprime_div_gcd_div_gcd`).
--|
--| Proof idea: Bézout gives `s * a + t * b = g`; writing `a = x * g` and
--| `b = y * g` and cancelling `g` gives `s * x + t * y = 1`, so
--| [`Nat.gcdOneOfBezout`] applies to `x` and `y`, which are the quotients.
theorem Nat.gcdDivGcd ∀ (a b: Nat) (positive: 0 < Nat.gcd a b): Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 :=
  match Nat.gcdDivides a b, Nat.gcdBezout a b with
    | Both (Witness x hx) (Witness y hy), Witness s (Witness t bezout) =>
      let nonzero: Nat.gcd a b ≠ 0 := arithmetic
      let ox: a / Nat.gcd a b = x :=
        Eq.trans (Eq.cong (n => n / Nat.gcd a b) hx) (Nat.divAddMul 0 x (Nat.gcd a b) [ok := nonzero])
      let oy: b / Nat.gcd a b = y :=
        Eq.trans (Eq.cong (n => n / Nat.gcd a b) hy) (Nat.divAddMul 0 y (Nat.gcd a b) [ok := nonzero])
      let ax: a.toInt = x.toInt * (Nat.gcd a b).toInt := Eq.cong Nat.toInt hx
      let bx: b.toInt = y.toInt * (Nat.gcd a b).toInt := Eq.cong Nat.toInt hy
      let scaled: (Nat.gcd a b).toInt * (s * x.toInt + t * y.toInt) = (Nat.gcd a b).toInt * 1 :=
        algebra [bezout, s * ax, t * bx]
      let one :=
        Int.mulCancelLeft
          (Nat.gcd a b).toInt
          (s * x.toInt + t * y.toInt)
          1
          (Nat.toIntNeZero (Nat.gcd a b) nonzero)
          scaled
      rewrite ox, oy then Nat.gcdOneOfBezout x y s t one

test "Nat.gcdDivGcd" := Nat.gcd (12 / Nat.gcd 12 18) (18 / Nat.gcd 12 18) == 1

--| `Nat.gcd 0 n` is `n`.
theorem Nat.gcdZeroLeft ∀ (n: Nat): Nat.gcd 0 n = n := match n with
  | Zero => byComputing
  | Succ c => rewrite Nat.gcdStep 0 c then Nat.gcdZero (Succ c)

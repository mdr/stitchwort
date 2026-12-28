--| `Rat`: exact rational numbers, such as `3/4` and `-1/2`, for arithmetic that
--| must not round (solving equations by elimination, say).
--|
--| A `Rat` is kept in lowest terms with its sign on the numerator: `num` is an
--| `Int`, `den` a positive `Nat`, and they have no common factor. So each
--| number has exactly one form, and `==` and `<` (and `Set` and `Map` keys) go
--| by value: `Rat.fraction 2 4 == Rat.fraction 1 2`.
--|
--| Build one with `Rat.fraction n d` (`n / d`, any `Int` over a positive
--| `Nat`), `Rat.ofInt`, `Rat.ofNat` or `n.toRat`. `+`, `-`, `*` and prefix `-`
--| work through the `Add`, `Sub`, `Mul` and `Neg` instances; dividing is
--| [`Rat.div`] and the reciprocal [`Rat.inv`], total as `Nat`'s and `Int`'s
--| division is: dividing by 0 gives 0 ([`Rat.divChecked`] gives an `Option`
--| instead). `${x}` shows `0.75` or `-0.5` where the decimal form ends (the denominator has
--| no prime factor but 2 and 5), `1/3` where it doesn't, and `5` for a whole number. Where a `Rat` is expected, a numeral is that number, a
--| decimal is that fraction exactly, and `/` is [`Rat.div`]: `(0.1 + 0.2: Rat)
--| == 0.3`, `let half: Rat := 1 / 2`.
--|
--| Every operation normalises through [`Rat.fraction`], one gcd each. The
--| lemmas say what each computes as a fraction ([`Rat.fractionCross`],
--| [`Rat.fractionOf`]), from which the `Add` and `Mul` laws follow.

--| A rational number `num / den` in lowest terms: `den` is positive and has no
--| factor in common with `num`, so two `Rat`s are equal exactly when their
--| fields are.
type Rat = {
  num: Int,
  den: Nat,
  denPos: 0 < den,
  reduced: Nat.gcd num.natAbs den = 1
}

--| Two rationals with the same numerator and denominator are equal: their
--| proofs are too.
theorem Rat.ext ∀ (x y: Rat) (sameNum: x.num = y.num) (sameDen: x.den = y.den): x = y := match x, y with
  | { num = n, den = d, denPos = p, reduced = r }, { num = n', den = d', denPos = p', reduced = r' } =>
    let moved :=
      J
        (m e =>
          ∀ (k: Nat) (q: 0 < k) (s: Nat.gcd m.natAbs k = 1) (f: d = k) => ({
            num = n,
            den = d,
            denPos = p,
            reduced = r
          }: Rat)
            = { num = m, den = k, denPos = q, reduced = s })
        (k q s f =>
          let inner :=
            J
              (j g =>
                ∀ (q': 0 < j) (s': Nat.gcd n.natAbs j = 1) => ({ num = n, den = d, denPos = p, reduced = r }: Rat)
                  = { num = n, den = j, denPos = q', reduced = s' })
              (q' s' => byComputing)
              f
          inner q s)
        sameNum
    moved d' p' r' sameDen

-- Normalising: dividing `n` and `d` by their gcd.

--| The gcd that [`Rat.fraction`] divides `n` and `d` by.
def Rat.common (n: Int) (d: Nat): Nat := Nat.gcd n.natAbs d

theorem Rat.commonPos ∀ (n: Int) (d: Nat) (positive: 0 < d): 0 < Rat.common n d := Nat.gcdPos n.natAbs d positive

--| `n` is a multiple of the common factor.
theorem Rat.commonDividesNum ∀ (n: Int) (d: Nat): ∃ (c: Int) => n = (Rat.common n d).toInt * c :=
  match Nat.gcdDivides n.natAbs d with
    | Both (Witness x hx) _ =>
      let sized: n.natAbs.toInt = x.toInt * (Rat.common n d).toInt := Eq.cong Nat.toInt hx
      match Int.natAbsCases n with
        | Inl same => Witness x.toInt (algebra [same, sized])
        | Inr negated => Witness (0 - x.toInt) (algebra [negated, sized])

--| The normalised numerator times the common factor is `n`.
theorem Rat.numQuotient ∀ (n: Int) (d: Nat)
    (positive: 0 < d):
    (Rat.common n d).toInt * (n / (Rat.common n d).toInt) = n :=
  match Rat.commonDividesNum n d with
    | Witness c e =>
      let nonzero := Nat.toIntNeZero (Rat.common n d) (arithmetic [Rat.commonPos n d positive])
      rewrite Int.divEqOfEqMul n (Rat.common n d).toInt c nonzero e then e.flipped

--| The normalised numerator's size is `n`'s divided by the common factor.
theorem Rat.natAbsQuotient ∀ (n: Int) (d: Nat)
    (positive: 0 < d):
    (n / (Rat.common n d).toInt).natAbs = n.natAbs / Rat.common n d :=
  match Rat.commonDividesNum n d with
    | Witness c e =>
      let nonzero: Rat.common n d ≠ 0 := arithmetic [Rat.commonPos n d positive]
      let sizes: n.natAbs = c.natAbs * Rat.common n d := calc n.natAbs
        _ = ((Rat.common n d).toInt * c).natAbs := Eq.cong Int.natAbs e
        _ = Rat.common n d * c.natAbs := Int.natAbsMul (Rat.common n d).toInt c
        _ = c.natAbs * Rat.common n d := Nat.mulComm (Rat.common n d) c.natAbs
      calc (n / (Rat.common n d).toInt).natAbs
        _ = c.natAbs :=
          Eq.cong Int.natAbs (Int.divEqOfEqMul n (Rat.common n d).toInt c (Nat.toIntNeZero (Rat.common n d) nonzero) e)
        _ = (0 + c.natAbs * Rat.common n d) / Rat.common n d :=
          (Nat.divAddMul 0 c.natAbs (Rat.common n d) [ok := nonzero]).flipped
        _ = n.natAbs / Rat.common n d := Eq.cong (m => m / Rat.common n d) sizes.flipped

--| The normalised denominator times the common factor is `d`.
theorem Rat.denQuotient ∀ (n: Int) (d: Nat) (positive: 0 < d): d / Rat.common n d * Rat.common n d = d :=
  match Nat.gcdDivides n.natAbs d with
    | Both _ (Witness y hy) =>
      let nonzero: Rat.common n d ≠ 0 := arithmetic [Rat.commonPos n d positive]
      calc d / Rat.common n d * Rat.common n d
        _ = (0 + y * Rat.common n d) / Rat.common n d * Rat.common n d :=
          Eq.cong (m => m / Rat.common n d * Rat.common n d) hy
        _ = y * Rat.common n d := Eq.cong (m => m * Rat.common n d) (Nat.divAddMul 0 y (Rat.common n d) [ok := nonzero])
        _ = d := hy.flipped

theorem Rat.quotientDenPos ∀ (n: Int) (d: Nat) (positive: 0 < d): 0 < d / Rat.common n d :=
  let parts := Rat.denQuotient n d positive
  if zero: d / Rat.common n d = 0 then
    Void.impossible (arithmetic [(rewrite zero at parts then parts: 0 * Rat.common n d = d)])
  else arithmetic

theorem Rat.quotientsReduced ∀ (n: Int) (d: Nat)
    (positive: 0 < d):
    Nat.gcd (n / (Rat.common n d).toInt).natAbs (d / Rat.common n d) = 1 :=
  rewrite Rat.natAbsQuotient n d positive then Nat.gcdDivGcd n.natAbs d (Rat.commonPos n d positive)

--| `n / d` in lowest terms, with the sign on the numerator: `Rat.fraction 2 4`
--| is `1/2` and `Rat.fraction (-4) 6` is `-2/3`. `d` must be positive, which
--| `auto` decides for a closed number.
def Rat.fraction (n: Int) (d: Nat) [auto positive: 0 < d]: Rat := {
  num = n / (Rat.common n d).toInt,
  den = d / Rat.common n d,
  denPos = Rat.quotientDenPos n d positive,
  reduced = Rat.quotientsReduced n d positive
}

--| [`Rat.fraction`] keeps the value: its numerator over its denominator is `n / d`.
theorem Rat.fractionCrossSelf ∀ (n: Int) (d: Nat)
    (positive: 0 < d):
    (Rat.fraction n d [positive := positive]).num * d.toInt = n * (Rat.fraction n d [positive := positive]).den.toInt :=
  let num := Rat.numQuotient n d positive
  let den: (d / Rat.common n d).toInt * (Rat.common n d).toInt = d.toInt :=
    Eq.cong Nat.toInt (Rat.denQuotient n d positive)
  algebra [(n / (Rat.common n d).toInt) * den, (d / Rat.common n d).toInt * num]

--| A `Rat` can be written with numerator `s * num + t * den = 1`, since the two
--| have gcd 1 (Bézout).
theorem Rat.bezout ∀ (x: Rat): ∃ (s: Int) => ∃ (t: Int) => s * x.num + t * x.den.toInt = 1 :=
  match Nat.gcdBezout x.num.natAbs x.den with
    | Witness s (Witness t h) =>
      let one: s * x.num.natAbs.toInt + t * x.den.toInt = 1 := rewrite x.reduced at h then h
      match Int.natAbsCases x.num with
        | Inl same => Witness s (Witness t (algebra [one, s * same]))
        | Inr negated => Witness (0 - s) (Witness t (algebra [one, s * negated]))

--| If `x`'s and `y`'s fractions are equal, `y`'s denominator is a multiple of
--| `x`'s, since `x`'s is coprime to its numerator.
theorem Rat.denMultiple ∀ (x y: Rat)
    (cross: x.num * y.den.toInt = y.num * x.den.toInt):
    ∃ (k: Int) => y.den.toInt = x.den.toInt * k :=
  match Rat.bezout x with
    | Witness s (Witness t one) => Witness (s * y.num + t * y.den.toInt) (algebra [y.den.toInt * one, s * cross])

--| Two `Rat`s whose fractions are equal (`x.num * y.den = y.num * x.den`) are
--| the same: lowest terms are unique.
--|
--| Proof idea: each denominator is a multiple of the other ([`Rat.denMultiple`]),
--| and both are positive, so they are equal; then the numerators are, by
--| cancelling the denominator.
theorem Rat.eqOfCross ∀ (x y: Rat) (cross: x.num * y.den.toInt = y.num * x.den.toInt): x = y :=
  let positiveX: 0 < x.den.toInt := arithmetic
  let positiveY: 0 < y.den.toInt := arithmetic
  let forward := Rat.denMultiple x y cross
  let backward := Rat.denMultiple y x cross.flipped
  match forward, backward with
    | Witness k ek, Witness j ej =>
      let up := Int.leOfEqMul x.den.toInt y.den.toInt k positiveX positiveY ek
      let down := Int.leOfEqMul y.den.toInt x.den.toInt j positiveY positiveX ej
      let sameDen: x.den.toInt = y.den.toInt := arithmetic
      let nonzero: x.den.toInt ≠ 0 := arithmetic
      let sameNum := Int.mulCancelLeft x.den.toInt x.num y.num nonzero (algebra [cross, x.num * sameDen])
      Rat.ext x y sameNum (Int.ofNatInjective x.den y.den sameDen)

--| A `Rat` whose fraction equals `n / d` is `Rat.fraction n d`.
theorem Rat.fractionOf ∀ (n: Int) (d: Nat)
    (positive: 0 < d) (r: Rat)
    (h: r.num * d.toInt = n * r.den.toInt):
    Rat.fraction n d [positive := positive] = r :=
  let m := Rat.fraction n d [positive := positive]
  let self := Rat.fractionCrossSelf n d positive
  let nonzero: d.toInt ≠ 0 := arithmetic
  Rat.eqOfCross m r
    (Int.mulCancelLeft d.toInt
      (m.num * r.den.toInt)
      (r.num * m.den.toInt)
      nonzero
      (algebra [r.den.toInt * self, m.den.toInt * h]))

--| Equal fractions normalise to the same `Rat`.
theorem Rat.fractionCross ∀ (n n': Int) (d d': Nat)
    (positive: 0 < d)
    (positive': 0 < d')
    (h: n * d'.toInt = n' * d.toInt):
    Rat.fraction n d [positive := positive] = Rat.fraction n' d' [positive := positive'] :=
  let m' := Rat.fraction n' d' [positive := positive']
  let self := Rat.fractionCrossSelf n' d' positive'
  let nonzero: d'.toInt ≠ 0 := arithmetic
  Rat.fractionOf n d positive m'
    (Int.mulCancelLeft d'.toInt
      (m'.num * d.toInt)
      (n * m'.den.toInt)
      nonzero
      (algebra [d.toInt * self, m'.den.toInt * h]))

--| A `Rat` is the fraction of its own numerator and denominator.
theorem Rat.fractionSelf ∀ (x: Rat): Rat.fraction x.num x.den [positive := x.denPos] = x :=
  Rat.fractionOf x.num x.den x.denPos x algebra

-- Constants and conversions

--| The number 0, `0/1`.
def Rat.zero: Rat := { num = 0, den = 1, denPos = byComputing, reduced = byComputing }

--| The number 1, `1/1`.
def Rat.one: Rat := { num = 1, den = 1, denPos = byComputing, reduced = byComputing }

--| The whole number `n`, `n/1`.
def Rat.ofInt (n: Int): Rat :=
  { num = n, den = 1, denPos = byComputing, reduced = Nat.gcdOneOfBezout n.natAbs 1 0 1 algebra }

--| The whole number `n`, `n/1`.
def Rat.ofNat (n: Nat): Rat := Rat.ofInt n.toInt

--| `n` as a rational: `n.toRat` is [`Rat.ofInt`] `n`.
def Int.toRat (n: Int): Rat := Rat.ofInt n

--| `n` as a rational: `n.toRat` is [`Rat.ofNat`] `n`.
def Nat.toRat (n: Nat): Rat := Rat.ofNat n

--| Whether `x` is a whole number: its denominator is 1.
def Rat.isInteger (x: Rat): Bool := x.den == 1

--| `x` as an `Int` if it is a whole number: `Some 5` for `5`, `None` for `1/2`.
def Rat.toIntChecked (x: Rat): Option Int := if x.den == 1 then Some x.num else None

--| Whole numbers are equal as rationals only when they are equal.
theorem Rat.ofIntInjective ∀ (m n: Int) (h: Rat.ofInt m = Rat.ofInt n): m = n := Eq.cong Rat.num h

theorem Rat.isIntegerOfInt ∀ (n: Int): (Rat.ofInt n).isInteger = True := byComputing

theorem Rat.toIntCheckedOfInt ∀ (n: Int): (Rat.ofInt n).toIntChecked = Some n := byComputing

--| A rational that `toIntChecked` turns into `n` is the whole number `n`.
--| Proof: the check passed, so the denominator is 1 and the numerator is `n`; those two fields
--| make `x` equal to `Rat.ofInt n` ([`Rat.ext`]).
theorem Rat.eqOfToIntChecked ∀ (x: Rat) (n: Int) (checked: x.toIntChecked = Some n): x = Rat.ofInt n :=
  match d: x.den == 1 with | True => Rat.ext x (Rat.ofInt n) (Option.someInjective checked) (DecEq.sound d)

--| A whole number is checked back to itself: `x = Rat.ofInt n` gives `x.toIntChecked = Some n`; the
--| converse of [`Rat.eqOfToIntChecked`].
theorem Rat.toIntCheckedOfEq ∀ (x: Rat) (n: Int) (same: x = Rat.ofInt n): x.toIntChecked = Some n :=
  rewrite same then Rat.toIntCheckedOfInt n

--| How many times `p` goes into `n` (at most `fuel` times), and what is left: for `p = 2`,
--| `Rat.stripFactor 9 2 12 0` is `(2, 3)`. `fuel` keeps it structurally recursive; `n` is enough.
def Rat.stripFactor: (fuel: Nat) → (p: Nat) → (n: Nat) → (count: Nat) → Pair Nat Nat
  | Zero, _, n, count => MkPair count n
  | Succ fuel, p, n, count => if n % p == 0 then Rat.stripFactor fuel p (n / p) (Succ count) else MkPair count n

--| The digits after the point in the decimal form of a rational with denominator `d`, if that form
--| ends: `Some 3` for 8, `Some 1` for 10, `None` for 3. It ends exactly when `d` has no prime
--| factor but 2 and 5, and then it has as many digits as the larger of their counts.
def Rat.decimalPlaces (d: Nat): Option Nat :=
  let twos := Rat.stripFactor d (p := 2) d (count := 0)
  let fives := Rat.stripFactor d (p := 5) twos.snd (count := 0)
  if fives.snd == 1 then Some (if twos.fst < fives.fst then fives.fst else twos.fst) else None

--| The number as text, always exactly and never rounded. A whole number is itself: `"5"`. A
--| rational whose decimal form ends is that decimal, in full: `"0.3"`, `"2.5"`, `"-0.75"`,
--| `"0.125"`. Any other is `"1/3"` or `"-1/3"`. Each reads back as the same `Rat`: a decimal
--| literal is a `Rat` where nothing says otherwise, and `1/3` needs a `Rat` expected.
def Rat.toText (x: Rat): Text :=
  if x.den == 1 then x.num.toText
  else
    match Rat.decimalPlaces x.den with
      | None => "${x.num}/${x.den}"
      | Some places =>
        let scale := Nat.pow 10 places
        let scaled := x.num.natAbs * scale / x.den
        let sign := if x.num < 0 then "-" else ""
        "${sign}${scaled / scale}.${Text.padLeft (Nat.toText (scaled % scale)) places '0'}"

-- Arithmetic

--| `x + y`: `1/2 + 1/3` is `5/6`.
def Rat.add (x y: Rat): Rat :=
  Rat.fraction
    (x.num * y.den.toInt + y.num * x.den.toInt)
    (x.den * y.den)
    [positive := Nat.mulPos x.den y.den x.denPos y.denPos]

--| `-x`: the numerator negated.
def Rat.neg (x: Rat): Rat :=
  { num = 0 - x.num, den = x.den, denPos = x.denPos, reduced = rewrite Int.natAbsNegate x.num then x.reduced }

--| `x - y`, which is `x + -y`.
def Rat.sub (x y: Rat): Rat := Rat.add x (Rat.neg y)

--| `x * y`: `2/3 * 3/4` is `1/2`.
def Rat.mul (x y: Rat): Rat :=
  Rat.fraction (x.num * y.num) (x.den * y.den) [positive := Nat.mulPos x.den y.den x.denPos y.denPos]

--| `==` on rationals: equal exactly when their numerators and denominators are.
-- Not `DecEq.byKey` of the two as a pair: that builds two pairs for each test,
-- which takes over twice as long to run.
instance Rat.instDecEq: DecEq Rat := {
  decide = x y =>
    if sameNum: x.num = y.num then
      if sameDen: x.den = y.den then Decidable.yes (Rat.ext x y sameNum sameDen)
      else Decidable.no (e => sameDen (Eq.cong (.den) e))
    else Decidable.no (e => sameNum (Eq.cong (.num) e))
}

--| Only 0 has numerator 0.
theorem Rat.numNonzero ∀ (x: Rat) (nonzero: x ≠ Rat.zero): x.num ≠ 0 := zero =>
  let reduced := x.reduced
  let one: x.den = 1 := Eq.trans (Nat.gcdZeroLeft x.den).flipped (rewrite zero at reduced then reduced)
  nonzero (Rat.ext x Rat.zero zero one)

--| The reciprocal `1 / x`: `Rat.inv (Rat.fraction (-2) 3)` is `-3/2`. The
--| reciprocal of 0 is 0, as dividing by 0 gives 0 for `Nat` and `Int`
--| (`Rat.invZero`); lemmas that need a number that isn't 0 take it as a
--| hypothesis.
def Rat.inv (x: Rat): Rat :=
  if nonzero: x ≠ Rat.zero then
    Rat.fraction (x.num.sign * x.den.toInt) x.num.natAbs [positive := Int.natAbsPos x.num (Rat.numNonzero x nonzero)]
  else Rat.zero

--| `x / y`: `x * Rat.inv y`. Dividing by 0 gives 0, as for `Nat` and `Int`
--| (`Rat.divZero`); [`Rat.divChecked`] gives `None` instead.
def Rat.div (x y: Rat): Rat := Rat.mul x (Rat.inv y)

--| `x / y`, or `None` when `y` is 0: `Rat.divChecked (Rat.fraction 1 2) Rat.zero`
--| is `None`.
def Rat.divChecked (x y: Rat): Option Rat := if y == Rat.zero then None else Some (Rat.div x y)

-- Adding and multiplying fractions: a sum or product with a `Rat.fraction` is
-- the fraction of the sum or product, so the laws below are equations of
-- numerators and denominators, for `algebra`.

--| Adding to a fraction adds to its numerator and denominator before normalising.
theorem Rat.fractionAdd ∀ (n: Int) (d: Nat)
    (positive: 0 < d) (z: Rat):
    Rat.add (Rat.fraction n d [positive := positive]) z
      = Rat.fraction
        (n * z.den.toInt + z.num * d.toInt)
        (d * z.den)
        [positive := Nat.mulPos d z.den positive z.denPos] :=
  let m := Rat.fraction n d [positive := positive]
  let self := Rat.fractionCrossSelf n d positive
  Rat.fractionCross
    (m.num * z.den.toInt + z.num * m.den.toInt)
    (n * z.den.toInt + z.num * d.toInt)
    (m.den * z.den)
    (d * z.den)
    (Nat.mulPos m.den z.den m.denPos z.denPos)
    (Nat.mulPos d z.den positive z.denPos)
    (algebra [z.den.toInt * z.den.toInt * self])

--| Adding a fraction adds to its numerator and denominator before normalising.
theorem Rat.addFraction ∀ (z: Rat) (n: Int) (d: Nat)
    (positive: 0 < d):
    Rat.add z (Rat.fraction n d [positive := positive])
      = Rat.fraction
        (z.num * d.toInt + n * z.den.toInt)
        (z.den * d)
        [positive := Nat.mulPos z.den d z.denPos positive] :=
  let m := Rat.fraction n d [positive := positive]
  let self := Rat.fractionCrossSelf n d positive
  Rat.fractionCross
    (z.num * m.den.toInt + m.num * z.den.toInt)
    (z.num * d.toInt + n * z.den.toInt)
    (z.den * m.den)
    (z.den * d)
    (Nat.mulPos z.den m.den z.denPos m.denPos)
    (Nat.mulPos z.den d z.denPos positive)
    (algebra [z.den.toInt * z.den.toInt * self])

--| Multiplying a fraction multiplies its numerator and denominator before normalising.
theorem Rat.fractionMul ∀ (n: Int) (d: Nat)
    (positive: 0 < d) (z: Rat):
    Rat.mul (Rat.fraction n d [positive := positive]) z
      = Rat.fraction (n * z.num) (d * z.den) [positive := Nat.mulPos d z.den positive z.denPos] :=
  let m := Rat.fraction n d [positive := positive]
  let self := Rat.fractionCrossSelf n d positive
  Rat.fractionCross
    (m.num * z.num)
    (n * z.num)
    (m.den * z.den)
    (d * z.den)
    (Nat.mulPos m.den z.den m.denPos z.denPos)
    (Nat.mulPos d z.den positive z.denPos)
    (algebra [z.num * z.den.toInt * self])

--| Multiplying by a fraction multiplies its numerator and denominator before normalising.
theorem Rat.mulFraction ∀ (z: Rat) (n: Int) (d: Nat)
    (positive: 0 < d):
    Rat.mul z (Rat.fraction n d [positive := positive])
      = Rat.fraction (z.num * n) (z.den * d) [positive := Nat.mulPos z.den d z.denPos positive] :=
  let m := Rat.fraction n d [positive := positive]
  let self := Rat.fractionCrossSelf n d positive
  Rat.fractionCross
    (z.num * m.num)
    (z.num * n)
    (z.den * m.den)
    (z.den * d)
    (Nat.mulPos z.den m.den z.denPos m.denPos)
    (Nat.mulPos z.den d z.denPos positive)
    (algebra [z.num * z.den.toInt * self])

theorem Rat.zeroAdd ∀ (x: Rat): Rat.add Rat.zero x = x :=
  Rat.fractionOf (0 * x.den.toInt + x.num * 1) (1 * x.den) (Nat.mulPos 1 x.den byComputing x.denPos) x algebra

theorem Rat.addComm ∀ (x y: Rat): Rat.add x y = Rat.add y x :=
  Rat.fractionCross
    (x.num * y.den.toInt + y.num * x.den.toInt)
    (y.num * x.den.toInt + x.num * y.den.toInt)
    (x.den * y.den)
    (y.den * x.den)
    (Nat.mulPos x.den y.den x.denPos y.denPos)
    (Nat.mulPos y.den x.den y.denPos x.denPos)
    algebra

@[allow "proof-chain"] -- the middle step is a cross-multiplied fraction a page wide; a `calc` would write it out twice
theorem Rat.addAssoc ∀ (x y z: Rat): Rat.add (Rat.add x y) z = Rat.add x (Rat.add y z) :=
  let left :=
    Rat.fractionAdd
      (x.num * y.den.toInt + y.num * x.den.toInt)
      (x.den * y.den)
      (Nat.mulPos x.den y.den x.denPos y.denPos)
      z
  let right :=
    Rat.addFraction x
      (y.num * z.den.toInt + z.num * y.den.toInt)
      (y.den * z.den)
      (Nat.mulPos y.den z.den y.denPos z.denPos)
  let middle :=
    Rat.fractionCross
      ((x.num * y.den.toInt + y.num * x.den.toInt) * z.den.toInt + z.num * (x.den * y.den).toInt)
      (x.num * (y.den * z.den).toInt + (y.num * z.den.toInt + z.num * y.den.toInt) * x.den.toInt)
      (x.den * y.den * z.den)
      (x.den * (y.den * z.den))
      (Nat.mulPos (x.den * y.den) z.den (Nat.mulPos x.den y.den x.denPos y.denPos) z.denPos)
      (Nat.mulPos x.den (y.den * z.den) x.denPos (Nat.mulPos y.den z.den y.denPos z.denPos))
      algebra
  Eq.trans left (Eq.trans middle right.flipped)

theorem Rat.oneMul ∀ (x: Rat): Rat.mul Rat.one x = x :=
  Rat.fractionOf (1 * x.num) (1 * x.den) (Nat.mulPos 1 x.den byComputing x.denPos) x algebra

theorem Rat.mulOne ∀ (x: Rat): Rat.mul x Rat.one = x :=
  Rat.fractionOf (x.num * 1) (x.den * 1) (Nat.mulPos x.den 1 x.denPos byComputing) x algebra

@[allow "proof-chain"] -- the middle step is a cross-multiplied fraction a page wide; a `calc` would write it out twice
theorem Rat.mulAssoc ∀ (x y z: Rat): Rat.mul (Rat.mul x y) z = Rat.mul x (Rat.mul y z) :=
  let left := Rat.fractionMul (x.num * y.num) (x.den * y.den) (Nat.mulPos x.den y.den x.denPos y.denPos) z
  let right := Rat.mulFraction x (y.num * z.num) (y.den * z.den) (Nat.mulPos y.den z.den y.denPos z.denPos)
  let middle :=
    Rat.fractionCross
      (x.num * y.num * z.num)
      (x.num * (y.num * z.num))
      (x.den * y.den * z.den)
      (x.den * (y.den * z.den))
      (Nat.mulPos (x.den * y.den) z.den (Nat.mulPos x.den y.den x.denPos y.denPos) z.denPos)
      (Nat.mulPos x.den (y.den * z.den) x.denPos (Nat.mulPos y.den z.den y.denPos z.denPos))
      algebra
  Eq.trans left (Eq.trans middle right.flipped)

--| `x + -x` is 0.
theorem Rat.addNeg ∀ (x: Rat): Rat.add x (Rat.neg x) = Rat.zero :=
  Rat.fractionOf
    (x.num * x.den.toInt + (0 - x.num) * x.den.toInt)
    (x.den * x.den)
    (Nat.mulPos x.den x.den x.denPos x.denPos)
    Rat.zero
    (algebra: 0 * (x.den * x.den).toInt = (x.num * x.den.toInt + (0 - x.num) * x.den.toInt) * 1)

--| Subtracting what was added gives back the start.
theorem Rat.addSub ∀ (x y: Rat): Rat.sub (Rat.add x y) y = x :=
  Eq.trans
    (Rat.fractionAdd
      (x.num * y.den.toInt + y.num * x.den.toInt)
      (x.den * y.den)
      (Nat.mulPos x.den y.den x.denPos y.denPos)
      (Rat.neg y))
    (Rat.fractionOf
      ((x.num * y.den.toInt + y.num * x.den.toInt) * y.den.toInt + (0 - y.num) * (x.den * y.den).toInt)
      (x.den * y.den * y.den)
      (Nat.mulPos (x.den * y.den) y.den (Nat.mulPos x.den y.den x.denPos y.denPos) y.denPos)
      x
      algebra)

-- Instances

--| `+` on rationals (`Rat.add`).
instance Rat.instAdd: Add Rat :=
  { zero = Rat.zero, add = Rat.add, zeroAdd = Rat.zeroAdd, assoc = Rat.addAssoc, comm = Rat.addComm }

--| `*` on rationals (`Rat.mul`).
instance Rat.instMul: Mul Rat :=
  { one = Rat.one, mul = Rat.mul, oneMul = Rat.oneMul, mulOne = Rat.mulOne, assoc = Rat.mulAssoc }

--| `-` on rationals (`Rat.sub`).
instance Rat.instSub: Sub Rat := { add = Rat.instAdd, sub = Rat.sub, addSub = Rat.addSub }

--| Prefix `-` on rationals (`Rat.neg`).
instance Rat.instNeg: Neg Rat := { sub = Rat.instSub, neg = Rat.neg, addNeg = Rat.addNeg }

--| `${x}` shows `0.75`, `-0.5`, `1/3`, or `5` for a whole number ([`Rat.toText`]).
instance Rat.instShow: Show Rat := Show.fromText Rat.toText

-- Order: `x < y` when `x.num * y.den < y.num * x.den`, the denominators being positive.

--| Compares two rationals by value: `Rat.compare (Rat.fraction 1 3) (Rat.fraction 1 2)` is `Less`.
def Rat.compare (x y: Rat): Ordering := Int.compare (x.num * y.den.toInt) (y.num * x.den.toInt)

theorem Rat.compareEqual ∀ (x y: Rat) (h: Rat.compare x y = Equal): x = y :=
  Rat.eqOfCross x y (Int.compareEqual (x.num * y.den.toInt) (y.num * x.den.toInt) h)

theorem Rat.compareFlip ∀ (x y: Rat): Rat.compare y x = Ordering.flip (Rat.compare x y) :=
  Int.compareFlip (x.num * y.den.toInt) (y.num * x.den.toInt)

--| `<` on rationals is transitive.
--|
--| Proof idea: with `P = y.num * x.den - x.num * y.den` and
--| `Q = z.num * y.den - y.num * z.den`, both positive, the gap
--| `(z.num * x.den - x.num * z.den) * y.den` is `x.den * Q + z.den * P`;
--| cancel the positive `y.den`.
theorem Rat.compareTrans ∀ (x y z: Rat)
    (first: Rat.compare x y = Less)
    (second: Rat.compare y z = Less):
    Rat.compare x z = Less :=
  let p: x.num * y.den.toInt < y.num * x.den.toInt :=
    Int.lessOfCompare (x.num * y.den.toInt) (y.num * x.den.toInt) first
  let q: y.num * z.den.toInt < z.num * y.den.toInt :=
    Int.lessOfCompare (y.num * z.den.toInt) (z.num * y.den.toInt) second
  let positiveX: 0 < x.den.toInt := arithmetic
  let positiveY: 0 < y.den.toInt := arithmetic
  let gapQ := Int.mulNonneg x.den.toInt (z.num * y.den.toInt - y.num * z.den.toInt - 1) arithmetic arithmetic
  let gapP := Int.mulNonneg z.den.toInt (y.num * x.den.toInt - x.num * y.den.toInt) arithmetic arithmetic
  let expand: z.num * x.den.toInt * y.den.toInt - x.num * z.den.toInt * y.den.toInt
    = x.den.toInt * (z.num * y.den.toInt - y.num * z.den.toInt - 1)
      + z.den.toInt * (y.num * x.den.toInt - x.num * y.den.toInt)
      + x.den.toInt :=
    algebra
  Int.compareOfLess
    (x.num * z.den.toInt)
    (z.num * x.den.toInt)
    (Int.ltOfMulLtMul (x.num * z.den.toInt) (z.num * x.den.toInt) y.den.toInt positiveY (arithmetic))

--| Rationals in order of value, so they go in `Set`s and `Map`s.
instance Rat.instOrd: Ord Rat := Ord.fromCompare Rat.compare Rat.compareEqual Rat.compareFlip Rat.compareTrans

test "rat: 1/2 + 1/3 is 5/6" := Rat.fraction 1 2 + Rat.fraction 1 3 == Rat.fraction 5 6
test "rat: lowest terms" :=
  (Rat.fraction 2 4).num == 1 ∧ (Rat.fraction 2 4).den == 2 ∧ Rat.fraction 2 4 == Rat.fraction 1 2
test "rat: the sign goes on the numerator" := (Rat.fraction (-4) 6).num == -2 ∧ (Rat.fraction (-4) 6).den == 3
test "rat: zero is 0/1" := Rat.fraction 0 7 == Rat.zero ∧ (Rat.fraction 0 7).den == 1
test "rat: -" := Rat.fraction 1 2 - Rat.fraction 3 4 == Rat.fraction (-1) 4 ∧ -Rat.fraction 1 2 == Rat.fraction (-1) 2
test "rat: *" := Rat.fraction 2 3 * Rat.fraction 3 4 == Rat.fraction 1 2
test "rat: inv and div" :=
  Rat.inv (Rat.fraction (-2) 3) == Rat.fraction (-3) 2
    ∧ Rat.div (Rat.fraction 1 2) (Rat.fraction 3 4) == Rat.fraction 2 3
test "rat: dividing by 0 gives 0" := Rat.div (Rat.fraction 1 2) Rat.zero == Rat.zero ∧ Rat.inv Rat.zero == Rat.zero
test "rat: divChecked" :=
  Rat.divChecked (Rat.fraction 1 2) Rat.zero == None
    ∧ Rat.divChecked (Rat.fraction 1 2) (Rat.ofNat 2) == Some (Rat.fraction 1 4)
test "rat: <" :=
  Rat.fraction 1 3 < Rat.fraction 1 2 ∧ Rat.fraction (-1) 2 < Rat.zero ∧ Rat.fraction 2 4 ≤ Rat.fraction 1 2
test "rat: show" :=
  "${Rat.fraction 3 4}" == "0.75"
    ∧ "${Rat.fraction (-1) 2}" == "-0.5"
    ∧ "${Rat.ofInt 5}" == "5"
    ∧ "${Rat.fraction 10 2}" == "5"
test "rat: show a decimal that ends" :=
  "${Rat.fraction 3 10}" == "0.3"
    ∧ "${Rat.fraction 5 2}" == "2.5"
    ∧ "${Rat.fraction (-3) 4}" == "-0.75"
    ∧ "${Rat.fraction 1 8}" == "0.125"
    ∧ "${Rat.fraction 1 20}" == "0.05"
    ∧ "${Rat.fraction (-1) 100}" == "-0.01"
    ∧ "${Rat.fraction 1001 1000}" == "1.001"
    ∧ "${Rat.fraction 1 1024}" == "0.0009765625"
test "rat: show a fraction" :=
  "${Rat.fraction 1 3}" == "1/3" ∧ "${Rat.fraction (-1) 3}" == "-1/3" ∧ "${Rat.fraction 7 6}" == "7/6"
test "rat: show a whole number" :=
  "${Rat.fraction 5 1}" == "5" ∧ "${Rat.fraction (-5) 1}" == "-5" ∧ "${Rat.zero}" == "0"
test "rat: show quotients" := "${(1 / 8: Rat)}" == "0.125" ∧ "${(1 / 3: Rat)}" == "1/3"
test "rat: whole numbers" :=
  (Rat.fraction 10 2).isInteger
    ∧ !(Rat.fraction 1 2).isInteger
    ∧ (Rat.fraction 10 2).toIntChecked == Some 5
    ∧ (Rat.fraction 1 2).toIntChecked == None
test "rat: conversions" := (3: Int).toRat == Rat.fraction 6 2 ∧ (4: Nat).toRat == Rat.ofNat 4 ∧ Rat.ofNat 0 == Rat.zero

-- The ring laws `CommutativeRing` asks for beyond `Add` and `Mul`, here with
-- the instance, which must be in this file or the interface's.

--| Multiplying commutes.
theorem Rat.mulComm ∀ (x y: Rat): Rat.mul x y = Rat.mul y x :=
  Rat.fractionCross
    (x.num * y.num)
    (y.num * x.num)
    (x.den * y.den)
    (y.den * x.den)
    (Nat.mulPos x.den y.den x.denPos y.denPos)
    (Nat.mulPos y.den x.den y.denPos x.denPos)
    algebra

--| Multiplying distributes over adding, from the left.
@[allow "proof-chain"] -- the middle step is a cross-multiplied fraction a page wide; a `calc` would write it out twice
theorem Rat.mulAdd ∀ (x y z: Rat): Rat.mul x (Rat.add y z) = Rat.add (Rat.mul x y) (Rat.mul x z) :=
  let sum :=
    Rat.mulFraction x
      (y.num * z.den.toInt + z.num * y.den.toInt)
      (y.den * z.den)
      (Nat.mulPos y.den z.den y.denPos z.denPos)
  let w := Rat.mul x z
  let self := Rat.fractionCrossSelf (x.num * z.num) (x.den * z.den) (Nat.mulPos x.den z.den x.denPos z.denPos)
  let products := Rat.fractionAdd (x.num * y.num) (x.den * y.den) (Nat.mulPos x.den y.den x.denPos y.denPos) w
  let middle :=
    Rat.fractionCross
      (x.num * (y.num * z.den.toInt + z.num * y.den.toInt))
      (x.num * y.num * w.den.toInt + w.num * (x.den * y.den).toInt)
      (x.den * (y.den * z.den))
      (x.den * y.den * w.den)
      (Nat.mulPos x.den (y.den * z.den) x.denPos (Nat.mulPos y.den z.den y.denPos z.denPos))
      (Nat.mulPos (x.den * y.den) w.den (Nat.mulPos x.den y.den x.denPos y.denPos) w.denPos)
      (algebra [x.den.toInt * y.den.toInt * y.den.toInt * self])
  Eq.trans sum (Eq.trans middle products.flipped)

--| `x` to the power `exponent`, by repeated multiplication: `Rat.pow x 0` is 1.
def Rat.pow (x: Rat): (exponent: Nat) → Rat
  | Zero => Rat.one
  | Succ k => Rat.mul x (Rat.pow x k)

--| `Rat.ofNat` counts up by ones.
theorem Rat.ofNatSucc ∀ (k: Nat): Rat.ofNat (Succ k) = Rat.add (Rat.ofNat k) Rat.one :=
  (Rat.fractionOf (k.toInt * 1 + 1 * 1) (1 * 1) byComputing (Rat.ofNat (Succ k)) algebra).flipped

--| `Rat` is a commutative ring, so `algebra` works on it.
instance Rat.instCommutativeRing: CommutativeRing Rat := {
  neg = Rat.instNeg,
  mul = Rat.instMul,
  mulComm = Rat.mulComm,
  mulAdd = Rat.mulAdd,
  ofNat = Rat.ofNat,
  ofNatZero = byComputing,
  ofNatSucc = Rat.ofNatSucc,
  pow = Rat.pow,
  powZero = x => byComputing,
  powSucc = x k => byComputing
}

-- The inverse laws `Field` asks for, here rather than in Rat/Field.sw: the
-- `Field` instance is built from them (std/Ring/Field.sw), and no file may
-- depend on one that depends on it.

--| The reciprocal of 0 is 0.
theorem Rat.invZero: Rat.zero.inv = Rat.zero := byComputing

--| The reciprocal of a number that isn't 0, as the fraction it computes.
theorem Rat.invOfNonzero ∀ (x: Rat)
    (nonzero: x ≠ Rat.zero):
    x.inv
      = Rat.fraction
        (x.num.sign * x.den.toInt)
        x.num.natAbs
        [positive := Int.natAbsPos x.num (Rat.numNonzero x nonzero)] :=
  Decidable.elimEq _ _ _ _ (h => byComputing) (r => Void.impossible (r nonzero))

--| A number times its reciprocal is 1.
theorem Rat.mulInv ∀ (x: Rat) (nonzero: x ≠ Rat.zero): x * x.inv = Rat.one :=
  let sign := Int.natAbsSign x.num
  let positive := Int.natAbsPos x.num (Rat.numNonzero x nonzero)
  calc Rat.mul x x.inv
    _ = Rat.mul x (Rat.fraction (x.num.sign * x.den.toInt) x.num.natAbs [positive := positive]) :=
      Eq.cong (t => Rat.mul x t) (Rat.invOfNonzero x nonzero)
    _ = Rat.fraction
        (x.num * (x.num.sign * x.den.toInt))
        (x.den * x.num.natAbs)
        [positive := Nat.mulPos x.den x.num.natAbs x.denPos positive] :=
      Rat.mulFraction x (x.num.sign * x.den.toInt) x.num.natAbs positive
    _ = Rat.one :=
      Rat.fractionOf
        (x.num * (x.num.sign * x.den.toInt))
        (x.den * x.num.natAbs)
        (Nat.mulPos x.den x.num.natAbs x.denPos positive)
        Rat.one
        (algebra [x.den.toInt * sign])

test "rat: pow" := Rat.pow (Rat.fraction 2 3) 3 == Rat.fraction 8 27 ∧ Rat.pow (Rat.fraction 2 3) 0 == Rat.one

test "rat: decimal literal" := (0.5: Rat) == Rat.fraction 1 2 ∧ (-0.25: Rat) == Rat.fraction (-1) 4

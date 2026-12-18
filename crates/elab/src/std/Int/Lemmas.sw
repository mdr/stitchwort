--| `Int` lemmas proved with `arithmetic` and `algebra`: sizes of products, and
--| division and remainders by a divisor that isn't a constant.
-- They live here, not in `Int/Int.sw`, which `arithmetic` itself needs.

--| `|x * y| = |x| * |y|`.
theorem Int.natAbsMul ∀ (x y: Int): Int.natAbs (x * y) = Int.natAbs x * Int.natAbs y := match x, y with
  | OfNat m, OfNat n => byComputing
  | OfNat m, NegSucc n => Int.natAbsNeg (OfNat (m * Succ n))
  | NegSucc m, OfNat n => Int.natAbsNeg (OfNat (Succ m * n))
  | NegSucc m, NegSucc n => byComputing

--| Only 0 has size 0.
theorem Int.natAbsZero ∀ (x: Int) (h: Int.natAbs x = 0): x = 0 := match x with | OfNat n => Eq.cong OfNat h

--| The size of `x` as an `Int` is `x` or `-x`.
theorem Int.natAbsCases ∀ (x: Int): (Nat.toInt (Int.natAbs x) = x) ∨ (Nat.toInt (Int.natAbs x) = 0 - x) := match x with
  | OfNat n => Inl byComputing
  | NegSucc n => Inr byComputing

-- Sizes. `arithmetic` knows what `Int.natAbs x` is (`Int.natAbsDichotomy`), so
-- each of these is `arithmetic`; they're stated for `rewrite` and for listing
-- as facts where the goal's terms only match after rewriting.

--| `x ≤ |x|`.
theorem Int.leNatAbs ∀ (x: Int): x ≤ Nat.toInt (Int.natAbs x) := arithmetic

--| `-x ≤ |x|`.
theorem Int.negLeNatAbs ∀ (x: Int): 0 - x ≤ Nat.toInt (Int.natAbs x) := arithmetic

--| `|x| = x` for `x` that isn't negative.
theorem Int.natAbsOfNonneg ∀ (x: Int) (nonneg: 0 ≤ x): Nat.toInt (Int.natAbs x) = x := arithmetic

--| `|x| = -x` for negative `x`.
theorem Int.natAbsOfNeg ∀ (x: Int) (neg: x < 0): Nat.toInt (Int.natAbs x) = 0 - x := arithmetic

--| `|-x| = |x|`, with `-x` written `0 - x` (`Int.natAbsNeg` is the same for
--| `Int.neg x`).
theorem Int.natAbsNegate ∀ (x: Int): Int.natAbs (0 - x) = Int.natAbs x := arithmetic

--| `|x - y| = |y - x|`.
theorem Int.natAbsSubComm ∀ (x y: Int): Int.natAbs (x - y) = Int.natAbs (y - x) := arithmetic

--| The triangle inequality, `|x + y| ≤ |x| + |y|` (Lean's `Int.natAbs_add_le`).
theorem Int.natAbsAdd ∀ (x y: Int): Int.natAbs (x + y) ≤ Int.natAbs x + Int.natAbs y := arithmetic

--| `|x - y| ≤ |x| + |y|` (Lean's `Int.natAbs_sub_le`).
theorem Int.natAbsSubLe ∀ (x y: Int): Int.natAbs (x - y) ≤ Int.natAbs x + Int.natAbs y := arithmetic

--| The triangle inequality for distances: going from `a` to `c` by way of
--| `b` is no shorter, `|a - c| ≤ |a - b| + |b - c|`.
theorem Int.natAbsTriangle ∀ (a b c: Int): Int.natAbs (a - c) ≤ Int.natAbs (a - b) + Int.natAbs (b - c) := arithmetic

--| The reverse triangle inequality, `|x| - |y| ≤ |x - y|`, with `Nat`
--| subtraction on the left (so it's 0 when `|x| ≤ |y|`).
theorem Int.natAbsSubNatAbs ∀ (x y: Int): Int.natAbs x - Int.natAbs y ≤ Int.natAbs (x - y) := arithmetic

--| Only 1 and -1 square to 1, and both have size 1.
theorem Int.natAbsOfMulSelfOne ∀ (x: Int) (square: x * x = 1): Int.natAbs x = 1 :=
  Nat.mulSelfOne (Int.natAbs x) (arithmetic [Int.mulSelf x])

--| A number between `-|d|` and `|d|`, exclusive, is smaller in size than
--| `d`.
theorem Int.natAbsLt ∀ (x d: Int)
    (low: 0 - Nat.toInt (Int.natAbs d) < x)
    (high: x < Nat.toInt (Int.natAbs d)):
    Int.natAbs x < Int.natAbs d :=
  match Int.natAbsCases x with | Inl _ | Inr _ => arithmetic

--| A multiple of `d` smaller in size than `d` is 0 times `d`.
theorem Int.smallMultiple ∀ (d k: Int) (nonzero: d ≠ 0) (small: Int.natAbs (d * k) < Int.natAbs d): k = 0 :=
  let sizes: Int.natAbs d * Int.natAbs k < Int.natAbs d := rewrite <- Int.natAbsMul d k then small
  let positive: Int.natAbs d ≠ 0 := zero => nonzero (Int.natAbsZero d zero)
  match size: Int.natAbs k with
    | Zero => Int.natAbsZero k size
    | Succ j => Void.impossible (arithmetic [Nat.leMulPos (Int.natAbs d) (Int.natAbs k) (arithmetic)])

--| Two quotients and remainders of the same number by `d`, each remainder
--| from 0 up to below `|d|`, are the same.
theorem Int.divModUniqueOf ∀ (d quotient remainder other otherRemainder: Int)
    (nonzero: d ≠ 0)
    (same: d * quotient + remainder = d * other + otherRemainder)
    (low: 0 ≤ remainder)
    (high: remainder < Nat.toInt (Int.natAbs d))
    (otherLow: 0 ≤ otherRemainder)
    (otherHigh: otherRemainder < Nat.toInt (Int.natAbs d)):
    (quotient = other) ∧ (remainder = otherRemainder) :=
  let difference: d * (quotient - other) = otherRemainder - remainder := algebra [same]
  let small: Int.natAbs (d * (quotient - other)) < Int.natAbs d :=
    rewrite difference then Int.natAbsLt (otherRemainder - remainder) d (arithmetic) (arithmetic)
  let zero: quotient - other = 0 := Int.smallMultiple d (quotient - other) nonzero small
  let none: d * (quotient - other) = 0 := algebra [d * zero]
  Both (arithmetic) (arithmetic)

--| The quotient and remainder are the only ones with the division law and a
--| remainder from 0 up to below `|d|` (so `d` isn't 0).
theorem Int.divModUnique ∀ (a d quotient remainder: Int)
    (law: d * quotient + remainder = a)
    (low: 0 ≤ remainder)
    (high: remainder < Nat.toInt (Int.natAbs d)):
    (a / d = quotient) ∧ (a % d = remainder) :=
  let ok: d ≠ 0 := zero => Void.impossible (arithmetic [rewrite zero at high then high])
  Int.divModUniqueOf d
    (a / d)
    (a % d)
    quotient
    remainder
    ok
    (Eq.trans (Int.divAddMod a d) law.flipped)
    (Int.modNonneg a d)
    (Int.modLtAbs a d)
    low
    high

--| A nonzero integer has a nonzero size.
theorem Int.natAbsPos ∀ (d: Int) (nonzero: d ≠ 0): 0 < Int.natAbs d :=
  let positive: Int.natAbs d ≠ 0 := zero => nonzero (Int.natAbsZero d zero)
  arithmetic

--| `(d * a) / d = a` for a nonzero `d` (Lean's `Int.mul_ediv_cancel_left`).
theorem Int.mulDivCancel ∀ (d a: Int) [auto ok: d ≠ 0]: (d * a) / d = a :=
  let positive := Int.natAbsPos d ok
  And.left (Int.divModUnique (d * a) d a 0 (algebra) (arithmetic) (arithmetic))

--| A multiple of a nonzero `d` divided by `d` is the other factor (Lean's
--| `Int.ediv_eq_of_eq_mul_right`).
theorem Int.divEqOfEqMul ∀ (n d c: Int) (nonzero: d ≠ 0) (e: n = d * c): n / d = c :=
  Eq.trans (Eq.cong (m => m / d) e) (Int.mulDivCancel d c [ok := nonzero])

--| With `x = d * quotient + remainder`, adding `d * q` adds `q` to the
--| quotient.
theorem Int.addMulRegroup ∀ (x d q quotient remainder: Int)
    (law: d * quotient + remainder = x):
    d * (quotient + q) + remainder = x + d * q :=
  algebra [law]

--| Adding a multiple of `d`, a negative one too, keeps the remainder (Lean's
--| `Int.add_mul_emod_self_left`).
theorem Int.modAddMul ∀ (x d q: Int): (x + d * q) % d = x % d :=
  if zero: d = 0 then rewrite zero, Int.zeroMul q, Int.addZero x
  else
    And.right
      (Int.divModUnique
        (x + d * q)
        d
        (x / d + q)
        (x % d)
        (Int.addMulRegroup x d q (x / d) (x % d) (Int.divAddMod x d))
        (Int.modNonneg x d)
        (Int.modLtAbs x d))

--| Adding `n` whole steps of a nonzero `step` adds `n` to the quotient and
--| keeps the remainder: the quotient and remainder halves of one fact, so
--| [`Int.addMulMod`] and [`Int.addMulDiv`] are its two projections.
theorem Int.addMulDivMod ∀ (x step n: Int)
    (nonzero: step ≠ 0):
    ((x + n * step) / step = x / step + n) ∧ ((x + n * step) % step = x % step) :=
  let law: step * (x / step + n) + x % step = x + n * step := algebra [Int.divAddMod x step]
  Int.divModUnique (x + n * step) step (x / step + n) (x % step) law (Int.modNonneg x step) (Int.modLtAbs x step)

--| Adding `n` whole steps of a nonzero `step` keeps the remainder (`n` may be
--| negative). Same as [`Int.modAddMul`] with the factors the other way round.
theorem Int.addMulMod ∀ (x step n: Int) (nonzero: step ≠ 0): (x + n * step) % step = x % step :=
  And.right (Int.addMulDivMod x step n nonzero)

--| Adding `n` whole steps of a nonzero `step` adds `n` to the quotient.
theorem Int.addMulDiv ∀ (x step n: Int) (nonzero: step ≠ 0): (x + n * step) / step = x / step + n :=
  And.left (Int.addMulDivMod x step n nonzero)

--| With `x = d * quotient + remainder`, the remainder plus `y` is `x + y`
--| less `d * quotient`.
theorem Int.remainderAddRegroup ∀ (x y d quotient remainder: Int)
    (law: d * quotient + remainder = x):
    remainder + y = (x + y) + d * (0 - quotient) :=
  algebra [law]

--| Only the remainder of `x` matters to the remainder of `x + y` (Lean's
--| `Int.emod_add_emod`).
theorem Int.modModAdd ∀ (x y d: Int): (x % d + y) % d = (x + y) % d :=
  rewrite Int.remainderAddRegroup x y d (x / d) (x % d) (Int.divAddMod x d) then Int.modAddMul (x + y) d (0 - x / d)

--| `a - b = 0` means `a = b`.
theorem Int.subEqZero ∀ (a b: Int) (h: a - b = 0): a = b := arithmetic

theorem Int.negOfNatZero ∀ (k: Nat) (h: Int.neg (OfNat k) = 0): k = 0 := arithmetic

--| No zero divisors (Lean's `Int.mul_eq_zero`).
theorem Int.mulEqZero ∀ (a b: Int) (h: a * b = 0): (a = 0) ∨ (b = 0) := match a, b with
  | OfNat m, OfNat n =>
    match Nat.mulEqZero m n (Int.ofNatInjective (m * n) 0 h) with
      | Inl z => Inl (Eq.cong OfNat z)
      | Inr z => Inr (Eq.cong OfNat z)
  | OfNat m, NegSucc n =>
    match Nat.mulEqZero m (Succ n) (Int.negOfNatZero (m * Succ n) h) with
      | Inl z => Inl (Eq.cong OfNat z)
      | Inr z => Void.impossible (arithmetic)
  | NegSucc m, OfNat n =>
    match Nat.mulEqZero (Succ m) n (Int.negOfNatZero (Succ m * n) h) with
      | Inl z => Void.impossible (arithmetic)
      | Inr z => Inr (Eq.cong OfNat z)

--| A nonzero factor cancels (Lean's `Int.mul_left_cancel`).
theorem Int.mulCancelLeft ∀ (c a b: Int) (nonzero: c ≠ 0) (h: c * a = c * b): a = b :=
  match Int.mulEqZero c
    (a - b)
    (calc c * (a - b)
      _ = c * a - c * b := algebra
      _ = c * b - c * b := rewrite h
      _ = 0 := algebra) with
    | Inl z => (nonzero z).impossible
    | Inr z => Int.subEqZero a b z

--| A square is the square of the size.
theorem Int.mulSelf ∀ (x: Int): x * x = OfNat (Int.natAbs x * Int.natAbs x) := match x with
  | OfNat _ | NegSucc _ => byComputing

--| Two squares add up to 0 only when both are 0.
theorem Int.sumSquaresZero ∀ (x y: Int) (h: x * x + y * y = 0): (x = 0) ∧ (y = 0) :=
  let natural: Int.natAbs x * Int.natAbs x + Int.natAbs y * Int.natAbs y = 0 :=
    Int.ofNatInjective _ 0 (rewrite Int.mulSelf x, Int.mulSelf y at h then h)
  Both
    (Int.natAbsZero x (Nat.mulSelfZero (Int.natAbs x) (arithmetic)))
    (Int.natAbsZero y (Nat.mulSelfZero (Int.natAbs y) (arithmetic)))

--| Equal squares: the same number, or its negation.
theorem Int.squaresEq ∀ (x y: Int) (h: x * x = y * y): (x = y) ∨ (x + y = 0) :=
  match Int.mulEqZero (x - y) (x + y) (algebra [h]) with
    | Inl z => Inl (Int.subEqZero x y z)
    | Inr z => Inr z

test "Int.mulEqZero" := (0 * -3 == 0) && (-4 * 5 != 0)
test "Int.mulDivCancel" := (-7 * 13) / -7 == 13 && (5 * -4) / 5 == -4
test "Int.modAddMul" := (3 + -5 * 4) % -5 == 3 % -5 && (-2 + 7 * -3) % 7 == -2 % 7

-- `Int.toNatChecked`, signs, and wrapping with `Int.modNat`.

--| A number that `toNatChecked` takes is that number.
theorem Int.toNatCheckedSome ∀ (x: Int) (n: Nat) (checked: x.toNatChecked = Some n): x = n.toInt := match x with
  | OfNat m => Eq.cong OfNat (Option.someInjective checked)

--| A number that `toNatChecked` refuses is negative.
theorem Int.toNatCheckedNone ∀ (x: Int) (checked: x.toNatChecked = None): x < 0 := match x with
  | NegSucc m => arithmetic

--| `|x|` is `x` times its sign.
theorem Int.natAbsSign ∀ (x: Int): x.natAbs.toInt = x.sign * x := match x with
  | OfNat Zero => byComputing
  | OfNat (Succ _) | NegSucc _ => Eq.cong OfNat (arithmetic)

--| What `Int.sign` is, by the three cases for the sign of `x`.
theorem Int.signCases ∀ (x: Int): (x.sign = 1 ∧ 0 < x) ∨ (x.sign = 0 ∧ x = 0) ∨ (x.sign = -1 ∧ x < 0) := match x with
  | OfNat 0 => Inr (Inl (Both byComputing byComputing))
  | OfNat (Succ k) => Inl (Both byComputing (arithmetic))
  | NegSucc k => Inr (Inr (Both byComputing (arithmetic)))

--| The product of two consecutive integers is never negative.
theorem Int.mulNonnegSucc ∀ (d: Int): 0 ≤ d * (d + 1) := match e: Int.leq 0 d with
  | True => Int.mulNonneg d (d + 1) (arithmetic) (arithmetic)
  | False =>
    let flipped: d * (d + 1) = (-d) * (-d - 1) := algebra
    arithmetic [Int.mulNonneg (-d) (-d - 1) (arithmetic) (arithmetic)]

--| Scaling a count kept only when `b` holds: `v` times the kept count is the
--| count times `v` when `b` holds, else 0.
theorem Int.mulKeepIf ∀ (v: Int) (x: Nat) (b: Bool): v * (x.keepIf b).toInt = x.toInt * (if b then v else 0) :=
  match b with | True | False => algebra

--| Dividing a multiple of a positive number by it: if `|value|` is `times`
--| times `Succ below`, then `Succ below` times `value / Succ below` is `value`.
theorem Int.divExact ∀ (value: Int) (below times: Nat)
    (multiple: value.natAbs = times * Succ below):
    (Succ below).toInt * (value / (Succ below).toInt) = value :=
  match value, times with
    | OfNat n, times =>
      let quotient := Nat.divUnique n (Succ below) times 0 (arithmetic) (rewrite multiple then algebra)
      rewrite quotient then Eq.cong OfNat (rewrite multiple then algebra)
    | NegSucc m, Succ times =>
      let whole: m = times * Succ below + below :=
        arithmetic [(algebra: Succ times * Succ below = times * Succ below + Succ below)]
      let quotient := Nat.divUnique m (Succ below) times below (arithmetic) whole
      rewrite quotient then
        Eq.cong NegSucc (arithmetic [(algebra: times + below * Succ times = times * Succ below + below)])

--| A number below `size` wraps to itself.
theorem Int.modNatOfLt ∀ (size x: Nat) (inside: x < size): x.toInt.modNat size = x := match size with
  | Succ n => Nat.modSmall x (Succ n) inside

--| One step forward on a line of `size` is adding 1 and wrapping: the
--| conditional that goes back to 0 at the end is `modNat`.
theorem Int.modNatSuccWrap ∀ (size x: Nat)
    (inside: x < size):
    (if x + 1 == size then 0 else x + 1) = Int.modNat (x.toInt + 1) size :=
  match size with
    | Succ n =>
      match e: x + 1 == Succ n with
        | True => rewrite (arithmetic: x = n) then Eq.flipped (Nat.modSelf (Succ n))
        | False => Eq.flipped (Nat.modSmall (x + 1) (Succ n) arithmetic)

--| One step back on a line of `size` is subtracting 1 and wrapping: the
--| conditional that goes to the end from 0 is `modNat`.
theorem Int.modNatPredWrap ∀ (size x: Nat)
    (inside: x < size):
    (if x == 0 then size - 1 else x - 1) = Int.modNat (x.toInt - 1) size :=
  match size, x with
    | Succ n, Zero => byComputing
    | Succ n, Succ x =>
      rewrite (arithmetic: (Succ x).toInt - 1 = x.toInt) then Eq.flipped (Nat.modSmall x (Succ n) arithmetic)

--| On a line of `size`, `size * laps` more steps of any `velocity` land
--| where they did.
theorem Int.modNatPeriodic ∀ (size laps: Nat) (start: Int) (seconds: Nat) (velocity: Int):
    Int.modNat (start + velocity * (seconds + size * laps).toInt) size
      = Int.modNat (start + velocity * seconds.toInt) size :=
  rewrite (algebra: start + velocity * (seconds + size * laps).toInt
        = start + velocity * seconds.toInt + size.toInt * (laps.toInt * velocity)) then
    Int.modNatAddMulInt (start + velocity * seconds.toInt) size (laps.toInt * velocity)

-- Absolute values and floor division

--| `|x|` is never negative.
theorem Int.absNonneg ∀ (x: Int): 0 ≤ x.abs := match x with | OfNat _ | NegSucc _ => arithmetic

--| `|x|` is the size of `x`, as an `Int`.
theorem Int.absNatAbs ∀ (x: Int): x.abs = x.natAbs.toInt := match x with | OfNat _ | NegSucc _ => byComputing

--| The absolute value of a product is the product of the absolute values.
theorem Int.absMul ∀ (a b: Int): (a * b).abs = a.abs * b.abs := calc (a * b).abs
  _ = (a * b).natAbs.toInt := Int.absNatAbs (a * b)
  _ = (a.natAbs * b.natAbs).toInt := rewrite Int.natAbsMul a b
  _ = a.natAbs.toInt * b.natAbs.toInt := Int.toIntMul a.natAbs b.natAbs
  _ = a.abs * b.abs := rewrite Int.absNatAbs a, Int.absNatAbs b

--| `x` lies between `-s` and `s` exactly when `|x|` is at most `s`.
theorem Int.absLe ∀ (x s: Int): (0 - s ≤ x ∧ x ≤ s) ↔ x.abs ≤ s := match x with
  | OfNat _ | NegSucc _ => { forward = both => arithmetic, backward = within => (arithmetic, arithmetic) }

--| A positive factor on both sides of a `<` can be cancelled.
theorem Int.ltOfMulLtMul ∀ (a b m: Int) (positive: 0 < m) (fewer: a * m < b * m): a < b :=
  if lt: a < b then lt
  else
    let diff: 0 ≤ (a - b) * m := Int.mulNonneg (a - b) m arithmetic arithmetic
    let expand: (a - b) * m = a * m - b * m := algebra
    arithmetic

--| A positive number is at most any positive multiple of it: `b = a * k`
--| with `a` and `b` positive gives `a ≤ b` (Lean's `Int.le_of_dvd`).
theorem Int.leOfEqMul ∀ (a b k: Int) (positiveA: 0 < a) (positiveB: 0 < b) (e: b = a * k): a ≤ b :=
  if k ≤ 0 then
    let product := Int.mulNonneg a (0 - k) arithmetic arithmetic
    let expand: a * (0 - k) = 0 - b := algebra [e]
    Void.impossible (arithmetic)
  else
    let product := Int.mulNonneg a (k - 1) arithmetic arithmetic
    let expand: a * (k - 1) = b - a := algebra [e]
    arithmetic

--| A positive divisor's quotient plus one is more than enough steps to pass the dividend: `x` is less than
--| `(x / d + 1) * d`. From `d * (x / d) + x % d = x` and the remainder being less than `d`.
theorem Int.ltDivSuccMul ∀ (x d: Int) (positive: 0 < d): x < (x / d + 1) * d :=
  let split: d * (x / d) + x % d = x := Int.divAddMod x d
  let small: x % d < d.natAbs.toInt := Int.modLtAbs x d
  let expand: (x / d + 1) * d = d * (x / d) + d := algebra
  arithmetic

--| From `-s ≤ q * k ≤ s` to `q * |k| ≤ s`, for a count `q` (`q` copies of a step `k` stay within `s` of 0 in either
--| direction, so `q` copies of its size do too): the two sides together say `|q * k| ≤ s` ([`Int.absLe`]),
--| and `|q * k|` is `q * |k|` ([`Int.absMul`]).
theorem Int.mulAbsLeOfBounds ∀ (k s: Int) (q: Nat)
    (above: 0 - s ≤ q.toInt * k)
    (below: q.toInt * k ≤ s):
    q.toInt * k.abs ≤ s :=
  let same: (q.toInt * k).abs = q.toInt * k.abs := rewrite Int.absMul q.toInt k
  rewrite same.flipped then (Int.absLe (q.toInt * k) s).forward (above, below)

test "Int.absNonneg, Int.absMul" := (-3: Int).abs == 3 ∧ (-3 * 4: Int).abs == (-3: Int).abs * (4: Int).abs
test "Int.absLe" := (0 - 5 ≤ (-4: Int) ∧ (-4: Int) ≤ 5) == ((-4: Int).abs ≤ 5)
test "Int.ltOfMulLtMul" := (-2: Int) * 3 < 1 * 3 ∧ (-2: Int) < 1
test "Int.addMulMod, Int.addMulDiv" :=
  (-7 + (-2) * 3: Int) % 3 == (-7: Int) % 3 ∧ (-7 + (-2) * 3: Int) / 3 == (-7: Int) / 3 + (-2)
test "Int.mulAbsLeOfBounds" := (3: Int) * (-4: Int).abs == 12 ∧ (0 - 12: Int) ≤ (3: Int) * -4
test "Int.ltDivSuccMul" := (-7: Int) < (-7 / 3 + 1) * 3 ∧ (8: Int) < (8 / 3 + 1) * 3

test "Int.toNatCheckedSome, Int.toNatCheckedNone" := (5: Int).toNatChecked == Some 5 ∧ (-5: Int).toNatChecked == None
test "Int.natAbsSign" := (-7: Int).natAbs.toInt == (-7: Int).sign * -7 ∧ (4: Int).natAbs.toInt == (4: Int).sign * 4
test "Int.mulNonnegSucc" := 0 ≤ (-4: Int) * (-4 + 1) ∧ 0 ≤ (3: Int) * (3 + 1)
test "Int.mulKeepIf" :=
  (-3: Int) * (Nat.keepIf 4 True).toInt == (4: Nat).toInt * -3
    ∧ (-3: Int) * (Nat.keepIf 4 False).toInt == (4: Nat).toInt * 0
test "Int.divExact" := (3: Nat).toInt * (-12 / (3: Nat).toInt) == -12
test "Int.modNatOfLt" := Int.modNat (2: Nat).toInt 5 == 2
test "Int.modNatSuccWrap, Int.modNatPredWrap" :=
  (if 4 + 1 == 5 then 0 else 4 + 1) == Int.modNat ((4: Nat).toInt + 1) 5
    ∧ (if 0 == 0 then 5 - 1 else 0 - 1) == Int.modNat ((0: Nat).toInt - 1) 5
test "Int.modNatPeriodic" :=
  Std.Int.modNat (2 + -3 * (1 + 5 * 4: Nat).toInt) 5 == Std.Int.modNat (2 + -3 * (1: Nat).toInt) 5

--| A number compares equal to itself.
theorem Int.compareSelf ∀ (x: Int): Int.compare x x = Equal := match x with
  | OfNat n => Nat.compareSelf n
  | NegSucc n => Nat.compareSelf n

--| Scaling two differences by positive numbers keeps their signs: if
--| `(a - b) * p = (c - e) * q` with `p` and `q` positive, `a < b` gives `c < e`.
theorem Int.ltOfScaled ∀ (a b c e p q: Int)
    (positiveP: 0 < p)
    (positiveQ: 0 < q)
    (scaled: (a - b) * p = (c - e) * q)
    (less: a < b):
    c < e :=
  if lt: c < e then lt
  else
    let gap := Int.mulNonneg (b - a - 1) p arithmetic arithmetic
    let rest := Int.mulNonneg (c - e) q arithmetic arithmetic
    let expand: (b - a - 1) * p = 0 - (c - e) * q - p := algebra [scaled]
    Void.impossible (arithmetic)

--| Two comparisons whose differences are positive multiples of each other
--| agree: `(a - b) * p = (c - e) * q` with `p` and `q` positive gives
--| `Int.compare a b = Int.compare c e`.
theorem Int.compareScaled ∀ (a b c e p q: Int)
    (positiveP: 0 < p)
    (positiveQ: 0 < q)
    (scaled: (a - b) * p = (c - e) * q):
    Int.compare a b = Int.compare c e :=
  let back: (c - e) * q = (a - b) * p := scaled.flipped
  let turned: (b - a) * p = (e - c) * q := algebra [scaled]
  let turnedBack: (e - c) * q = (b - a) * p := turned.flipped
  if below: a < b then
    rewrite Int.compareOfLess a b below,
        Int.compareOfLess c e (Int.ltOfScaled a b c e p q positiveP positiveQ scaled below)
  else if above: b < a then
    let flipped := Int.ltOfScaled b a e c p q positiveP positiveQ turned above
    calc Int.compare a b
      _ = Ordering.flip (Int.compare b a) := Int.compareFlip b a
      _ = Ordering.flip Less := Eq.cong Ordering.flip (Int.compareOfLess b a above)
      _ = Ordering.flip (Int.compare e c) := (Eq.cong Ordering.flip (Int.compareOfLess e c flipped)).flipped
      _ = Int.compare c e := (Int.compareFlip e c).flipped
  else
    let notBelow: ¬(c < e) := lt => below (Int.ltOfScaled c e a b q p positiveQ positiveP back lt)
    let notAbove: ¬(e < c) := gt => above (Int.ltOfScaled e c b a q p positiveQ positiveP turnedBack gt)
    let same: a = b := arithmetic
    let sameOther: c = e := arithmetic
    rewrite same, sameOther, Int.compareSelf b, Int.compareSelf e

--| `Int.subNatNat (x + a) a` is the natural `x` as an integer.
theorem Int.subNatNatCancel ∀ (x a: Nat): Int.subNatNat (x + a) a = OfNat x :=
  rewrite (arithmetic: a - (x + a) = 0), (arithmetic: x + a - a = x)

--| Transporting `Int.leq` across equal values.
theorem Int.leqVia ∀ (a b c d: Int) (ea: a = c) (eb: b = d) (h: Int.leq c d = True): Int.leq a b = True :=
  rewrite ea, eb then h

--| `Int.leq x x = True`: integer comparison is reflexive.
theorem Int.leRefl ∀ (x: Int): Int.leq x x = True := match x with | OfNat n | NegSucc n => Nat.leRefl n

--| A signed natural that is zero as an integer has zero magnitude.
theorem Int.signedZero ∀ (s: Bool) (x: Nat) (h: Int.signed s x = OfNat 0): x = 0 := match s, x with
  | False, x => Int.ofNatInjective x 0 h
  | True, Zero => byComputing

--| Every integer is zero or not zero.
theorem Int.zeroCases ∀ (x: Int): (x = OfNat 0) ∨ (x ≠ OfNat 0) := match x with
  | OfNat Zero => Inl byComputing
  | OfNat (Succ k) => Inr (h => Bool.falseNotTrue (Eq.cong (y => Nat.equal (Int.toNat y) 0) h))
  | NegSucc k => Inr (Int.negSuccNotOfNat k 0)

--| Adding a positive natural to an integer moves it strictly up.
theorem Int.lessAddPos ∀ (k: Nat) (pk: 0 < k) (x: Int): Int.less x (Int.add x (OfNat k)) = True := match x with
  | OfNat n => (arithmetic: Nat.leq (Succ n) (n + k) = True)
  | NegSucc n =>
    match h: Succ n - k with
      | Zero => byComputing
      | Succ j => (arithmetic: Nat.leq (Succ j) n = True)

--| Two pairs are equal from their components' equalities.
theorem Int.pairEq ∀ (i j: Int) (x y: Bool) (e: i = j) (f: x = y): (i, x) = (j, y) := rewrite e, f

--| A positive integer has positive size.
theorem Int.natAbsPosOfPos ∀ (i: Int) (h: Int.less (OfNat 0) i = True): 0 < Int.natAbs i := match i with
  | OfNat n => arithmetic

--| Transitivity of `Int.leq`.
theorem Int.leqTrans ∀ (a b c: Int) (x: Int.leq a b = True) (y: Int.leq b c = True): Int.leq a c = True := arithmetic

--| Negating the left factor negates the product.
theorem Int.negMul ∀ (q p: Nat): Int.mul (Int.neg (OfNat q)) (OfNat p) = Int.neg (OfNat (q * p)) := algebra

--| Negating the left factor negates the product, for any integer.
theorem Int.negIntMul ∀ (i: Int) (p: Nat): Int.mul (Int.neg i) (OfNat p) = Int.neg (Int.mul i (OfNat p)) := algebra

--| The sign of a signed natural survives taking its size.
theorem Int.signedNatAbs ∀ (s: Bool) (k: Nat): Int.signed s (Int.natAbs (Int.signed s k)) = Int.signed s k :=
  match s, k with
    | False, k => byComputing
    | True, Zero | Succ _ => byComputing

--| Transitivity of `Int.less` followed by `Int.leq`.
theorem Int.ltLeTrans ∀ (a b c: Int) (x: Int.less a b = True) (y: Int.leq b c = True): Int.less a c = True := arithmetic

--| A positive integer is not zero.
theorem Int.posNonzero ∀ (n: Nat) (h: 0 < n): OfNat n ≠ OfNat 0 := match n with | Succ m => (e => cases)

--| A signed natural with positive magnitude is not zero.
theorem Int.signedNonzero ∀ (s: Bool) (n: Nat) (pn: 0 < n): Int.signed s n ≠ OfNat 0 := match s, n with
  | False | True, Succ _ => (e => cases)

--| The size of a signed natural is its magnitude.
theorem Int.natAbsSigned ∀ (s: Bool) (k: Nat): Int.natAbs (Int.signed s k) = k := match s, k with
  | False, k => byComputing
  | True, Zero | Succ _ => byComputing

--| `a ≤ b` and `b < a` cannot both hold on integers.
theorem Int.leLessAbsurd ∀ (a b: Int) (x: Int.leq a b = True) (y: Int.less b a = True): Void := arithmetic

--| Distributing multiplication over addition of integers.
theorem Int.addMulRight ∀ (f k: Int) (p: Nat):
    Int.add (Int.mul f (OfNat p)) (Int.mul k (OfNat p)) = Int.mul (Int.add f k) (OfNat p) :=
  algebra

--| `Int.signed` with the opposite sign is the negation.
theorem Int.signedFlip ∀ (s: Bool) (n: Nat): Int.signed s n = Int.neg (Int.signed (¬s) n) := match s with
  | False => algebra
  | True => byComputing

--| Factoring a subtraction of one out of a product.
theorem Int.subOneMul ∀ (g: Int) (p: Nat):
    Int.mul (Int.add (Int.neg g) (Int.neg (OfNat 1))) (OfNat p) = Int.neg (Int.mul (Int.add g (OfNat 1)) (OfNat p)) :=
  algebra

--| Negating an integer keeps its size bounded.
theorem Int.natAbsNegLe ∀ (g: Int) (h: Int.natAbs g ≤ 9007199254740992): Int.natAbs (Int.neg g) ≤ 9007199254740992 :=
  arithmetic

--| Negating `g + 1` keeps its size bounded.
theorem Int.natAbsNegSuccLe ∀ (g: Int)
    (h: Int.natAbs (Int.add g (OfNat 1)) ≤ 9007199254740992):
    Int.natAbs (Int.add (Int.neg g) (Int.neg (OfNat 1))) ≤ 9007199254740992 :=
  arithmetic

--| Negating both sides reverses strict order.
theorem Int.negLess ∀ (a b c d: Int)
    (h: Int.less b a = True)
    (ec: c = Int.neg a)
    (ed: d = Int.neg b):
    Int.less c d = True :=
  arithmetic

--| A non-negative signed natural is at least zero.
theorem Int.signedNonneg ∀ (k: Nat): Int.leq (OfNat 0) (Int.signed False k) = True := arithmetic

--| A negative signed natural is at most zero.
theorem Int.signedNonpos ∀ (k: Nat): Int.leq (Int.signed True k) (Int.signed True 0) = True := arithmetic

--| The integer `u - v` as `u - v` when `v ≤ u`.
theorem Int.subSignedLe ∀ (u v: Nat) (c: v ≤ u): Int.signed False (u - v) = Int.add (OfNat u) (Int.neg (OfNat v)) :=
  arithmetic

--| The integer `u - v` as `-(v - u)` when `u < v`.
theorem Int.subSignedGt ∀ (u v: Nat) (c: u < v): Int.signed True (v - u) = Int.add (OfNat u) (Int.neg (OfNat v)) :=
  arithmetic

--| Doubling `i = v` is the signed natural `2 * v`.
theorem Int.addSelfSigned ∀ (i: Int) (v: Nat) (h: i = OfNat v): Int.add i i = Int.signed False (v + v) := arithmetic

--| Natural `≤` from integer `≤` of their non-negative representations.
theorem Int.natLeOfLe ∀ (a b: Int) (ua ub: Nat)
    (k: Int.leq a b = True)
    (ea: a = OfNat ua)
    (eb: b = OfNat ub):
    ua ≤ ub :=
  arithmetic

--| Multiplying `Int.leq` on the right by a non-negative integer.
theorem Int.mulLeRight ∀ (a b c: Int)
    (h: Int.leq a b = True)
    (hc: Int.leq (OfNat 0) c = True):
    Int.leq (Int.mul a c) (Int.mul b c) = True :=
  let d: 0 ≤ (b - a) * c := Int.mulNonneg (b - a) c (arithmetic) hc
  let e: (b - a) * c = b * c - a * c := algebra
  arithmetic

--| Multiplying `Int.leq` on the left by a non-negative integer.
theorem Int.mulLeLeft ∀ (a b c: Int)
    (h: Int.leq a b = True)
    (hc: Int.leq (OfNat 0) c = True):
    Int.leq (Int.mul c a) (Int.mul c b) = True :=
  rewrite Int.mulComm c a, Int.mulComm c b then Int.mulLeRight a b c h hc

--| A nonzero integer times a positive natural is nonzero.
theorem Int.mulNonzero ∀ (n: Int) (p: Nat) (pp: 0 < p) (nz: n ≠ OfNat 0): Int.mul n (OfNat p) ≠ OfNat 0 := match n with
  | OfNat Zero => Void.impossible (nz byComputing)
  | OfNat (Succ k) =>
    let pos: 0 < Succ k * p := Nat.mulPos (Succ k) p byComputing pp
    rewrite (algebra: Int.mul (OfNat (Succ k)) (OfNat p) = OfNat (Succ k * p)) then (e => arithmetic)
  | NegSucc k =>
    let pos: 0 < Succ k * p := Nat.mulPos (Succ k) p byComputing pp
    rewrite (algebra: Int.mul (NegSucc k) (OfNat p) = Int.neg (OfNat (Succ k * p))) then (e => arithmetic)

--| Multiplying an integer of size at most `2^49` by 10 stays within `2^53`.
theorem Int.tenfoldBelow ∀ (f: Int)
    (h: Int.natAbs f ≤ 562949953421312):
    (Int.natAbs f ≤ 9007199254740992) ∧ (Int.natAbs (Int.mul f (OfNat 10)) ≤ 9007199254740992) :=
  Both (arithmetic) (arithmetic)

--| The negated tenfold bound.
theorem Int.tenfoldBelowNeg ∀ (g: Int)
    (h: Int.natAbs g ≤ 562949953421312):
    (Int.natAbs (Int.neg g) ≤ 9007199254740992) ∧ (Int.natAbs (Int.mul (Int.neg g) (OfNat 10)) ≤ 9007199254740992) :=
  Both (arithmetic) (arithmetic)

--| The integer arithmetic behind the division error bound.
theorem Int.divNearArith ∀ (ux uq: Int) (n q den p: Nat)
    (en: n = Int.natAbs ux)
    (eq: q = Int.natAbs uq)
    (pd: 0 < den)
    (err: Nat.absDiff (q * den) (n * p) * 9007199254740992 ≤ n * p + den * 4503599627370496)
    (sign: ((Int.less (OfNat 0) ux = True) ∧ (Int.leq (OfNat 0) uq = True))
      ∨ (((Int.less ux (OfNat 0) = True) ∧ (Int.leq uq (OfNat 0) = True)) ∨ (ux = OfNat 0))):
    (Int.leq
      (Int.mul (Int.mul uq (OfNat den)) (OfNat 9007199254740992))
      (Int.add (Int.mul (Int.mul ux (OfNat p)) (OfNat 9007199254740992)) (OfNat (n * p + den * 4503599627370496)))
      = True)
      ∧ (Int.leq
        (Int.mul (Int.mul ux (OfNat p)) (OfNat 9007199254740992))
        (Int.add (Int.mul (Int.mul uq (OfNat den)) (OfNat 9007199254740992)) (OfNat (n * p + den * 4503599627370496)))
        = True) :=
  let d: Nat.absDiff (q * den) (n * p) = ((q * den) - (n * p)) + ((n * p) - (q * den)) :=
    Nat.absDiffDef (q * den) (n * p)
  match sign with
    | Inl b =>
      let uqe: uq = OfNat q := arithmetic [b.right]
      let uxe: ux = OfNat n := arithmetic [b.left]
      rewrite uqe, uxe then Both (arithmetic) (arithmetic)
    | Inr r =>
      match r with
        | Inl b =>
          let uqe: uq = Int.neg (OfNat q) := arithmetic [b.right]
          let uxe: ux = Int.neg (OfNat n) := arithmetic [b.left]
          let mq := Int.negMul q den
          let mn := Int.negMul n p
          rewrite uqe, uxe then Both (arithmetic) (arithmetic)
        | Inr z =>
          let nz: n = 0 := arithmetic
          let np0: n * p = 0 := rewrite nz
          match Nat.zeroOrPos q with
            | Inl q0 =>
              let u0: uq = OfNat 0 := arithmetic
              rewrite z, u0, nz then Both (arithmetic) (arithmetic)
            | Inr qp =>
              let h: 1 * den ≤ q * den := Nat.leMulRight 1 q den qp
              Both (arithmetic) (arithmetic)

--| `Int.signed` with the opposite sign is the negation.
theorem Int.signedNot ∀ (s: Bool) (m: Nat): Int.signed (¬s) m = Int.neg (Int.signed s m) := match s with
  | True => Int.signedFlip False m
  | False => Int.signedFlip True m

--| A negative integer: not at least zero.
theorem Int.lessZeroOfNotNonneg ∀ (a: Int) (h: Int.leq (OfNat 0) a = False): Int.less a (OfNat 0) = True := arithmetic

--| Strictly below is at most.
theorem Int.leOfLess ∀ (a b: Int) (h: Int.less a b = True): Int.leq a b = True := arithmetic

--| The integers' side of `Float.Theory.sumNear`: `g` and `n` are at most `m`
--| in size, with `m ≤ 7e15 w` and `w ≥ 2`. A rounded sum `s` that meets
--| `Float.addRelError`'s bound (`2^53 ||s| − |g + n|| ≤ |g + n| + 2^52`) and
--| has the exact sum's sign is within `2 w` of it.
theorem Int.roundedSumNear ∀ (g n s: Int) (w m: Nat)
    (w2: 2 ≤ w)
    (mw: m ≤ w * 7000000000000000)
    (gLo: Int.leq (Int.neg (OfNat m)) g = True)
    (gHi: Int.leq g (OfNat m) = True)
    (nLo: Int.leq (Int.neg (OfNat m)) n = True)
    (nHi: Int.leq n (OfNat m) = True)
    (err: Nat.absDiff (Int.natAbs s * 1) (Int.natAbs (Int.add g n)) * 9007199254740992
      ≤ Int.natAbs (Int.add g n) + 1 * 4503599627370496)
    (sign: ((Int.leq (OfNat 0) (Int.add g n) = True) ∧ (Int.leq (OfNat 0) s = True))
      ∨ ((Int.less (Int.add g n) (OfNat 0) = True) ∧ (Int.leq s (OfNat 0) = True))):
    (Int.leq (Int.add g n) (Int.add s (OfNat (w * 2))) = True)
      ∧ (Int.leq s (Int.add (Int.add g n) (OfNat (w * 2))) = True) :=
  match sign with
    | Inl b | Inr b =>
      let b1 := b.left
      let b2 := b.right
      Both (arithmetic) (arithmetic)

--| The sum of two units of size at most `m ≤ 7e15 w`, `w ≥ 1`, is below `t`
--| when `w · 10^18 ≤ t`.
theorem Int.sumSmallNear ∀ (g n: Int) (w m t: Nat)
    (w2: 2 ≤ w)
    (mw: m ≤ w * 7000000000000000)
    (gLo: Int.leq (Int.neg (OfNat m)) g = True)
    (gHi: Int.leq g (OfNat m) = True)
    (nLo: Int.leq (Int.neg (OfNat m)) n = True)
    (nHi: Int.leq n (OfNat m) = True)
    (top: w * 1000000000000000000 ≤ t):
    Int.natAbs (Int.add g n) < t :=
  arithmetic

--| If `u < (f + 1) * p` and `v = f * p`, then `u < v + p`.
theorem Int.belowNextWhole ∀ (u v f: Int) (p: Nat)
    (h: Int.less u (Int.mul (Int.add f (OfNat 1)) (OfNat p)) = True)
    (ev: v = Int.mul f (OfNat p)):
    Int.less u (Int.add v (OfNat p)) = True :=
  let d: Int.mul (Int.add f (OfNat 1)) (OfNat p) = Int.add (Int.mul f (OfNat p)) (OfNat p) := algebra
  arithmetic

--| The negated form of `belowNextWhole`: if `w < (g + 1) * p`, then `-g * p < -w + p`.
theorem Int.aboveNextWhole ∀ (u w v g: Int) (p: Nat)
    (h: Int.less w (Int.mul (Int.add g (OfNat 1)) (OfNat p)) = True)
    (eu: u = Int.neg w)
    (ev: v = Int.mul (Int.neg g) (OfNat p)):
    Int.less v (Int.add u (OfNat p)) = True :=
  let d: Int.mul (Int.add g (OfNat 1)) (OfNat p) = Int.add (Int.mul g (OfNat p)) (OfNat p) := algebra
  let n: Int.mul (Int.neg g) (OfNat p) = Int.neg (Int.mul g (OfNat p)) := algebra
  arithmetic

--| A whole number `c` of units `h * 2` at least `(k + 1/2)` of them is at least `k + 1`.
theorem Int.halfStep ∀ (c u: Int) (h k p: Nat)
    (hp: 0 < h)
    (ep: p = h * 2)
    (hu: Int.leq (OfNat ((2 * k + 1) * h)) u = True)
    (hc: Int.leq u (Int.mul c (OfNat p)) = True):
    Int.leq (OfNat (k + 1)) c = True :=
  let hc2: Int.leq u (Int.mul c (OfNat (h * 2))) = True := J (q z => Int.leq u (Int.mul c (OfNat q)) = True) hc ep
  match c with
    | OfNat j =>
      let e: Int.mul (OfNat j) (OfNat (h * 2)) = OfNat (j * (h * 2)) := Int.mul.eq1 j (h * 2)
      let a: (2 * k + 1) * h ≤ (2 * j) * h := arithmetic [Nat.doubleMul j h]
      arithmetic [Nat.cancelLe (2 * k + 1) (2 * j) h hp a]
    | NegSucc j =>
      let big: 1 * (h * 2) ≤ (j + 1) * (h * 2) := Nat.leMulRight 1 (j + 1) (h * 2) (arithmetic)
      Void.impossible (arithmetic [Int.mul.eq3 j (h * 2)])

--| `k ≤ c` scaled by `p`, for a natural `k`.
theorem Int.mulLeOf ∀ (c: Int) (k p: Nat)
    (h: Int.leq (OfNat k) c = True):
    Int.leq (OfNat (k * p)) (Int.mul c (OfNat p)) = True :=
  match c with | OfNat j => arithmetic [Nat.leMulRight k j p (arithmetic), Int.mul.eq1 j p]

--| A signed product, the sign moved out.
theorem Int.signedScaled ∀ (s: Bool) (r p: Nat): Int.signed s (r * p) = Int.mul (Int.signed s r) (OfNat p) :=
  match s with | False | True => algebra

--| The integer arithmetic for a remainder step: signed values add up and a non-negative dividend has a non-negative remainder.
theorem Int.remStepArith ∀ (s: Bool) (m q d r: Nat) (ux ur qd: Int)
    (eu: ux = Int.signed s m)
    (er: ur = Int.signed s r)
    (eq: qd = Int.mul (Int.signed s q) (OfNat d))
    (eqd: Int.mul (Int.signed s q) (OfNat d) = Int.signed s (q * d))
    (low: q * d ≤ m)
    (rr: r = m - q * d)
    (high: m < Succ q * d):
    (Int.add ur qd = ux) ∧ ((Int.natAbs ur < d) ∧ (Int.leq (OfNat 0) ux = True → Int.leq (OfNat 0) ur = True)) :=
  let lt: m < q * d + d := arithmetic [Nat.mul.eq2 q d]
  match s with
    | False => Both (arithmetic) (Both (arithmetic) (n => arithmetic))
    | True => Both (arithmetic) (Both (arithmetic) (n => arithmetic))

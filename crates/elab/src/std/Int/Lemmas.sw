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

--| A number times a positive one keeps its sign.
theorem Int.isNegMulPos ∀ (x: Int) (n: Nat) (positive: 0 < n): (x * n.toInt).isNeg = x.isNeg := match x, n with
  | OfNat _, Succ _ => byComputing
  | NegSucc _, Succ _ => byComputing

--| Two integers of the same sign and size are the same.
theorem Int.eqOfSignSize ∀ (x y: Int) (sign: x.isNeg = y.isNeg) (size: x.natAbs = y.natAbs): x = y := cases

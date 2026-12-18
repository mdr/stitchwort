--| Facts about multiplying both sides of an inequality or an equation: scaling
--| and cancelling a factor, comparing fractions by cross-multiplying, and
--| scaling a distance. They are proved with `arithmetic` and `algebra`, so they
--| have a file of their own, which needs only `Nat/Arith.sw` and
--| `Nat/Order.sw`.

--| Multiplying a strict inequality on the right by a positive number keeps it.
theorem Nat.ltMulRight ∀ (a c d: Nat) (h: a < c) (pos: 0 < d): a * d < c * d :=
  arithmetic [Nat.leMulRight (Succ a) c d h, (algebra: Succ a * d = a * d + d)]

--| Multiplying a strict inequality on the left by a positive number keeps it.
theorem Nat.ltMulLeft ∀ (a c d: Nat) (h: a < c) (pos: 0 < d): d * a < d * c :=
  rewrite Nat.mulComm d a, Nat.mulComm d c then Nat.ltMulRight a c d h pos

--| Multiplying an inequality on the left keeps it.
theorem Nat.leMulLeft ∀ (a c d: Nat) (h: a ≤ c): d * a ≤ d * c :=
  rewrite Nat.mulComm d a, Nat.mulComm d c then Nat.leMulRight a c d h

--| Cancelling a positive factor on the right of `≤`.
theorem Nat.cancelLe ∀ (a b c: Nat) (pos: 0 < c) (h: a * c ≤ b * c): a ≤ b := match k: Nat.leq a b with
  | True => arithmetic
  | False => Void.impossible (arithmetic [Nat.ltMulRight b a c (arithmetic) pos])

--| Cancelling a positive factor on the right of `<`.
theorem Nat.cancelLess ∀ (a b c: Nat) (h: a * c < b * c): a < b := match k: Nat.leq b a with
  | True => Void.impossible (arithmetic [Nat.leMulRight b a c (arithmetic)])
  | False => arithmetic

--| Cancelling a positive factor written on the right of the left side.
theorem Nat.cancelLessComm ∀ (a b c: Nat) (h: a * c < c * b): a < b :=
  Nat.cancelLess a b c (J (y w => a * c < y) h (Nat.mulComm c b))

--| Scaling both sides of a difference by `c`, when `a ≤ b`.
theorem Nat.absDiffMulLe ∀ (a b c: Nat) (k: a ≤ b): Nat.absDiff a b * c = Nat.absDiff (a * c) (b * c) :=
  rewrite Nat.absDiffOfLe a b k, Nat.absDiffOfLe (a * c) (b * c) (Nat.leMulRight a b c k) then
    arithmetic [
      (Eq.trans
        (Eq.cong (x => x * c) (arithmetic: b = a + (b - a)))
        (algebra: (a + (b - a)) * c = a * c + (b - a) * c): b * c = a * c + (b - a) * c)
    ]

--| Scaling both sides of a difference by `c`.
theorem Nat.absDiffMul ∀ (a b c: Nat): Nat.absDiff a b * c = Nat.absDiff (a * c) (b * c) := match k: Nat.leq a b with
  | True => Nat.absDiffMulLe a b c (arithmetic)
  | False => rewrite Nat.absDiffComm a b, Nat.absDiffComm (a * c) (b * c) then Nat.absDiffMulLe b a c (arithmetic)

--| Comparing two fractions with equal cross-products, from a lower bound.
theorem Nat.scaleLe ∀ (x t1 d1 t2 d2: Nat) (p1: 0 < d1) (e: t1 * d2 = t2 * d1) (h: d1 * x ≤ t1): d2 * x ≤ t2 :=
  Nat.cancelLe (d2 * x) t2 d1 p1 (arithmetic [Nat.leMulRight (d1 * x) t1 d2 h, (algebra: d1 * x * d2 = d2 * x * d1)])

--| Comparing two fractions with equal cross-products, from a strict bound.
theorem Nat.scaleLess ∀ (x t1 d1 t2 d2: Nat) (p2: 0 < d2) (e: t1 * d2 = t2 * d1) (h: t1 < d1 * x): t2 < d2 * x :=
  Nat.cancelLess t2 (d2 * x) d1 (arithmetic [Nat.ltMulRight t1 (d1 * x) d2 h p2, (algebra: d1 * x * d2 = d2 * x * d1)])

--| Scaling a distance by equal denominators keeps the cross-multiplied distances equal.
theorem Nat.distScale ∀ (u t1 d1 t2 d2: Nat)
    (e: t1 * d2 = t2 * d1):
    Nat.absDiff (u * d1) t1 * d2 = Nat.absDiff (u * d2) t2 * d1 :=
  rewrite Nat.absDiffMul (u * d1) t1 d2, Nat.absDiffMul (u * d2) t2 d1, e, (algebra: u * d1 * d2 = u * d2 * d1)

--| Transferring `≤` across equal fractions.
theorem Nat.leAcross ∀ (a b c d k1 k2: Nat)
    (p1: 0 < k1)
    (ea: a * k2 = c * k1)
    (eb: b * k2 = d * k1)
    (h: a ≤ b):
    c ≤ d :=
  Nat.cancelLe c d k1 p1 (arithmetic [Nat.leMulRight a b k2 h])

--| Transferring `=` across equal fractions.
theorem Nat.eqAcross ∀ (a b c d k1 k2: Nat)
    (p2: 0 < k2)
    (ea: a * k2 = c * k1)
    (eb: b * k2 = d * k1)
    (h: c = d):
    a = b :=
  arithmetic [
    Nat.cancelLe a b k2 p2 (arithmetic [Eq.cong (x => x * k1) h]),
    Nat.cancelLe b a k2 p2 (arithmetic [Eq.cong (x => x * k1) h])
  ]

--| Multiplying a power of two by a bounded `k`.
theorem Nat.mulPowLe ∀ (k e b: Nat) (kb: k ≤ Nat.pow 2 b): k * Nat.pow 2 e ≤ Nat.pow 2 (b + e) :=
  J (y w => k * Nat.pow 2 e ≤ y) (Nat.leMulRight k (Nat.pow 2 b) (Nat.pow 2 e) kb) (Nat.powAdd 2 b e).flipped

--| `d · 2^a ≤ t < d · 2^b` puts `a` below `b`.
theorem Nat.powRoom ∀ (d t a b: Nat) (low: d * Nat.pow 2 a ≤ t) (small: t < d * Nat.pow 2 b): a < b :=
  match c: Nat.leq b a with
    | True =>
      Void.impossible (arithmetic [Nat.leMulLeft (Nat.pow 2 b) (Nat.pow 2 a) d (Nat.powMono 1 b a (arithmetic))])
    | False => arithmetic

--| `a * m ≤ b * m + c` when `a` and `b` are within `c / m` of each other: the
--| one-sided half of an absolute-difference bound after scaling by `m`.
theorem Nat.scaledAbsDiffLe ∀ (a b m c: Nat) (h: Nat.absDiff a b * m ≤ c): a * m ≤ b * m + c :=
  let d: Nat := Nat.absDiff a b
  let s: a * m ≤ (b + d) * m := Nat.leMulRight a (b + d) m (arithmetic)
  let e: (b + d) * m = b * m + d * m := algebra
  arithmetic

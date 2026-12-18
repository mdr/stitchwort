--| Facts about multiplying both sides of an inequality or an equation: scaling
--| and cancelling a factor, comparing fractions by cross-multiplying, and the
--| bounds on `Nat.absDiff` that follow. They are proved with `arithmetic` and
--| `algebra`, so they have a file of their own, which needs only
--| `Nat/Arith.sw` and `Nat/Order.sw`.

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

--| Chaining the cross-multiplied step relation for powers.
theorem Nat.powChain ∀ (p q r s u v w: Nat)
    (ih: p * s * r = u * v)
    (step: u * q * 2 = w * s):
    s * (p * q * (r * 2)) = s * (w * v) :=
  calc s * (p * q * (r * 2))
    _ = p * s * r * (q * 2) := (algebra: s * (p * q * (r * 2)) = p * s * r * (q * 2))
    _ = u * v * (q * 2) := Eq.cong (x => x * (q * 2)) ih
    _ = v * (u * q * 2) := (algebra: u * v * (q * 2) = v * (u * q * 2))
    _ = v * (w * s) := Eq.cong (x => v * x) step
    _ = s * (w * v) := (algebra: v * (w * s) = s * (w * v))

--| A quotient below `k`: `q * b ≤ t < b * k` gives `q < k`.
theorem Nat.quotLess ∀ (q b t k: Nat) (low: q * b ≤ t) (h: t < b * k): q < k :=
  Nat.cancelLess q k b (arithmetic [(algebra: b * k = k * b)])

--| A quotient at least `k`: `b * k ≤ t < (q + 1) * b` gives `k ≤ q`.
theorem Nat.quotAtLeast ∀ (q b t k: Nat) (high: t < Succ q * b) (h: b * k ≤ t): k ≤ q := match c: Nat.leq k q with
  | True => arithmetic
  | False => Void.impossible (arithmetic [Nat.leMulRight (Succ q) k b (arithmetic), (algebra: b * k = k * b)])

--| Cross-multiplied steps between fractions `nk / dk` at neighbouring
--| scales: the lower bound after halving.
theorem Nat.halveLow ∀ (nc dc nh dh: Nat)
    (pos: 0 < dc)
    (rel: nh * dc * 2 = nc * dh)
    (h: dc * 9007199254740992 ≤ nc):
    dh * 4503599627370496 ≤ nh :=
  Nat.cancelLe
    (dh * 4503599627370496)
    nh
    (dc * 2)
    (arithmetic)
    (arithmetic [
      (algebra: dh * 4503599627370496 * (dc * 2) = dc * 9007199254740992 * dh),
      Nat.leMulRight (dc * 9007199254740992) nc dh h,
      (Eq.trans (algebra: nh * (dc * 2) = nh * dc * 2) rel: nh * (dc * 2) = nc * dh)
    ])

--| The upper half of the halving step: `nh * dc * 2 = nc * dh` and `nc < dc * 2^54` give `nh < dh * 2^53`.
theorem Nat.halveHigh ∀ (nc dc nh dh: Nat)
    (pos: 0 < dh)
    (rel: nh * dc * 2 = nc * dh)
    (h: nc < dc * 18014398509481984):
    nh < dh * 9007199254740992 :=
  Nat.cancelLess nh
    (dh * 9007199254740992)
    (dc * 2)
    (arithmetic [
      (algebra: dh * 9007199254740992 * (dc * 2) = dc * 18014398509481984 * dh),
      Nat.ltMulRight nc (dc * 18014398509481984) dh h pos,
      (Eq.trans (algebra: nh * (dc * 2) = nh * dc * 2) rel: nh * (dc * 2) = nc * dh)
    ])

--| Lowering the upper bound across equal fractions: `nb < db * 2^53` gives `na < da * 2^53`.
theorem Nat.lowerHigh ∀ (na da nb db p: Nat)
    (pp: 0 < p)
    (pos: 0 < da)
    (rel: na * db * p = nb * da)
    (h: nb < db * 9007199254740992):
    na < da * 9007199254740992 :=
  Nat.cancelLess na
    (da * 9007199254740992)
    db
    (arithmetic [
      Nat.leMulPos (na * db) p pp,
      Nat.ltMulRight nb (db * 9007199254740992) da h pos,
      (algebra: db * 9007199254740992 * da = da * 9007199254740992 * db)
    ])

--| At `c = bitLength den + 53 - bitLength n`, `n / den × 2^c` is between
--| 2^52 and 2^54.
theorem Nat.firstLow ∀ (n den u v a dd: Nat)
    (pa: 0 < a)
    (pv: 0 < v)
    (rel: u * a = dd * 9007199254740992 * v)
    (ba: a ≤ n + n)
    (bd: den < dd):
    den * v * 4503599627370496 < n * u :=
  Nat.cancelLess
    (den * v * 4503599627370496)
    (n * u)
    a
    (arithmetic [
      Nat.ltMulRight
        (den * a)
        (dd * (n + n))
        (v * 4503599627370496)
        (arithmetic [Nat.ltMulRight den dd a bd pa, Nat.leMulLeft a (n + n) dd ba])
        (arithmetic),
      (algebra: den * v * 4503599627370496 * a = den * a * (v * 4503599627370496)),
      (algebra: dd * (n + n) * (v * 4503599627370496) = n * (dd * 9007199254740992 * v)),
      (Eq.trans (algebra: n * u * a = n * (u * a)) (Eq.cong (x => n * x) rel): n * u * a
        = n * (dd * 9007199254740992 * v))
    ])

--| The upper bound for the first scale: `n < a` and `dd ≤ 2 * den` bound `n * u`.
theorem Nat.firstHigh ∀ (n den u v a dd: Nat)
    (pa: 0 < a)
    (pv: 0 < v)
    (pdd: 0 < dd)
    (rel: u * a = dd * 9007199254740992 * v)
    (bn: n < a)
    (bD: dd ≤ den + den):
    n * u < den * v * 18014398509481984 :=
  Nat.cancelLess
    (n * u)
    (den * v * 18014398509481984)
    a
    (arithmetic [
      Nat.ltMulRight
        (n * dd)
        (a * (den + den))
        (v * 9007199254740992)
        (arithmetic [
          Nat.ltMulRight n a dd bn pdd,
          Nat.leMulLeft dd (den + den) a bD,
          (algebra: n * dd = n * dd),
          (algebra: a * dd = n * 0 + a * dd)
        ])
        (arithmetic),
      (algebra: den * v * 18014398509481984 * a = a * (den + den) * (v * 9007199254740992)),
      (algebra: n * dd * (v * 9007199254740992) = n * (dd * 9007199254740992 * v)),
      (Eq.trans (algebra: n * u * a = n * (u * a)) (Eq.cong (x => n * x) rel): n * u * a
        = n * (dd * 9007199254740992 * v))
    ])

--| `2^E × top / bottom` at `shift + E = s` is `n / den × 2^s`.
theorem Nat.shiftCross ∀ (n den u v us vs x: Nat)
    (rel: u * vs * x = us * v):
    x * (n * u) * (den * vs) = n * us * (den * v) :=
  calc x * (n * u) * (den * vs)
    _ = n * den * (u * vs * x) := (algebra: x * (n * u) * (den * vs) = n * den * (u * vs * x))
    _ = n * den * (us * v) := Eq.cong (y => n * den * y) rel
    _ = n * us * (den * v) := (algebra: n * den * (us * v) = n * us * (den * v))

--| Reassociating `shiftCross` with the factor `x` on the right.
theorem Nat.crossTwo ∀ (n den u v us vs x: Nat)
    (rel: u * vs * x = us * v):
    n * u * (den * vs) * x = n * us * (den * v) :=
  Eq.trans (algebra: n * u * (den * vs) * x = x * (n * u) * (den * vs)) (Nat.shiftCross n den u v us vs x rel)

--| Regrouping the product of two scaled whole numbers.
theorem Nat.wholeProduct ∀ (a b p: Nat): a * p * (b * p) * 1 = a * b * p * p := algebra

--| Regrouping a four-factor product.
theorem Nat.crossWhole ∀ (k d p q: Nat): k * d * p * q * 1 = k * q * (d * p) := algebra

--| Multiplying by a doubled factor commutes with doubling the product.
theorem Nat.doubleMul ∀ (j h: Nat): j * (h * 2) = (2 * j) * h := algebra

--| `r` on the grid of `P`: from `r + Y × P = X × P` and `r ≤ Q × P`,
--| `r = (X - Y) × P` with `X - Y ≤ Q`.
theorem Nat.gridSplit ∀ (r p x y q: Nat)
    (pp: 0 < p)
    (e: r + y * p = x * p)
    (b: r ≤ q * p):
    (r = (x - y) * p) ∧ (x - y ≤ q) :=
  let yx: y ≤ x := Nat.cancelLe y x p pp (arithmetic)
  let split: x * p = (x - y) * p + y * p :=
    Eq.trans (Eq.cong (t => t * p) (arithmetic: x = (x - y) + y)) (algebra: ((x - y) + y) * p = (x - y) * p + y * p)
  let re: r = (x - y) * p := arithmetic
  Both re (Nat.cancelLe (x - y) q p pp (arithmetic))

--| Doubling `2^e * q` is `q * 2^(e + 1)`.
theorem Nat.doubleShape ∀ (v e q: Nat) (h: v = Nat.pow 2 e * q): v + v = q * Nat.pow 2 (Succ e) :=
  rewrite h, Nat.powSucc 2 e then algebra

--| The quotient of `t = q * p + h < p * 2^53` is at most `2^53 - 1`.
theorem Nat.quotientRoom ∀ (t p q h: Nat)
    (split: t = q * p + h)
    (top: t < p * 9007199254740992):
    q + 1 ≤ 9007199254740992 :=
  let below: q * p < p * 9007199254740992 := arithmetic
  let less: q < 9007199254740992 :=
    Nat.cancelLess q 9007199254740992 p (J (y w => q * p < y) below (Nat.mulComm p 9007199254740992))
  arithmetic

--| Multiplying a power of two by a bounded `k`.
theorem Nat.mulPowLe ∀ (k e b: Nat) (kb: k ≤ Nat.pow 2 b): k * Nat.pow 2 e ≤ Nat.pow 2 (b + e) :=
  J (y w => k * Nat.pow 2 e ≤ y) (Nat.leMulRight k (Nat.pow 2 b) (Nat.pow 2 e) kb) (Nat.powAdd 2 b e).flipped

--| Grid points of up to 53 bits at spacing `2^e` are below 2^2098 units if `53 + e ≤ 2097`.
theorem Nat.gridRoom ∀ (k e: Nat) (kb: k ≤ Nat.pow 2 53) (room: 53 + e ≤ 2097): k * Nat.pow 2 e < Nat.pow 2 2098 :=
  let kLe: k * Nat.pow 2 e ≤ Nat.pow 2 (53 + e) := Nat.mulPowLe k e 53 kb
  Nat.leLessTrans
    (k * Nat.pow 2 e)
    (Nat.pow 2 2097)
    (Nat.pow 2 2098)
    (Nat.leTrans (k * Nat.pow 2 e) (Nat.pow 2 (53 + e)) (Nat.pow 2 2097) kLe (Nat.powMono 1 (53 + e) 2097 room))
    (Nat.powLtDouble 2097)

--| `d · 2^a ≤ t < d · 2^b` puts `a` below `b`.
theorem Nat.powRoom ∀ (d t a b: Nat) (low: d * Nat.pow 2 a ≤ t) (small: t < d * Nat.pow 2 b): a < b :=
  match c: Nat.leq b a with
    | True =>
      Void.impossible (arithmetic [Nat.leMulLeft (Nat.pow 2 b) (Nat.pow 2 a) d (Nat.powMono 1 b a (arithmetic))])
    | False => arithmetic

--| Below 2^2097 units, every binade's grid has room for its next point.
theorem Nat.roomFromSmall ∀ (d t: Nat)
    (small: t < d * Nat.pow 2 2097) (e: Nat)
    (low: d * Nat.pow 2 (e + 52) ≤ t):
    53 + e ≤ 2097 :=
  Nat.succLeOf e 2097 (Nat.powRoom d t (e + 52) 2097 low small)

--| The division error bound when the numerator is zero.
theorem Nat.divRelErrorZero ∀ (a den n p: Nat)
    (n0: n = 0)
    (a0: a = 0):
    Nat.absDiff (a * den) (n * p) * 9007199254740992 ≤ n * p + den * 4503599627370496 :=
  rewrite n0, a0

--| The multiplication error bound when a factor is zero.
theorem Nat.mulRelErrorZero ∀ (a n p: Nat)
    (n0: n = 0)
    (a0: a = 0):
    Nat.absDiff (a * p) n * 9007199254740992 ≤ n + p * 4503599627370496 :=
  rewrite n0, a0

--| The addition error bound when an addend is zero.
theorem Nat.addRelErrorZero ∀ (a n: Nat)
    (n0: n = 0)
    (a0: a = 0):
    Nat.absDiff (a * 1) n * 9007199254740992 ≤ n + 1 * 4503599627370496 :=
  rewrite n0, a0

--| `a * m ≤ b * m + c` when `a` and `b` are within `c / m` of each other: the
--| one-sided half of an absolute-difference bound after scaling by `m`.
theorem Nat.scaledAbsDiffLe ∀ (a b m c: Nat) (h: Nat.absDiff a b * m ≤ c): a * m ≤ b * m + c :=
  let d: Nat := Nat.absDiff a b
  let s: a * m ≤ (b + d) * m := Nat.leMulRight a (b + d) m (arithmetic)
  let e: (b + d) * m = b * m + d * m := algebra
  arithmetic

--| The error model's bound with the common unit `p` cancelled, from above:
--| `|a p − c p| k ≤ c p + p h` gives `a k ≤ c k + c + h`.
theorem Nat.relCancelUp ∀ (a c p k h: Nat)
    (pp: 0 < p)
    (err: Nat.absDiff (a * p) (c * p) * k ≤ c * p + p * h):
    a * k ≤ c * k + c + h :=
  let s: a * p * k ≤ c * p * k + (c * p + p * h) := Nat.scaledAbsDiffLe (a * p) (c * p) k (c * p + p * h) err
  let e1: a * p * k = a * k * p := algebra
  let e2: c * p * k + (c * p + p * h) = (c * k + c + h) * p := algebra
  Nat.cancelLe (a * k) (c * k + c + h) p pp (rewrite e1.flipped, e2.flipped then s)

--| The same bound from below: `c k ≤ a k + c + h`.
theorem Nat.relCancelDown ∀ (a c p k h: Nat)
    (pp: 0 < p)
    (err: Nat.absDiff (a * p) (c * p) * k ≤ c * p + p * h):
    c * k ≤ a * k + c + h :=
  let s: c * p * k ≤ a * p * k + (c * p + p * h) :=
    Nat.scaledAbsDiffLe (c * p) (a * p) k (c * p + p * h) (rewrite Nat.absDiffComm (c * p) (a * p) then err)
  let e1: c * p * k = c * k * p := algebra
  let e2: a * p * k + (c * p + p * h) = (a * k + c + h) * p := algebra
  Nat.cancelLe (c * k) (a * k + c + h) p pp (rewrite e1.flipped, e2.flipped then s)

--| The error model's two-sided bound with the common unit `p` cancelled: for
--| `aa = a p`, `cc = c p` and `hh = p h`, `|aa − cc| k ≤ cc + hh` gives both
--| `a k ≤ c k + c + h` and `c k ≤ a k + c + h`. (The equations let a caller
--| state the bound on its own terms, such as `Float.addRelError`'s.)
theorem Nat.relCancel ∀ (a c p k h aa cc hh: Nat)
    (pp: 0 < p)
    (ea: aa = a * p)
    (ec: cc = c * p)
    (eh: hh = p * h)
    (err: Nat.absDiff aa cc * k ≤ cc + hh):
    (a * k ≤ c * k + c + h) ∧ (c * k ≤ a * k + c + h) :=
  let e: Nat.absDiff (a * p) (c * p) * k ≤ c * p + p * h := rewrite ea.flipped, ec.flipped, eh.flipped then err
  Both (Nat.relCancelUp a c p k h pp e) (Nat.relCancelDown a c p k h pp e)

--| Regrouping for `relCancelScaled`: `r (v m) m = r (m m) v`.
theorem Nat.scaleLeft ∀ (r v m: Nat): r * (v * m) * m = r * (m * m) * v := algebra

--| Regrouping for `relCancelScaled`.
theorem Nat.scaleRight ∀ (wd v k m h: Nat):
    v * k * wd * m + (v * k * wd + v * m * h) = (wd * (k * m + k) + m * h) * v :=
  algebra

--| The error model's bound when both sides carry a scale `v` (and one a
--| further `m`): `|r v m − v k wd| m ≤ v k wd + v m h` gives
--| `r m m ≤ wd (k m + k) + m h`, with `v` cancelled.
theorem Nat.relCancelScaled ∀ (r wd v k m h: Nat)
    (pv: 0 < v)
    (err: Nat.absDiff (r * (v * m)) (v * k * wd) * m ≤ v * k * wd + v * m * h):
    r * (m * m) ≤ wd * (k * m + k) + m * h :=
  let a: r * (v * m) * m ≤ v * k * wd * m + (v * k * wd + v * m * h) :=
    Nat.scaledAbsDiffLe (r * (v * m)) (v * k * wd) m (v * k * wd + v * m * h) err
  let b: r * (m * m) * v ≤ (wd * (k * m + k) + m * h) * v :=
    rewrite (Nat.scaleLeft r v m).flipped, (Nat.scaleRight wd v k m h).flipped then a
  Nat.cancelLe (r * (m * m)) (wd * (k * m + k) + m * h) v pv b

--| `Int` lemmas about `Int.signed`, negation, `Int.natAbs` and products with a
--| natural: signs and sizes, scaling by a natural, bounds on sums and
--| differences, and a remainder step. They need `arithmetic` and `algebra`, so
--| they aren't in `Int/Int.sw`, which `arithmetic` itself needs.

--| `Int.subNatNat (x + a) a` is the natural `x` as an integer.
theorem Int.subNatNatCancel ∀ (x a: Nat): Int.subNatNat (x + a) a = OfNat x :=
  rewrite (arithmetic: a - (x + a) = 0), (arithmetic: x + a - a = x)

--| A signed natural that is zero as an integer has zero magnitude.
theorem Int.signedZero ∀ (s: Bool) (x: Nat) (h: Int.signed s x = OfNat 0): x = 0 := match s, x with
  | False, x => Int.ofNatInjective x 0 h
  | True, Zero => byComputing

--| Every integer is zero or not zero.
theorem Int.zeroCases ∀ (x: Int): (x = OfNat 0) ∨ (x ≠ OfNat 0) := match x with
  | OfNat Zero => Inl byComputing
  | OfNat (Succ k) => Inr (h => Bool.falseNotTrue (Eq.cong (y => Nat.equal (Int.toNat y) 0) h))
  | NegSucc k => Inr (Int.negSuccNotOfNat k 0)

--| Two pairs are equal from their components' equalities.
theorem Int.pairEq ∀ (i j: Int) (x y: Bool) (e: i = j) (f: x = y): (i, x) = (j, y) := rewrite e, f

--| Negating the left factor negates the product.
theorem Int.negMul ∀ (q p: Nat): Int.mul (Int.neg (OfNat q)) (OfNat p) = Int.neg (OfNat (q * p)) := algebra

--| Negating the left factor negates the product, for any integer.
theorem Int.negIntMul ∀ (i: Int) (p: Nat): Int.mul (Int.neg i) (OfNat p) = Int.neg (Int.mul i (OfNat p)) := algebra

--| The sign of a signed natural survives taking its size.
theorem Int.signedNatAbs ∀ (s: Bool) (k: Nat): Int.signed s (Int.natAbs (Int.signed s k)) = Int.signed s k :=
  match s, k with
    | False, k => byComputing
    | True, Zero | Succ _ => byComputing

--| A positive natural, as an integer, is not zero.
theorem Int.posNonzero ∀ (n: Nat) (h: 0 < n): OfNat n ≠ OfNat 0 := match n with | Succ m => (e => cases)

--| A signed natural with positive magnitude is not zero.
theorem Int.signedNonzero ∀ (s: Bool) (n: Nat) (pn: 0 < n): Int.signed s n ≠ OfNat 0 := match s, n with
  | False | True, Succ _ => (e => cases)

--| The size of a signed natural is its magnitude.
theorem Int.natAbsSigned ∀ (s: Bool) (k: Nat): Int.natAbs (Int.signed s k) = k := match s, k with
  | False, k => byComputing
  | True, Zero | Succ _ => byComputing

--| Distributing multiplication over addition of integers.
theorem Int.addMulRight ∀ (f k: Int) (p: Nat):
    Int.add (Int.mul f (OfNat p)) (Int.mul k (OfNat p)) = Int.mul (Int.add f k) (OfNat p) :=
  algebra

--| `Int.signed` with the opposite sign is the negation: `signed s n` is
--| `-(signed (¬s) n)`.
theorem Int.signedFlip ∀ (s: Bool) (n: Nat): Int.signed s n = Int.neg (Int.signed (¬s) n) := match s with
  | False => algebra
  | True => byComputing

--| Signing with the opposite sign negates: `signed (¬s) m` is `-(signed s m)`.
theorem Int.signedNot ∀ (s: Bool) (m: Nat): Int.signed (¬s) m = Int.neg (Int.signed s m) := match s with
  | True => Int.signedFlip False m
  | False => Int.signedFlip True m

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

--| The integer `u - v` as `u - v` when `v ≤ u`.
theorem Int.subSignedLe ∀ (u v: Nat) (c: v ≤ u): Int.signed False (u - v) = Int.add (OfNat u) (Int.neg (OfNat v)) :=
  arithmetic

--| The integer `u - v` as `-(v - u)` when `u < v`.
theorem Int.subSignedGt ∀ (u v: Nat) (c: u < v): Int.signed True (v - u) = Int.add (OfNat u) (Int.neg (OfNat v)) :=
  arithmetic

--| Doubling `i = v` is the signed natural `2 * v`.
theorem Int.addSelfSigned ∀ (i: Int) (v: Nat) (h: i = OfNat v): Int.add i i = Int.signed False (v + v) := arithmetic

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

--| `Int.leq` and `Int.less` lemmas: transitivity and contradictions, moving a
--| comparison across equal values, bounds for `Int.signed` and negation, and
--| multiplying a comparison by a non-negative integer. They need `arithmetic`
--| and `algebra`, so they aren't in `Int/Int.sw`, which `arithmetic` itself
--| needs.

--| Transporting `Int.leq` across equal values.
theorem Int.leqVia ∀ (a b c d: Int) (ea: a = c) (eb: b = d) (h: Int.leq c d = True): Int.leq a b = True :=
  rewrite ea, eb then h

--| `Int.leq x x = True`: integer comparison is reflexive.
theorem Int.leqRefl ∀ (x: Int): Int.leq x x = True := match x with | OfNat n | NegSucc n => Nat.leRefl n

--| Transitivity of `Int.leq`.
theorem Int.leqTrans ∀ (a b c: Int) (x: Int.leq a b = True) (y: Int.leq b c = True): Int.leq a c = True := arithmetic

--| Transitivity of `Int.less` followed by `Int.leq`.
theorem Int.lessLeqTrans ∀ (a b c: Int) (x: Int.less a b = True) (y: Int.leq b c = True): Int.less a c = True :=
  arithmetic

--| `a ≤ b` and `b < a` cannot both hold on integers.
theorem Int.leqLessAbsurd ∀ (a b: Int) (x: Int.leq a b = True) (y: Int.less b a = True): Void := arithmetic

--| Strictly below is at most.
theorem Int.leqOfLess ∀ (a b: Int) (h: Int.less a b = True): Int.leq a b = True := arithmetic

--| A negative integer: not at least zero.
theorem Int.lessZeroOfNotNonneg ∀ (a: Int) (h: Int.leq (OfNat 0) a = False): Int.less a (OfNat 0) = True := arithmetic

--| Adding a positive natural to an integer moves it strictly up.
theorem Int.lessAddPos ∀ (k: Nat) (pk: 0 < k) (x: Int): Int.less x (Int.add x (OfNat k)) = True := match x with
  | OfNat n => (arithmetic: Nat.leq (Succ n) (n + k) = True)
  | NegSucc n =>
    match h: Succ n - k with
      | Zero => byComputing
      | Succ j => (arithmetic: Nat.leq (Succ j) n = True)

--| A positive integer has positive size.
theorem Int.natAbsPosOfPos ∀ (i: Int) (h: Int.less (OfNat 0) i = True): 0 < Int.natAbs i := match i with
  | OfNat n => arithmetic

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

--| Natural `≤` from integer `≤` of their non-negative representations.
theorem Int.natLeOfLeq ∀ (a b: Int) (ua ub: Nat)
    (k: Int.leq a b = True)
    (ea: a = OfNat ua)
    (eb: b = OfNat ub):
    ua ≤ ub :=
  arithmetic

--| Multiplying `Int.leq` on the right by a non-negative integer.
theorem Int.leqMulRight ∀ (a b c: Int)
    (h: Int.leq a b = True)
    (hc: Int.leq (OfNat 0) c = True):
    Int.leq (Int.mul a c) (Int.mul b c) = True :=
  let d: 0 ≤ (b - a) * c := Int.mulNonneg (b - a) c (arithmetic) hc
  let e: (b - a) * c = b * c - a * c := algebra
  arithmetic

--| Multiplying `Int.leq` on the left by a non-negative integer.
theorem Int.leqMulLeft ∀ (a b c: Int)
    (h: Int.leq a b = True)
    (hc: Int.leq (OfNat 0) c = True):
    Int.leq (Int.mul c a) (Int.mul c b) = True :=
  rewrite Int.mulComm c a, Int.mulComm c b then Int.leqMulRight a b c h hc

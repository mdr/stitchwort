--| `Int` lemmas about `Int.signed`, negation, `Int.natAbs` and products with a
--| natural: signs and sizes, scaling by a natural, and subtraction as a signed
--| natural. They need `arithmetic` and `algebra`, so they aren't in
--| `Int/Int.sw`, which `arithmetic` itself needs.

--| A signed natural that is zero as an integer has zero magnitude.
theorem Int.signedZero ∀ (s: Bool) (x: Nat) (h: Int.signed s x = OfNat 0): x = 0 := match s, x with
  | False, x => Int.ofNatInjective x 0 h
  | True, Zero => byComputing

--| Every integer is zero or not zero.
theorem Int.zeroCases ∀ (x: Int): (x = OfNat 0) ∨ (x ≠ OfNat 0) := match x with
  | OfNat Zero => Inl byComputing
  | OfNat (Succ k) => Inr (h => Bool.falseNotTrue (Eq.cong (y => Nat.equal (Int.toNat y) 0) h))
  | NegSucc k => Inr (Int.negSuccNotOfNat k 0)

--| Negating the left factor negates the product.
theorem Int.negMul ∀ (q p: Nat): Int.mul (Int.neg (OfNat q)) (OfNat p) = Int.neg (OfNat (q * p)) := algebra

--| Negating the left factor negates the product, for any integer.
theorem Int.negIntMul ∀ (i: Int) (p: Nat): Int.mul (Int.neg i) (OfNat p) = Int.neg (Int.mul i (OfNat p)) := algebra

--| The sign of a signed natural survives taking its size.
theorem Int.signedNatAbs ∀ (s: Bool) (k: Nat): Int.signed s (Int.natAbs (Int.signed s k)) = Int.signed s k :=
  match s, k with
    | False, k => byComputing
    | True, Zero | Succ _ => byComputing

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

--| The integer `u - v` as `u - v` when `v ≤ u`.
theorem Int.subSignedLe ∀ (u v: Nat) (c: v ≤ u): Int.signed False (u - v) = Int.add (OfNat u) (Int.neg (OfNat v)) :=
  arithmetic

--| The integer `u - v` as `-(v - u)` when `u < v`.
theorem Int.subSignedGt ∀ (u v: Nat) (c: u < v): Int.signed True (v - u) = Int.add (OfNat u) (Int.neg (OfNat v)) :=
  arithmetic

--| A nonzero integer times a positive natural is nonzero.
theorem Int.mulNonzero ∀ (n: Int) (p: Nat) (pp: 0 < p) (nz: n ≠ OfNat 0): Int.mul n (OfNat p) ≠ OfNat 0 := match n with
  | OfNat Zero => Void.impossible (nz byComputing)
  | OfNat (Succ k) =>
    let pos: 0 < Succ k * p := Nat.mulPos (Succ k) p byComputing pp
    rewrite (algebra: Int.mul (OfNat (Succ k)) (OfNat p) = OfNat (Succ k * p)) then (e => arithmetic)
  | NegSucc k =>
    let pos: 0 < Succ k * p := Nat.mulPos (Succ k) p byComputing pp
    rewrite (algebra: Int.mul (NegSucc k) (OfNat p) = Int.neg (OfNat (Succ k * p))) then (e => arithmetic)

--| A signed product, the sign moved out.
theorem Int.signedScaled ∀ (s: Bool) (r p: Nat): Int.signed s (r * p) = Int.mul (Int.signed s r) (OfNat p) :=
  match s with | False | True => algebra

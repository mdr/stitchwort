-- `algebra` at `Mod n` and at any type with a `CommutativeRing` instance:
-- `+`, `*`, `-`, prefix `-`, `Mod.zero`, `Mod.one`, `Mod.ofNat` of a `Nat`
-- side and `Mod.pow` with a number as exponent, read as the ring's
-- operations; the proof is `Std.Ring.prove` at the type's instance.

import Std (Mod, CommutativeRing)

-- The butterfly step of an FFT (AoC 2026 day 4).
theorem butterfly ∀ [n: Nat] (u v w x: Mod n): (u + v * w) * x = u * x + v * w * x := algebra

-- a³b − 2a²b² + ab³ = ab(a − b)², with powers and a numeral.
theorem cubic ∀ [n: Nat]
    (a b: Mod n):
    Mod.pow a 3 * b - Mod.ofNat 2 * Mod.pow a 2 * Mod.pow b 2 + a * Mod.pow b 3 = a * b * Mod.pow (a - b) 2 :=
  algebra

theorem negatives ∀ [n: Nat] (a b: Mod n): -(a - b) + Mod.zero = b + -a * Mod.one := algebra

theorem zeroAndOne ∀ [n: Nat] (a: Mod n): a * Mod.zero + Mod.one = Mod.ofNat 1 := algebra

-- `Mod.ofNat` of a `Nat` side is read through the cast.
theorem throughOfNat ∀ [n: Nat] (x y: Nat): (Mod.ofNat (x * y + 1): Mod n) = Mod.ofNat x * Mod.ofNat y + Mod.one :=
  algebra

-- With a hypothesis, times a coefficient of the ring.
theorem square ∀ [n: Nat] (a b c: Mod n) (h: a = b + c): a * a = b * b + Mod.ofNat 2 * b * c + c * c :=
  algebra [(a + b + c) * h]

-- In a literal modulus too.
theorem literal ∀ (x y: Mod 7): (x - y) * (x + y) = x * x - y * y := algebra

-- Generic code: any commutative ring.
theorem differenceOfSquares ∀ [auto ring: CommutativeRing c] (a b: c): (a + b) * (a - b) = a * a - b * b := algebra

theorem powers ∀ [auto ring: CommutativeRing c] (x: c):
    CommutativeRing.pow x 2 * CommutativeRing.pow x 3 = CommutativeRing.pow x 5 :=
  algebra

theorem genericHypothesis ∀ [auto ring: CommutativeRing c] (x y z: c) (h: x = y * z): x * x = y * y * (z * z) :=
  algebra [(x + y * z) * h]

-- `Int` keeps its own route, and its instance agrees.
theorem atInt ∀ (a b: Int): (a + b) * (a - b) = a * a - b * b := algebra

test "the instances compute" :=
  (CommutativeRing.pow (Mod.ofNat 3: Mod 10) 4 == Mod.ofNat 1) ∧ (CommutativeRing.pow (-2: Int) 3 == -8)

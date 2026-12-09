-- Numerals at any type with a `CommutativeRing` instance (D4002,
-- docs/proposals/rat-literals.md §3): where such a type is expected, `k` is
-- the instance's `ofNat k` and `-k` its negation. The ring's laws pin
-- `ofNat k` down as `1 + 1 + … + 1`, so a numeral can't mean anything but
-- that number.
import Std (Mod, CommutativeRing, Add, Sub, Neg, Mul)

-- At `Mod n`, a numeral is `Mod.ofNat k`.
def three: Mod 7 := 3

def step (x: Mod 7): Mod 7 := x * 2 + 1

def back (x: Mod 7): Mod 7 := x + -1

test "a numeral at Mod 7" := three == Mod.ofNat 3
test "in arithmetic" := step 3 == 0 ∧ back 0 == 6
test "a negative numeral" := (-2: Mod 7) == 5
test "a list" := ([1, 2, 6]: List (Mod 7)) == [Mod.ofNat 1, Mod.ofNat 2, Mod.ofNat 6]

-- `algebra` reads the numerals as the ring's numbers.
theorem square ∀ (x: Mod 7): (x + 1) * (x + 1) = x * x + 2 * x + 1 := algebra

-- Generic code over any ring writes numerals too, where it once wrote
-- `CommutativeRing.ofNat 2`.
def double [a: Type] [auto ring: CommutativeRing a] (x: a): a := 2 * x

test "double at Mod 7" := double (4: Mod 7) == 1

-- A program's own ring gets numerals from its instance: here the two-element
-- ring, where adding is exclusive or and multiplying is and.
type Bit = | O | I

def Bit.add: Bit → Bit → Bit
  | O, y => y
  | I, O => I
  | I, I => O

def Bit.mul: Bit → Bit → Bit
  | O, _ => O
  | I, y => y

def Bit.ofNat: Nat → Bit
  | Zero => O
  | Succ k => Bit.add (Bit.ofNat k) I

def Bit.pow (x: Bit): (k: Nat) → Bit
  | Zero => I
  | Succ k => Bit.mul x (Bit.pow x k)

theorem Bit.zeroAdd ∀ (x: Bit): Bit.add O x = x := cases
theorem Bit.addAssoc ∀ (x y z: Bit): Bit.add (Bit.add x y) z = Bit.add x (Bit.add y z) := cases
theorem Bit.addComm ∀ (x y: Bit): Bit.add x y = Bit.add y x := cases
theorem Bit.addSub ∀ (x y: Bit): Bit.add (Bit.add x y) y = x := cases
theorem Bit.addSelf ∀ (x: Bit): Bit.add x x = O := cases
theorem Bit.oneMul ∀ (x: Bit): Bit.mul I x = x := cases
theorem Bit.mulOne ∀ (x: Bit): Bit.mul x I = x := cases
theorem Bit.mulAssoc ∀ (x y z: Bit): Bit.mul (Bit.mul x y) z = Bit.mul x (Bit.mul y z) := cases
theorem Bit.mulComm ∀ (x y: Bit): Bit.mul x y = Bit.mul y x := cases
theorem Bit.mulAdd ∀ (x y z: Bit): Bit.mul x (Bit.add y z) = Bit.add (Bit.mul x y) (Bit.mul x z) := cases

instance Bit.instAdd: Add Bit :=
  { zero = O, add = Bit.add, zeroAdd = Bit.zeroAdd, assoc = Bit.addAssoc, comm = Bit.addComm }
instance Bit.instSub: Sub Bit := { add = Bit.instAdd, sub = Bit.add, addSub = Bit.addSub }
instance Bit.instNeg: Neg Bit := { sub = Bit.instSub, neg = x => x, addNeg = Bit.addSelf }
instance Bit.instMul: Mul Bit :=
  { one = I, mul = Bit.mul, oneMul = Bit.oneMul, mulOne = Bit.mulOne, assoc = Bit.mulAssoc }

instance Bit.instCommutativeRing: CommutativeRing Bit := {
  neg = Bit.instNeg,
  mul = Bit.instMul,
  mulComm = Bit.mulComm,
  mulAdd = Bit.mulAdd,
  ofNat = Bit.ofNat,
  ofNatZero = byComputing,
  ofNatSucc = k => byComputing,
  pow = Bit.pow,
  powZero = x => byComputing,
  powSucc = x k => byComputing
}

def flip (b: Bit): Bit := b + 1

test "numerals at Bit" := (3: Bit) == I ∧ (4: Bit) == O ∧ flip 1 == 0 ∧ (-1: Bit) == 1

-- `Nat` and `Int` keep their own numerals, the terms they always were
-- (and `Rat` its `Rat.ofNat k`, examples/accept/rat-literals.sw).
theorem natNumeral: (3: Nat) + 4 = 7 := byComputing
theorem intNumeral: (-3: Int) = NegSucc 2 := byComputing

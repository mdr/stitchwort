-- `algebra` at a commutative ring reads through the user's own functions: a
-- call that is none of the ring's operations is unfolded once, and read when
-- its body starts with one.
import Std (Mod, CommutativeRing)

def double (x: Mod n): Mod n := x + x

def square (x: Mod n): Mod n := Mod.pow x 2

theorem doubleIsTwice ∀ [n: Nat] (x: Mod n): double x = Mod.ofNat 2 * x := algebra

theorem squares ∀ [n: Nat] (a b: Mod n): square (a + b) = square a + double (a * b) + square b := algebra

def twice [auto ring: CommutativeRing c] (x: c): c := x + x

theorem twiceGeneric ∀ [auto ring: CommutativeRing c] (x y: c): twice x * y = twice (x * y) := algebra

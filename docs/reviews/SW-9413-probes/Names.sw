-- Names a newcomer tries, and what the message offers.
import Std (Eq, List, Nat, Option, Text)

def one (xs: List Nat): Option Nat := xs.at 0
def two (xs: List Nat): Option Nat := xs.get ? 0
def three (text: Text): Text := text.toSource
theorem four ∀ (x y: Nat) (same: x = y): y = x := same.symm
theorem five ∀ (x y z: Nat) (one: x = y) (two: y = z): x = z := one.trans two
theorem six ∀ (x y: Nat) (same: x = y): y = x := Eq.sym same
def seven (xs: List Nat): Nat := (xs.headOption).withDefault 0

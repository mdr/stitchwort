-- expect-error: E-TYPE-MISMATCH
-- A type found is shown with its index as written, where that computes to a
-- longer call of a function no program names (SW-9219). A number is shown as
-- what it computes to.
import Std (Float, Nat, Text)

type AtFloat: Float → Type = | Half: AtFloat 0.5

type AtNat: Nat → Type = | Two: AtNat 2

def floatSum (x: AtFloat (0.25 + 0.25)): Nat := x

def otherFloat (x: AtFloat (0.25 + 0.25)): AtFloat 0.75 := x

def natSum (x: AtNat (1 + 1)): Text := x

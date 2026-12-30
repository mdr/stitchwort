-- expect-error: E-TYPE-MISMATCH
-- A type is shown with its index as written, where that computes to a longer
-- call of a function no program names: the type found (SW-9219) and the one
-- expected (SW-9223). A number is shown as what it computes to.
import Std (Float, Nat, Text)

type AtFloat: Float → Type = | Half: AtFloat 0.5

type AtNat: Nat → Type = | Two: AtNat 2

def floatSum (x: AtFloat (0.25 + 0.25)): Nat := x

def otherFloat (x: AtFloat (0.25 + 0.25)): AtFloat 0.75 := x

def natSum (x: AtNat (1 + 1)): Text := x

def takesHalf (x: AtFloat (0.25 + 0.25)): Nat := 1

def takesTwo (x: AtNat (1 + 1)): Nat := 1

def numberGiven (n: Nat): Nat := takesHalf n

def otherGiven (x: AtFloat (0.5 + 0.25)): Nat := takesHalf x

def inLet (n: Nat): Nat :=
  let half: AtFloat (0.25 + 0.25) := n
  1

def numberForTwo (n: Nat): Nat := takesTwo n

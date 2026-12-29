-- expect-error: E-ARITHMETIC
-- A mistake inside the condition of an `if h: P` is told as it is, not as that the condition performs operations, which nothing in it does (SW-8947).
import Std (List, Nat, Text)

ability Ask where
  ask: () → {Ask} Nat

def below (n: Nat) (small: n < 5): Nat := n

def inLambda (n: Nat) (xs: List Nat): Nat :=
  if h: n == 3 && (xs.map (x => below n arithmetic)).length == 2 then 1 else 2

def wrongType (xs: List Nat): Nat := if h: (xs.map (x => x + "a")).length == 2 then 1 else 2

-- This one does perform.
def performs (xs: List Nat): {Ask} Nat := if h: (xs.map (x => Ask.ask () + x)).length == 2 then 1 else 2

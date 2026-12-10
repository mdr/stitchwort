-- None of these is a written `List.range a b`: a range already written as
-- one, a call of `List.range` with one argument, a
-- membership test on the call (`x in List.range a b` tests the list, which
-- `x in a ..< b` does not), a user's own `List.range` in another namespace,
-- and a declaration that allows the lint.
import Std (List, Nat, Bool)

def written (n: Nat): List Nat := 0 ..< n

def through (n: Nat): List Nat := 1 ..= n

def partly (n: Nat): List (List Nat) := [1, 2].map (List.range 0)

def otherMember (x n: Nat): Bool := x in List.rangeFrom n 0

def member (x n: Nat): Bool := x in List.range 0 n

def Mine.range (a b: Nat): Nat := a + b

def own (n: Nat): Nat := Mine.range 0 n

@[allow "range"]
def allowed (n: Nat): List Nat := List.range 0 n

-- `List.rangeFrom` in a theorem's statement or proof, or in a definition that
-- is a statement, stays: a range would change the statement's term.
theorem rangeFromTwo: List.rangeFrom 2 0 = [0, 1] := byComputing

def FromZero (n: Nat): Prop := List.rangeFrom n 0 = List.rangeFrom n 0

-- `union` where `∪` is not the same term or is already written: a `Map`'s (it
-- has no `∪`), a user's own `union`, the operator itself, and a declaration
-- that allows the lint.
import Std (Nat, Set, Map)

def maps (a b: Map Nat Nat): Map Nat Nat := a.union b

def mapsCall (a b: Map Nat Nat): Map Nat Nat := Map.union a b

def Mine.union (a b: Nat): Nat := a + b

def own (a b: Nat): Nat := Mine.union a b

def written (a b: Set Nat): Set Nat := a ∪ b

@[allow "set-operator"]
def allowed (a b: Set Nat): Set Nat := a.union b

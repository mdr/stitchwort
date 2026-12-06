-- expect-warning: L-SET-OPERATOR
-- `a.union b` and `Set.union a b` on sets, written where a `Set` is expected,
-- are `a ∪ b`, and `a.intersect b` and `Set.intersect a b` are `a ∩ b`: the
-- lint `set-operator` (a hint) says so, and its fix writes the operator, as
-- the same term.
import Std (Nat, Set)

def joined (a b: Set Nat): Set Nat := a.union b

def joinedCall (a b: Set Nat): Set Nat := Set.union a b

def common (a b: Set Nat): Set Nat := a.intersect b

def commonCall (a b: Set Nat): Set Nat := Set.intersect a b

def argument (a b: Set Nat): Nat := Set.size (a.union b)

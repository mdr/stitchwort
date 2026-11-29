-- expect-warning: L-MEMBERSHIP-LIST
-- A `Bool` test `xs.contains x` on a list is `x ∈ xs`: the lint
-- `membership-list` (a hint) says so. That is the same value but not the same
-- term, since `x ∈ xs` as a `Bool` is decided by `List.decMem`, whose test is
-- `xs.contains x`, so its fix is convertible, not same term.
import Std (List, Nat, Bool)

def seen (x: Nat) (xs: List Nat): Bool := xs.contains x

def fresh (x: Nat) (xs: List Nat): Bool := !xs.contains x

def branch (x: Nat) (xs: List Nat): Nat := if xs.contains x then 1 else 0

def keep (allowed xs: List Nat): List Nat := xs.filter (x => allowed.contains x)

def called (x: Nat) (xs: List Nat): Bool := List.contains xs x

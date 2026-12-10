-- None of these has a pair of brackets too many: a tuple pattern with its own
-- brackets only, a pattern written with its type (`((a, b): T)`, whose
-- brackets hold the type), a pattern in a `let` or a match arm, and a name
-- in brackets.
import Std (List, Nat, Pair)

def written (pairs: List (Pair Nat Nat)): List Nat := pairs.map ((a, b) => a + b)

def typed (pairs: List (Pair Nat Nat)): List Nat := pairs.map (((a, b): Pair Nat Nat) => a + b)

def bound (p: Pair Nat Nat): Nat :=
  let (a, b) := p
  a + b

def arm (p: Pair Nat Nat): Nat := match p with | (a, b) => a + b

def named (xs: List Nat): List Nat := xs.map ((x) => x + 1)

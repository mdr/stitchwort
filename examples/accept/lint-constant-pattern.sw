-- expect-warning: L-CONSTANT-PATTERN
-- A lowercase name in a pattern binds a new variable, also where a constant
-- has that name: the arm takes any value. The lint `constant-pattern` (a
-- hint) says so, and shows the comparison to write.
import Std (Bool, List, Nat, Option)

def limit: Nat := 100

def used (n: Option Nat): Nat := match n with
  | Some limit => limit + 1
  | None => 0

-- One hint, not `unused-pattern`'s too, whose fix would write `_`.
def unused (n: Option Nat): Bool := match n with
  | Some limit => True
  | None => False

def arm: Option Nat → Nat
  | Some limit => limit
  | None => 0

def clause (ns: List (Option Nat)): List Bool := ns.map (matches | Some limit => limit > 3)

def inPair (p: (Nat, Option Nat)): Nat := match p with
  | (m, Some limit) => m + limit
  | (m, None) => m

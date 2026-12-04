-- A repeat with a condition of the user's own: the equation is decided
-- first, so the condition may assume it, `(a, a) if 0 < a` being
-- `(a, b) if a = b && 0 < a`. Clause lambdas and a comprehension's `some`
-- generator are arms too, so a repeat compares there as well
-- (docs/proposals/equality-patterns.md §2.1, §2.8).
import Std (Bool, List, Nat, Option)

def positivePair: (Nat, Nat) → Bool
  | (a, a) if 0 < a => True
  | _ => False

@[allow "guard-repeat"]
def positivePairByHand: (Nat, Nat) → Bool
  | (a, b) if a = b && 0 < a => True
  | _ => False

theorem sameTerm: positivePair = positivePairByHand := byComputing

test "equal and positive" := positivePair (3, 3)

test "equal, not positive" := !positivePair (0, 0)

test "positive, not equal" := !positivePair (3, 4)

def doubles (pairs: List (Nat, Nat)): List Nat := pairs.filterMap (match some | (a, a) => a)

test "a clause lambda keeps the equal pairs" := doubles [(1, 1), (2, 3), (4, 4)] == [1, 4]

def doublesFor (pairs: List (Nat, Nat)): List Nat := [for some (a, a) in pairs => a]

test "a `some` generator keeps the equal pairs" := doublesFor [(1, 1), (2, 3), (4, 4)] == [1, 4]

def hasDouble (pairs: List (Nat, Nat)): Bool := pairs.any (matches | (a, a))

test "matches with a repeat" := hasDouble [(1, 2), (5, 5)] && !hasDouble [(1, 2)]

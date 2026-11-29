-- expect-warning: W-MATCH-TOTAL
-- `some` on a pattern that matches every element leaves none out: the
-- warning says to leave it out.
import Std (List, Nat, Pair)

def firsts (pairs: List (Pair Nat Nat)): List Nat := [for some (a, _) in pairs => a]

def sums (pairs: List (Pair Nat Nat)): List Nat := [for some (a, b) in pairs, c in [a, b] => c]

test "firsts" := firsts [(1, 2), (3, 4)] == [1, 3]
test "sums" := sums [(1, 2)] == [1, 2]

-- expect-warning: W-MATCH-NOT-FOUND
-- `isBig` and `isLarge` have the same arms, so `byComputing` and `rewrite`
-- take them as equal. A `match` looks in what the goal computes to for its
-- expression's own term, so it doesn't find `xs.find isBig` inside
-- `firstBig` when it is given `xs.find isLarge` (SW-5216).
import Std (List, Nat, Option)

def isBig: Option Nat → Bool
  | None => False
  | Some n => n > 3

def isLarge: Option Nat → Bool
  | None => False
  | Some n => n > 3

def firstBig (xs: List (Option Nat)): Option (Option Nat) := xs.find isBig

theorem same ∀ (xs: List (Option Nat)): xs.find isBig = xs.find isLarge := byComputing

theorem rewritten ∀ (xs: List (Option Nat)) (none: xs.find isLarge = None): firstBig xs = None := rewrite none

theorem matched ∀ (xs: List (Option Nat)): firstBig xs = firstBig xs := match c: xs.find isLarge with
  | Some x => byComputing
  | None => byComputing

-- Where the goal has the call as written, its own function's calls are
-- compared up to computation, and it is found.
theorem written ∀ (xs: List (Option Nat)): xs.find isBig = xs.find isBig := match c: xs.find isLarge with
  | Some x => byComputing
  | None => byComputing

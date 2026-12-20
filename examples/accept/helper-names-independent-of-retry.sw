-- The lifted helpers of a body are numbered the same whether or not the body
-- is elaborated a second time. `withRetry` has a local definition passed to
-- a function in a `match lightest: …`, which fails the first attempt, so the
-- helpers are admitted between attempts; `noRetry` is the same body without
-- it. A closed computation through sealed definitions (`byComputing` on an
-- equation of `Bag`s) comes first and the two `match`es after it, so the
-- numbering has to count it whether it is admitted early or at the end:
-- both give it `%match1` and the `match`es `%match2` and `%match3`. The
-- hash snapshot holds the names.

import Std (Bag, List, Nat, Option)

def keep (n: Nat) (h: [7].toBag.take 7 = (Bag.empty: Bag Nat)): Nat := n

def withRetry (xs: List Nat) (b: Bool): Nat :=
  def weight (x: Nat): Nat := 1
  keep 3 byComputing
    + (match b with
      | True => 1
      | False => 0)
    + (match lightest: xs.minBy weight with
      | None => 0
      | Some c => c)

theorem withRetryRuns: withRetry [4, 5] True = 8 := byComputing

def noRetry (xs: List Nat) (b: Bool): Nat :=
  keep 3 byComputing
    + (match b with
      | True => 1
      | False => 0)
    + (match lightest: xs.minBy (x => 1) with
      | None => 0
      | Some c => c)

theorem noRetryRuns: noRetry [4, 5] True = 8 := byComputing

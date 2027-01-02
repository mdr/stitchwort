-- One wrong lemma about `half`, which `count`'s ending relies on: the test still runs, but 50 times slower or more.
-- Make the lemma right (`≤`) and it takes no time.
import Std (List, Nat)

def half (n: Nat): Nat := n / 2

theorem halfSmaller ∀ (n: Nat): half (n + 1) < n + 1 - 1 := arithmetic

def count (n found: Nat): Nat
    decreasing n
:=
  match n with
    | 0 => found
    | Succ m => count (half (m + 1)) (found + 1) [decreasing := arithmetic [halfSmaller m]]

def work (rounds: Nat): Nat := (0 ..< rounds).foldLeft 0 (sum n => sum + count n 0)

test "counts" := work 200000 == 3337857

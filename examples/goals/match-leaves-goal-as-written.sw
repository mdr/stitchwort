-- The goal shows `numbered items` and computes to what is in its second part, so
-- the `match` replaces nothing. That is said beside the goal of an arm still to
-- be written, which shows it, with the `rewrite` that replaces it (SW-9356).
import Std (List, Nat)

def numbered (items: List Nat): (List Nat, List Nat) := (items, items.map (item => item + 1))

theorem kept ∀ (items: List Nat): (numbered items).snd.length = items.length := match both: numbered items with
  | (first, second) => ?

-- With the `rewrite` nothing is said.
theorem replaced ∀ (items: List Nat): (numbered items).snd.length = items.length := match both: numbered items with
  | (first, second) => rewrite both then ?

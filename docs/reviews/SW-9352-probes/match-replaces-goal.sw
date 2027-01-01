-- A neighbour: the same with a function that is stuck on its argument, where
-- the goal is replaced.
import Std (List, Nat)
def numbered: List Nat → (List Nat, List Nat)
  | [] => ([], [])
  | [x, ..xs] => ([x, ..xs], xs.map (x => x + 1))
theorem kept ∀ (xs: List Nat): (numbered xs).snd.length = xs.length := match both: numbered xs with | (first, more) => ?

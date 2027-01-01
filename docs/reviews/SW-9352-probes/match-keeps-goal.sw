-- `match both: numbered xs` leaves `(numbered xs).snd` in the goal as it is,
-- and with a `?` in the arm nothing says so.
import Std (List, Nat)
def numbered (xs: List Nat): (List Nat, List Nat) := (xs, xs.map (x => x + 1))
theorem kept ∀ (xs: List Nat): (numbered xs).snd.length = xs.length := match both: numbered xs with | (first, more) => ?

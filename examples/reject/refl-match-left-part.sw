-- `numbered items` is a pair, and the goal computes to what is in its second
-- part, where the `match` finds no pair to replace. `byComputing` in the arm then
-- says that the goal as written still has it, and that the equation is what
-- replaces it (SW-9356).
-- expect-error: E-REFL
import Std (List, Nat)

def numbered (items: List Nat): (List Nat, List Nat) := (items, items.map (item => item + 1))

def more (items: List Nat): List Nat := (numbered items).snd

theorem kept ∀ (items seen: List Nat) (is: more items = seen): (numbered items).snd = seen :=
  match both: numbered items with | (first, second) => rewrite both at is then byComputing

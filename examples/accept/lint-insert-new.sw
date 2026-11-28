-- expect-warning: L-INSERT-NEW
-- A lookup in a `Set` followed, in the other branch, by an insert of the
-- same key is `Set.insertNew`: one lookup, and `None` where the key was
-- there. The lint `insert-new` is a hint, and its fix is proved equal by
-- `Set.insertNewNone` and `Set.insertNewSome`, so `stitchwort lint --fix`
-- only applies it when asked (`--fix=insert-new`).
import Std (List, Nat, Set)

def distinctLoop (seen: Set Nat) (found: List Nat): List Nat -> List Nat
  | [] => found.reverse
  | [x, ..xs] =>
    if Set.contains seen x then distinctLoop seen found xs else distinctLoop (Set.insert seen x) [x, ..found] xs

def distinctDotted (seen: Set Nat) (found: List Nat): List Nat -> List Nat
  | [] => found.reverse
  | [x, ..xs] =>
    if seen.contains x then distinctDotted seen found xs else distinctDotted (seen.insert x) [x, ..found] xs

-- The instance `Map.fromList` needs is still to be found, and its key type is
-- still unknown, when the type of the `match` is compared with `Nat`: that
-- comparison waits. The instance is wanted under the `if`'s proof, which the
-- place of the comparison doesn't have (SW-8699: wording the comparison's
-- error, in case it stayed stuck, panicked).
import Std (Map, Nat)

def orLookUp (n: Nat): Nat :=
  (if n > 2 then n else (Map.fromList [(1, n)]).getOr 1 n) |> ((z: Nat) => match (z, 2) with | (a, b) => a)

test "the number itself" := orLookUp 7 == 7
test "looked up" := orLookUp 2 == 2

-- Deriving `==` for a type with an `[auto ordV: Ord v]` parameter whose
-- constructors hold a `Set v` and a `List (Map v d)`.
import Std (Set, Map)

type Completeness (v d r: Type) [auto ordV: Ord v] =
  | Complete (result: r)
  | Unbounded (variables: Set v) (found: List (Map v d))

test "complete" := (Complete 2: Completeness Nat Nat Nat) == Complete 2
test "other" := (Complete 2: Completeness Nat Nat Nat) != Complete 3
test "ordered" := (Complete 2: Completeness Nat Nat Nat) < Complete 3

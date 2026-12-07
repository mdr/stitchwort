-- Deriving `==` for a type with an `[auto ordV: Ord v]` parameter whose
-- constructors hold a `Set v` and a `List (Map v d)`.
import Std (Set, Map)

type Completeness (v d r: Type) [auto ordV: Ord v] =
  | Complete (result: r)
  | Unbounded (variables: Set v) (found: List (Map v d))

test "complete" := (Complete 2: Completeness Nat Nat Nat) == Complete 2
test "other" := (Complete 2: Completeness Nat Nat Nat) != Complete 3
test "ordered" := (Complete 2: Completeness Nat Nat Nat) < Complete 3

-- A constructor field of type `v` itself takes its `DecEq` from `ordV`.
type Inference (v d: Type) [auto ordV: Ord v] =
  | Deduced (known: Map v d)
  | Conflict (variable: v) (constraint: Nat)

test "deduced" := (Deduced Map.empty: Inference Nat Nat) == Deduced Map.empty
test "conflict" := (Conflict 1 2: Inference Nat Nat) == Conflict 1 2
test "conflict differs" := (Conflict 1 2: Inference Nat Nat) != Conflict 3 2
test "conflict ordered" := (Conflict 1 2: Inference Nat Nat) < Conflict 3 2

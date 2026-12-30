-- expect-error: E-UNKNOWN-FIELD
-- `List.dedup` is now `List.dedupAdjacent` (it drops only a repeat straight
-- after its copy), and `List.unique` drops every repeat. The old name says
-- which of the two it may have meant. Each line is one error.
import Std (List, NonEmptyList)

def a: List Nat := List.dedup [1, 1, 2, 1]
def b: List Nat := [1, 1, 2, 1].dedup
def c: List Nat := List.dedupAfter 1 [1, 2]
def d: NonEmptyList Nat := NonEmptyList.dedup (NonEmptyList.singleton 1)

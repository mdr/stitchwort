-- `at` can be a variable, but inside `rewrite` it is the keyword.
import Std (Map, Nat, Option, Text)

theorem kept ∀ (m: Map Text Nat) (at name: Text) (same: name = at): (m.insert at 1).get name = Some 1 :=
  rewrite same, Map.getInsert m at 1

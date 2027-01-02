-- `at` is a variable here, and the last rule's argument, but it is read as the
-- keyword, with `1` as what to rewrite: the first rule finds nothing in that
-- (SW-9399). Written `(Map.getInsert m at 1)`, it checks.
-- expect-error: E-REWRITE-NOTHING
import Std (Map, Nat, Option, Text)

theorem kept ∀ (m: Map Text Nat) (at name: Text) (same: name = at): (m.insert at 1).get name = Some 1 :=
  rewrite same, Map.getInsert m at 1

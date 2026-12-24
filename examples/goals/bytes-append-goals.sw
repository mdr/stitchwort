-- A goal prints the library's `Bytes.append a b` as `a ++ b`, as it does for
-- lists and texts, whichever way the source wrote it, with the same
-- brackets (`++` groups to the right). A partial application and the bare
-- name stay as they are.
import Std (Bytes)

theorem emptyRight ∀ (x: Bytes): x ++ Bytes.empty = x := ?

theorem byName ∀ (x y: Bytes): Bytes.append x y = y := ?

theorem nestedLeft ∀ (x y z: Bytes): (x ++ y) ++ z = x ++ (y ++ z) := ?

theorem lengths ∀ (x y: Bytes): (x ++ y).length = x.length + y.length := ?

theorem lists ∀ (x y: Bytes): (x ++ y).toList = x.toList ++ y.toList := ?

theorem partial ∀ (x: Bytes): Bytes.append x = Bytes.append x := ?

theorem bare: Bytes.append = Bytes.append := ?

theorem mapped ∀ (x: Bytes) (ys: List Bytes): ys.map (Bytes.append x) = ys.map (y => x ++ y) := ?

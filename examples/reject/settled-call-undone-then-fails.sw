-- expect-error: E-TYPE-MISMATCH
-- A lemma applied to the wrong arguments. The call's type argument was
-- taken from the expected type inside an attempt that was then undone,
-- and printing the failed call's note read a metavariable that attempt
-- had made (it panicked: index out of bounds, SW-5202).
import Std (List)

theorem pairInSorted ∀ (xs: List (Nat, Nat)) (a b: Nat):
    (a, b) ∈ xs.sortOn (x => x.fst) :=
  List.memPairsCons
    xs
    (xs.sortOn (x => x.fst))
    (List.permSym _ _ (List.sortOnPerm xs (x => x.fst)))
    (a, b)
    sorry

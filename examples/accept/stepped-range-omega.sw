-- arithmetic and auto read membership in a stepped range as its two bounds.
-- The step's own condition isn't read (use List.memStepRange for it), and a
-- membership in a stepped range isn't proved from bounds.
import Std (List, Nat, Array)

theorem lower ∀ (x a b p: Nat) (h: x ∈ List.stepRange a b p): a ≤ x := arithmetic
theorem upper ∀ (x a b p: Nat) (h: x ∈ List.stepRange a b p): x < b := arithmetic

-- Together with other facts.
theorem sum ∀ (x y n p: Nat) (h: x ∈ List.stepRange 0 n p) (k: y ∈ List.stepRange 0 n p): x + y + 2 ≤ 2 * n :=
  arithmetic

-- auto finds what a call needs from the stepped range in scope.
def below (x n: Nat) [auto small: x < n]: Nat := n - x
def belowStep (x n p: Nat) [auto m: x ∈ List.stepRange 0 n p]: Nat := below x n
def pickStepped (array: Array Nat) (step: Nat): List Nat :=
  List.stepRange 0 array.size step |> .attach |> .map (({ value = i, isIn }) => array.getLt i)

test "auto in calls" := belowStep 4 10 2 == 6
test "the picks" := pickStepped [5, 6, 7, 8, 9, 10].toArray 2 == [5, 7, 9]

-- A local method has an outside name, like any local definition: the
-- owner's name, then the method's written in full (`total.Shape.score`),
-- as a proof outside the owner needs it (SW-6886).

import Std (Nat, List)

type Shape = { name: Nat, ends: List Nat }

def total (k: Nat) (shape: Shape): Nat :=
  def Shape.score (s: Shape): Nat := k + s.name
  shape.score

-- Captures come first, then the receiver.
theorem scoreName ∀ (k: Nat) (shape: Shape): total.Shape.score k shape = k + shape.name := byComputing

theorem totalScore ∀ (k: Nat) (shape: Shape): total k shape = total.Shape.score k shape := byComputing

-- A plain local definition of the same short name is a different name.
def both (k: Nat): Nat :=
  def Shape.size (s: Shape): Nat := k + s.name
  def size (n: Nat): Nat := n + 1
  size k

theorem bothSize ∀ (k: Nat): both.size k = k + 1 := byComputing

test "scoreName" := total.Shape.score 1 { name = 2, ends = [] } == 3

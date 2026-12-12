--| Facts about shapes and directions alone: which directions a shape connects, its two ends, and
--| the shape joining two directions. Nothing here mentions a map of shapes or a walk.

namespace Aoc.Year2026.Day09.Proofs.Shapes
import Aoc.Year2026.Day09 (..)
import Aoc.Year2026.Day09.Spec (Connects)
import Aoc.Common (Direction, Position)
import Aoc.Common.Proofs (stepAdjacent)
import Std (Bool, Option, Void)

theorem oppositeDiffers ∀ (direction: Direction): direction.opposite ≠ direction := cases direction

theorem connectsMeans ∀ (shape: Shape) (direction: Direction):
    shape.connects direction = True ↔ Connects shape direction :=
  cases

theorem otherEndSome ∀ (shape: Shape) (arrivedFrom onward: Direction):
    shape.otherEnd arrivedFrom = Some onward
      ↔ Connects shape arrivedFrom ∧ Connects shape onward ∧ arrivedFrom ≠ onward :=
  cases

theorem otherEndOfConnects ∀ (shape: Shape) (arrivedFrom: Direction)
    (connects: Connects shape arrivedFrom)
    (none: shape.otherEnd arrivedFrom = None):
    Void :=
  cases shape then match connects with | Inl same | Inr same => rewrite same at none then cases

--| A shape connects towards exactly two directions: any two different ones it connects are all.
theorem twoEnds ∀ (shape: Shape) (one other direction: Direction)
    (connectsOne: Connects shape one)
    (connectsOther: Connects shape other)
    (different: one ≠ other)
    (connects: Connects shape direction):
    direction = one ∨ direction = other :=
  cases shape then cases

theorem stepNotSelf ∀ (position: Position) (direction: Direction)
    (stepped: position.step direction = Some position):
    Void :=
  let near := stepAdjacent position direction position stepped
  match near with
    | Inl (_, Inl wider) | Inl (_, Inr wider) | Inr (_, Inl wider) | Inr (_, Inr wider) => arithmetic [wider.read]

--| A shape's first end is where the walk from it starts.
theorem endsOneConnects ∀ (shape: Shape): Connects shape shape.ends.one := cases

theorem joiningConnects ∀ (from to: Direction) (shape: Shape)
    (joined: Shape.joining from to = Some shape):
    Connects shape from ∧ Connects shape to :=
  cases

--| For two different directions, the one shape that connects both.
theorem joiningMeans ∀ (from to: Direction) (shape: Shape)
    (different: from ≠ to):
    Shape.joining from to = Some shape ↔ Connects shape from ∧ Connects shape to :=
  cases

theorem connectsEnds ∀ (shape: Shape) (direction: Direction):
    Connects shape direction ↔ direction = shape.ends.one ∨ direction = shape.ends.other :=
  cases

theorem connectsMemEnds ∀ (shape: Shape) (direction: Direction)
    (connects: Connects shape direction):
    direction ∈ shape.ends.toList :=
  cases shape then match connects with
    | Inl same => rewrite same then Inl byComputing
    | Inr same => rewrite same then Inr (Inl byComputing)

theorem otherEndFlip ∀ (shape: Shape) (one other: Direction)
    (ends: shape.otherEnd one = Some other):
    shape.otherEnd other = Some one :=
  let (connectsOne, connectsOther, different) := (otherEndSome shape one other).forward ends
  (otherEndSome shape other one).backward (connectsOther, connectsOne, same => different same.flipped)

theorem otherEndOfOne ∀ (shape: Shape): shape.otherEnd shape.ends.one = Some shape.ends.other := cases

theorem otherEndOfOther ∀ (shape: Shape): shape.otherEnd shape.ends.other = Some shape.ends.one := cases

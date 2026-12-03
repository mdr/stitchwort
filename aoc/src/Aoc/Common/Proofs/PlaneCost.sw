--| What the plane's arithmetic costs (Plane.sw): adding, subtracting and
--| turning coordinates each take a constant number of calls, in every
--| frame, and so does comparing two of them, which is what a `Set` or `Map`
--| keyed by coordinates pays at each node of a lookup.

namespace Aoc.Common.Proofs
import Aoc.Common (Coords, Frame)
import Std (Int, Nat)

theorem coordsMinusTimeAtMost ∀ (coords other: Coords f): Coords.minus.time coords other ≤ 23 :=
  arithmetic [
    Int.negTimeIs other.x,
    Int.negTimeIs other.y,
    Int.addTimeAtMost coords.x (-other.x),
    Int.addTimeAtMost coords.y (-other.y)
  ]

theorem coordsPlusTimeAtMost ∀ (coords other: Coords f): Coords.plus.time coords other ≤ 19 :=
  arithmetic [Int.addTimeAtMost coords.x other.x, Int.addTimeAtMost coords.y other.y]

--| Asking a frame which way `y` grows is one call, whatever the frame.
theorem frameUpTimeIs ∀ (frame: Frame f): Frame.up.time [frame := frame] = 1 := match frame with
  | { up, unit } => byComputing

theorem coordsTurnRightTimeAtMost ∀ [auto frame: Frame f] (coords: Coords f): Coords.turnRight.time coords ≤ 38 :=
  arithmetic [
    frameUpTimeIs frame,
    Int.mulTimeAtMost frame.up coords.y,
    Int.mulTimeAtMost frame.up coords.x,
    Int.negTimeIs (frame.up * coords.x),
    Int.addTimeAtMost 0 (-(frame.up * coords.x))
  ]

--| What comparing two coordinates costs: the derived order compares `x`,
--| then `y`. Source can't name the derived comparison's time, so this has
--| the same body, and the two agree by computing (docs/syntax.md, "Declared
--| times"). It is the comparison cost to give `Set.contains.time`,
--| `Set.fromList.time` and the like for a set or map keyed by coordinates.
def coordsCompareCost (coords other: Coords f): Nat :=
  Int.compare.time coords.x other.x
    + Int.compare.time coords.y other.y
    + Std.Ordering.andThen.time (coords.x.compare other.x) (coords.y.compare other.y)
    + 2

--| `coordsCompareCost` is the cost of the derived comparison itself, in
--| every frame: what `Ord.compare.cost` names.
theorem coordsCompareCostIs ∀ (coords other: Coords f):
    Ord.compare.cost coords other = coordsCompareCost coords other :=
  byComputing

theorem coordsCompareCostAtMost ∀ (coords other: Coords f): coordsCompareCost coords other ≤ 11 :=
  arithmetic [
    Int.compareTimeAtMost coords.x other.x,
    Int.compareTimeAtMost coords.y other.y,
    Std.Ordering.andThenTimeIs (coords.x.compare other.x) (coords.y.compare other.y)
  ]

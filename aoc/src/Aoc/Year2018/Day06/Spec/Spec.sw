--| Day 6 as the puzzle states it, over the whole plane: each location
--| belongs to the coordinate it is closest to by Manhattan distance, if
--| only one is closest (`Owns`); a coordinate's area is finite with so many
--| locations (`AreaOf`) or infinite (`InfiniteArea`); part 1 asks for the
--| size of the largest finite area (`LargestFiniteArea`), and part 2 for
--| the size of the region of locations whose total distance to all the
--| coordinates is under a limit (`RegionSize`).
--|
--| Two coordinates at the same place tie at every location, so neither
--| owns anything, and each has a finite area of 0 locations. The puzzle
--| doesn't say whether that can happen; the spec allows it.
--|
--| The proofs (Proofs/) show that `solvePart1`'s answer is the largest
--| finite area, that it gives none exactly when every area is infinite or
--| empty, and that `solvePart2`'s answer, when it doesn't fail, is the size
--| of the region, failing exactly when its check of the box's edge does.

namespace Aoc.Year2018.Day06.Spec
import Aoc.Year2018.Day06 (..)
import Std (List, Nat)

--| `location` is in `coordinate`'s area: "closest to only one of the
--| coordinates", that one. `coordinate` is one of the coordinates, listed
--| once, and every coordinate at another place is farther from `location`.
def Owns (coordinates: List Location) (coordinate location: Location): Prop :=
  coordinates.count (== coordinate) = 1
    ∧ ∀ (other: Location) => other ∈ coordinates
      → other ≠ coordinate
      → coordinate.distance location < other.distance location

--| `coordinate`'s area is finite, with `size` locations: they can be
--| listed, each once.
def AreaOf (coordinates: List Location) (coordinate: Location) (size: Nat): Prop :=
  ∃ (area: List Location) => area.Distinct
    ∧ (∀ (location: Location) => location ∈ area ↔ Owns coordinates coordinate location)
    ∧ area.length = size

--| `coordinate`'s area is infinite: no list of locations holds all of it.
def InfiniteArea (coordinates: List Location) (coordinate: Location): Prop :=
  ∀ (locations: List Location) => ∃ (location: Location) => Owns coordinates coordinate location ∧ location ∉ locations

--| Part 1: `size` is "the size of the largest area that isn't infinite":
--| some coordinate's area is finite with `size` locations, and every finite
--| area has at most that many.
def LargestFiniteArea (coordinates: List Location) (size: Nat): Prop :=
  (∃ (coordinate: Location) => coordinate ∈ coordinates ∧ AreaOf coordinates coordinate size)
    ∧ ∀ (coordinate: Location) (other: Nat) => coordinate ∈ coordinates
      → AreaOf coordinates coordinate other
      → other ≤ size

--| "The total distance to all given coordinates": the sum of the Manhattan
--| distances from `location` to each.
def totalDistanceTo (coordinates: List Location) (location: Location): Nat := (coordinates.map (.distance location)).sum

--| Part 2: the region of locations whose total distance is under `limit` has
--| `size` locations: they can be listed, each once.
def RegionSize (coordinates: List Location) (limit size: Nat): Prop :=
  ∃ (region: List Location) => region.Distinct
    ∧ (∀ (location: Location) => location ∈ region ↔ totalDistanceTo coordinates location < limit)
    ∧ region.length = size

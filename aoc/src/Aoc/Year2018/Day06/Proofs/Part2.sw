--| Part 2 is correct: when `solvePart2` doesn't fail, its answer is the size
--| of the region (`part2Correct`), and it fails exactly when some location
--| on the box's edge has a total distance that, with one step's worth more,
--| is still under the limit (`part2Fails`).
--|
--| A location outside the box is some steps out from the edge location it
--| clamps to, and its total is that location's plus the number of
--| coordinates for each step (`totalShift`). So when the check passes, no
--| location outside the box is in the region (`regionInBox`), and counting
--| the box's locations counts the whole region.

namespace Aoc.Year2018.Day06.Proofs
import Aoc.Common (..)
import Aoc.Common.Proofs (
  boxAroundContains,
  boxLocationsDistinct,
  boxMemEdge,
  boxMemLocations,
  boxClampOnEdge,
  boxClampThrough,
  distanceSymm
)
import Aoc.Year2018.Day06 (..)
import Aoc.Year2018.Day06.Spec (..)
import Std (Bool, Eq, Fail, List, Nat, NonEmptyList, Result, Text, Void)

--| A location `extra` farther from every coordinate than another has a
--| total that many times the number of coordinates larger.
theorem totalShift ∀ (coordinates: List Location) (far near: Location) (extra: Nat)
    (shift: ∀ (c: Location) => c ∈ coordinates → c.distance far = c.distance near + extra):
    totalDistanceTo coordinates far = totalDistanceTo coordinates near + coordinates.length * extra :=
  match coordinates with
    | [] => byComputing
    | [c, ..rest] =>
      let restShift := totalShift rest far near extra (d member => shift d (Inr member))
      let here := shift c (Inl byComputing)
      let spread: (rest.length + 1) * extra = rest.length * extra + extra := algebra
      let farTotal: totalDistanceTo [c, ..rest] far = c.distance far + totalDistanceTo rest far :=
        List.sumCons (c.distance far) (rest.map (.distance far))
      let nearTotal: totalDistanceTo [c, ..rest] near = c.distance near + totalDistanceTo rest near :=
        List.sumCons (c.distance near) (rest.map (.distance near))
      arithmetic

--| The program's total distance is the spec's.
theorem totalDistanceSame ∀ (coordinates: NonEmptyList Location) (location: Location):
    totalDistance coordinates location = totalDistanceTo coordinates.toList location :=
  byComputing

theorem lengthSame ∀ (coordinates: NonEmptyList Location): coordinates.length = coordinates.toList.length := byComputing

--| When no location on the box's edge has a total within a step's worth of
--| the limit, every location in the region is in the box: a location
--| outside is some steps out from the edge location it clamps to, and each
--| step adds one to its distance to every coordinate.
theorem regionInBox ∀ (coordinates: NonEmptyList Location) (limit: Nat)
    (edgeFar: ∀ (edge: Location) => edge ∈ (Box.around coordinates).edge
      → (totalDistance coordinates edge + coordinates.length < limit) = False) (location: Location)
    (under: totalDistanceTo coordinates.toList location < limit):
    (Box.around coordinates).contains location :=
  let box := Box.around coordinates
  match outside: box.contains location with
    | True => byComputing
    | False =>
      let near := box.clamp location
      let (onEdge, away) := boxClampOnEdge box location (aroundNonempty coordinates) outside
      let shifted := totalShift coordinates.toList location near (near.distance location) (c member =>
        distanceFrom c location near (boxClampThrough box location c (boxAroundContains coordinates c member)))
      let atEdge := edgeFar near ((boxMemEdge box near).backward onEdge)
      let grows :=
        Nat.leMulPos coordinates.toList.length (near.distance location) (arithmetic [distanceSymm location near])
      (arithmetic [totalDistanceSame coordinates near, lengthSame coordinates]: Void).impossible

--| Part 2's answer, when it doesn't fail, is the size of the region.
--|
--| The check passed, so the region is in the box (`regionInBox`), and the
--| box's locations in it, listed once each, are the region.
theorem part2Correct ∀ (coordinates: NonEmptyList Location) (limit size: Nat)
    (solved: Fail.toResult (() => solvePart2 coordinates limit) = Ok size):
    RegionSize coordinates.toList limit size :=
  let box := Box.around coordinates
  let safe := (location: Location) => totalDistance coordinates location < limit
  match guard: box.edge.any (location => totalDistance coordinates location + coordinates.length < limit) with
    | False =>
      let counted: box.locations.count safe = size :=
        Eq.cong
          (match
            | Ok v => v
            | Err _ => 0)
          solved
      let edgeFar :=
        (List.anyReadsFalse box.edge (location =>
              totalDistance coordinates location + coordinates.length < limit)).forward guard
      (
        box.locations.filter safe,
        List.distinctFilter _ _ (boxLocationsDistinct box),
        location =>
          {
            forward = member =>
              let kept := (List.memFilter box.locations safe member).right
              arithmetic [totalDistanceSame coordinates location],
            backward = under =>
              List.memFilterIntro box.locations safe
                ((boxMemLocations box location).backward (regionInBox coordinates limit edgeFar location under))
                (arithmetic [totalDistanceSame coordinates location])
          },
        rewrite List.lengthFilter box.locations safe then counted
      )

--| Part 2 fails exactly when some location on the box's edge has a total
--| distance that, with one more step's worth (one for each coordinate), is
--| still under the limit: the region might then reach outside the box. The
--| proof follows the program's check, read with `List.anyReads`.
theorem part2Fails ∀ (coordinates: NonEmptyList Location) (limit: Nat):
    (∃ (message: Text) => Fail.toResult (() => solvePart2 coordinates limit) = Err message)
      ↔ ∃ (edge: Location) => (Box.around coordinates).onEdge edge
        ∧ totalDistanceTo coordinates.toList edge + coordinates.toList.length < limit :=
  let box := Box.around coordinates
  let close := (location: Location) => totalDistance coordinates location + coordinates.length < limit
  match guard: box.edge.any (location => totalDistance coordinates location + coordinates.length < limit) with
    | True => {
      forward = _ =>
        let (edge, edgeIn, holds) := (List.anyReads box.edge close).forward guard
        (
          edge,
          (boxMemEdge box edge).forward edgeIn,
          arithmetic [totalDistanceSame coordinates edge, lengthSame coordinates]
        ),
      backward = _ => ("the region may reach beyond the coordinates' bounding box", byComputing)
    }
    | False => {
      forward = (_, failed) => cases,
      backward = (edge, onEdge, under) =>
        let atEdge := (List.anyReadsFalse box.edge close).forward guard edge ((boxMemEdge box edge).backward onEdge)
        (arithmetic [totalDistanceSame coordinates edge, lengthSame coordinates]: Void).impossible
    }

--| The geometry of a square's corners: which locations `cornersFrom` holds,
--| that walking on to the next corner gives the same square, and that every
--| square has exactly one top edge, the one from its top-left corner
--| rightwards and level or downwards. That edge is how the program finds
--| each square once.

namespace Aoc.Year2026.Day03.Proofs
import Aoc.Common (Coords, YDown, coordsExt)
import Aoc.Year2026.Day03 (..)
import Aoc.Year2026.Day03.Spec (..)
import Std (Eq, Int, List, Set)

--| `at` is one of the four corners met walking from `start` along `edge`,
--| by its coordinates.
def IsCorner (start edge at: Location): Prop :=
  (at.x = start.x ∧ at.y = start.y)
    ∨ (at.x = start.x + edge.x ∧ at.y = start.y + edge.y)
    ∨ (at.x = start.x + edge.x - edge.y ∧ at.y = start.y + edge.y + edge.x)
    ∨ (at.x = start.x - edge.y ∧ at.y = start.y + edge.x)

--| An edge turned a quarter, as `cornersFrom` turns it.
def quarterTurn (edge: Location): Location := { x = 0 - edge.y, y = edge.x }

--| `cornersFrom` holds exactly those four corners.
theorem memCorners ∀ (start edge at: Location): at ∈ cornersFrom start edge ↔ IsCorner start edge at :=
  let walked := [start, start + edge, start + edge + quarterTurn edge, start + quarterTurn edge]
  {
    forward = member =>
      match (Set.containsFromListIff walked at).forward member with
        | Inl same => Inl (rewrite <- same then (arithmetic, arithmetic))
        | Inr (Inl same) => Inr (Inl (rewrite <- same then (arithmetic, arithmetic)))
        | Inr (Inr (Inl same)) => Inr (Inr (Inl (rewrite <- same then (arithmetic, arithmetic))))
        | Inr (Inr (Inr (Inl same))) => Inr (Inr (Inr (rewrite <- same then (arithmetic, arithmetic))))
        | Inr (Inr (Inr (Inr none))) => none.impossible,
    backward = corner =>
      (Set.containsFromListIff walked at).backward
        (match corner with
          | Inl (sameX, sameY) => Inl (coordsExt _ _ (arithmetic) (arithmetic))
          | Inr (Inl (sameX, sameY)) => Inr (Inl (coordsExt _ _ (arithmetic) (arithmetic)))
          | Inr (Inr (Inl (sameX, sameY))) => Inr (Inr (Inl (coordsExt _ _ (arithmetic) (arithmetic))))
          | Inr (Inr (Inr (sameX, sameY))) => Inr (Inr (Inr (Inl (coordsExt _ _ (arithmetic) (arithmetic))))))
  }

--| Starting from the next corner, along the next edge, walks round the same
--| square.
theorem cornersFromNext ∀ (start edge: Location):
    cornersFrom (start + edge) (quarterTurn edge) = cornersFrom start edge :=
  Set.extIff _ _ (at =>
    {
      forward = member =>
        (memCorners start edge at).backward
          (match (memCorners (start + edge) (quarterTurn edge) at).forward member with
            | Inl (sameX, sameY) => Inr (Inl (arithmetic, arithmetic))
            | Inr (Inl (sameX, sameY)) => Inr (Inr (Inl (arithmetic, arithmetic)))
            | Inr (Inr (Inl (sameX, sameY))) => Inr (Inr (Inr (arithmetic, arithmetic)))
            | Inr (Inr (Inr (sameX, sameY))) => Inl (arithmetic, arithmetic)),
      backward = member =>
        (memCorners (start + edge) (quarterTurn edge) at).backward
          (match (memCorners start edge at).forward member with
            | Inl (sameX, sameY) => Inr (Inr (Inr (arithmetic, arithmetic)))
            | Inr (Inl (sameX, sameY)) => Inl (arithmetic, arithmetic)
            | Inr (Inr (Inl (sameX, sameY))) => Inr (Inl (arithmetic, arithmetic))
            | Inr (Inr (Inr (sameX, sameY))) => Inr (Inr (Inl (arithmetic, arithmetic))))
    })

--| The edge from a square's top-left corner to its top-right: it runs
--| rightwards, and level or downwards (`y` grows down the map).
def IsTopEdge (edge: Location): Prop := 0 < edge.x ∧ 0 ≤ edge.y

--| Every square has a top edge, and a grid-aligned square's is level: of
--| the four edges walked round it, each a quarter turn from the last, one
--| points rightwards and level or downwards.
theorem topEdgeExists ∀ (start edge: Location)
    (nonZero: edge ≠ Coords.zero):
    ∃ (topLeft top: Location) => IsTopEdge top
      ∧ ((edge.x = 0 ∨ edge.y = 0) → top.y = 0)
      ∧ cornersFrom topLeft top = cornersFrom start edge :=
  let second := quarterTurn edge
  let third := quarterTurn second
  let fourth := quarterTurn third
  let once: cornersFrom (start + edge) second = cornersFrom start edge := cornersFromNext start edge
  let twice: cornersFrom (start + edge + second) third = cornersFrom start edge :=
    Eq.trans (cornersFromNext (start + edge) second) once
  let thrice: cornersFrom (start + edge + second + third) fourth = cornersFrom start edge :=
    Eq.trans (cornersFromNext (start + edge + second) third) twice
  if right: 0 < edge.x then
    if down: 0 ≤ edge.y then (start, edge, (right, down), (aligned => arithmetic), byComputing)
    else (start + edge, second, (arithmetic, arithmetic), (aligned => arithmetic), once)
  else if down: 0 < edge.y then
    (start + edge + second + third, fourth, (arithmetic, arithmetic), (aligned => arithmetic), thrice)
  else if left: edge.x < 0 then (start + edge + second, third, (arithmetic, arithmetic), (aligned => arithmetic), twice)
  else if up: edge.y < 0 then (start + edge, second, (arithmetic, arithmetic), (aligned => arithmetic), once)
  else (nonZero (coordsExt _ _ (arithmetic) (arithmetic))).impossible

--| A square's top-left corner comes first of its corners in reading order.
theorem topLeftFirst ∀ (topLeft top at: Location)
    (isTop: IsTopEdge top)
    (corner: IsCorner topLeft top at):
    topLeft.y < at.y ∨ (topLeft.y = at.y ∧ topLeft.x ≤ at.x) :=
  match corner with
    | Inl (sameX, sameY) => Inr (arithmetic, arithmetic)
    | Inr (Inl (sameX, sameY)) => if level: top.y = 0 then Inr (arithmetic, arithmetic) else Inl (arithmetic)
    | Inr (Inr (Inl (sameX, sameY))) => Inl (arithmetic)
    | Inr (Inr (Inr (sameX, sameY))) => Inl (arithmetic)

--| A square has only one top edge. Its start is the corner first in reading
--| order (`topLeftFirst`); and of the other three corners only the top
--| right is rightwards and level or downwards from it along a top edge of
--| the same square.
theorem topEdgeUnique ∀ (topLeft top otherTopLeft otherTop: Location)
    (isTop: IsTopEdge top)
    (otherIsTop: IsTopEdge otherTop)
    (same: cornersFrom topLeft top = cornersFrom otherTopLeft otherTop):
    topLeft = otherTopLeft ∧ top = otherTop :=
  let isFirst: IsCorner topLeft top topLeft := Inl (byComputing, byComputing)
  let otherIsFirst: IsCorner otherTopLeft otherTop otherTopLeft := Inl (byComputing, byComputing)
  let here :=
    (memCorners otherTopLeft otherTop topLeft).forward (rewrite <- same then (memCorners _ _ _).backward isFirst)
  let there :=
    (memCorners topLeft top otherTopLeft).forward (rewrite same then (memCorners _ _ _).backward otherIsFirst)
  let after := topLeftFirst otherTopLeft otherTop topLeft otherIsTop here
  let before := topLeftFirst topLeft top otherTopLeft isTop there
  let sameStart: topLeft = otherTopLeft := coordsExt _ _ (cases) (cases)
  let isSecond: IsCorner topLeft top (topLeft + top) := Inr (Inl (arithmetic, arithmetic))
  let otherIsSecond: IsCorner topLeft otherTop (topLeft + otherTop) := Inr (Inl (arithmetic, arithmetic))
  let moved: cornersFrom topLeft top = cornersFrom topLeft otherTop :=
    rewrite sameStart then (rewrite sameStart at same then same)
  let corner :=
    (memCorners topLeft otherTop (topLeft + top)).forward (rewrite <- moved then (memCorners _ _ _).backward isSecond)
  let otherCorner :=
    (memCorners topLeft top (topLeft + otherTop)).forward (rewrite moved then (memCorners _ _ _).backward otherIsSecond)
  let (sameX, sameY) := topRightUnique topLeft top otherTop isTop otherIsTop corner otherCorner
  (sameStart, coordsExt _ _ sameX sameY)

--| From one top-left corner, two top edges that each end on a corner of the
--| other's square are the same edge.
theorem topRightUnique ∀ (topLeft top otherTop: Location)
    (isTop: IsTopEdge top)
    (otherIsTop: IsTopEdge otherTop)
    (corner: IsCorner topLeft otherTop (topLeft + top))
    (otherCorner: IsCorner topLeft top (topLeft + otherTop)):
    top.x = otherTop.x ∧ top.y = otherTop.y :=
  cases

-- A record literal in a lambda's body, passed before the argument that says
-- its type (SW-5215, from AoC 2018 day 3's proofs). `List.memMapElim f y xs
-- member` takes `f` first, when its result type is still unknown; the
-- literal waits until `point`, checked after it, says it is a `Point`.
--
-- `Size` has the same fields as `Point`, so the field-name rule couldn't pick
-- a type: only the later argument does. No annotation `(… : Point)` is needed.

import Std (List, Nat)

type Point = { x: Nat, y: Nat }

type Size = { x: Nat, y: Nat }

def row (corner: Point) (width down: Nat): List Point :=
  List.map (0 ..< width) (across => { x = corner.x + across, y = corner.y + down })

theorem rowY ∀ (corner point: Point) (width down: Nat)
    (inRow: point ∈ row corner width down):
    point.y = corner.y + down :=
  let (across, inAcross, made) :=
    List.memMapElim (across => { x = corner.x + across, y = corner.y + down }) point (0 ..< width) inRow
  rewrite <- made

test "row" := (row { x = 1, y = 2 } (width := 2) (down := 3)).map .y == [5, 5]

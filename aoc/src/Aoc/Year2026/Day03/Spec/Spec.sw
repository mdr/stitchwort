--| Day 3 as the puzzle states it: a tree stands wherever the map has a `#`,
--| and we count the squares with a tree at each of their four corners.
--| A square is its set of corners, so each counts once however it is found.
--|
--| The proofs (Proofs/) show that `solvePart1` and `solvePart2` give the
--| number of such squares.

namespace Aoc.Year2026.Day03.Spec
import Aoc.Common (Coords, YDown)
import Aoc.Year2026.Day03 (..)
import Std (Char, Int, List, Nat, Set, Text)

--| Rows count down from 0 at the top, columns across from 0 at the left.
def TreeAt (input: Text) (at: Location): Prop :=
  ∃ (row column: Nat) (line: Text) => at = { x = column.toInt, y = row.toInt }
    ∧ input.lines.get row = Some line
    ∧ line.toList.get column = Some '#'

--| The corners met walking from `start` along `edge`, then along `edge`
--| turned a quarter.
def cornersFrom (start edge: Location): Set Location :=
  let across: Location := { x = 0 - edge.y, y = edge.x }
  [start, start + edge, start + edge + across, start + across].toSet

def IsSquare (corners: Set Location): Prop :=
  ∃ (start edge: Location) => edge ≠ Coords.zero ∧ corners = cornersFrom start edge

--| A square whose edges run along the rows and columns.
def IsGridAligned (corners: Set Location): Prop :=
  ∃ (start edge: Location) => edge ≠ Coords.zero ∧ (edge.x = 0 ∨ edge.y = 0) ∧ corners = cornersFrom start edge

def AllTrees (isTree: Location → Prop) (corners: Set Location): Prop := ∀ (at ∈ corners) => isTree at

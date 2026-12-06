--| Day 6 as the puzzle states it. The manual's wires must lay the lights out as a square grid: each
--| light at its own position, wired to exactly the lights next to it. Part 1 asks for the light in the
--| middle; part 2 for where a light goes once the grid is turned, flipped, spaced out and moved so
--| that some lights land at given coordinates.

namespace Aoc.Year2026.Day06.Spec
import Aoc.Year2026.Day06 (..)
import Aoc.Common (Position)
import Std (NonEmptyList)

--| Positions next to each other: one step apart along a row or along a column.
def Adjacent (position other: Position): Prop :=
  (position.row = other.row ∧ (position.column + 1 = other.column ∨ other.column + 1 = position.column))
    ∨ (position.column = other.column ∧ (position.row + 1 = other.row ∨ other.row + 1 = position.row))

def InSquare (side: Nat) (position: Position): Prop := position.row < side ∧ position.column < side

--| `layout` lays the wiring out as a square of this side: there's a light at exactly the positions in
--| the square, every light of the wiring is placed and nothing else is, and two placed lights are
--| wired together exactly when their positions are adjacent. A `BiMap` puts each light in one place.
def Fits (wiring: Wiring) (side: Nat) (layout: Layout): Prop :=
  (∀ (position: Position) => (∃ (light: LightId) => layout.get position = Some light) ↔ InSquare side position)
    ∧ (∀ (light: LightId) => (∃ (position: Position) => layout.keyOf light = Some position) ↔ light ∈ wiring.vertices)
    ∧ (∀ (position other: Position) (light neighbour: LightId) => layout.get position = Some light
      → layout.get other = Some neighbour
      → (wiring.Adjacent light neighbour ↔ Adjacent position other))

--| The wiring lays out as a square with a middle light.
def IsOddGrid (wiring: Wiring) (side: Nat) (layout: Layout): Prop := Fits wiring side layout ∧ side % 2 = 1

def middle (side: Nat): Position := { row = side / 2, column = side / 2 }

--| A real placement: one of the square's eight symmetries, and lights at least one apart.
def Placement.Valid (placement: Placement): Prop :=
  placement.orientation.quarterRotations < fullTurn ∧ 1 ≤ placement.spacing

--| Every target's light lands at its coordinates.
def Placement.LandsTargets (placement: Placement) (layout: Layout) (targets: NonEmptyList LightTarget): Prop :=
  ∀ (target ∈ targets) => ∃ (position: Position) => layout.keyOf target.light = Some position
    ∧ placement.place position = target.at

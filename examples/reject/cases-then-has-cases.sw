-- expect-error: E-CASES-BUDGET
-- The term after `then` has a `cases` of its own, which takes all the steps before
-- anything is split: the error says to write that term alone. (The goal is that of
-- cases-step-budget.sw, too large for either.)
import Std (List)

type Spot = { row: Nat, column: Nat }

type Area = { corner: Spot, down: Nat, across: Nat }

def Area.contains (area: Area) (spot: Spot): Bool :=
  area.corner.row ≤ spot.row ≤ area.corner.row + area.down
    ∧ area.corner.column ≤ spot.column ≤ area.corner.column + area.across

type Map = { depth: Nat, entrance: Area, exit: Area, rooms: List Area }

def cellAt (map: Map) (spot: Spot): Char :=
  if map.depth < 3 ∧ map.exit.contains spot then '>'
  else if map.entrance.contains spot ∨ map.rooms.any (.contains spot) then '.'
  else ' '

def draw (map: Map): List (List Char) :=
  List.range 0 20 |> .map (row => List.range 0 66 |> .map (column => cellAt map { row, column }))

--| A law that takes the proof of its goal, as `Sql.Steps.transaction` takes that of a body.
theorem fromInside ∀ [goal: Prop] (proof: goal): goal := proof

theorem rowWidth ∀ (map: Map) (row: Nat) (small: row < 20): ((draw map).getOr row []).length = 66 :=
  cases then fromInside cases

-- Local methods: a local definition named `T.f` is found by dot notation on
-- a value of type `T` in the lines below it, and nowhere else
-- (docs/proposals/local-methods.md, D4040-D4043). It captures the values
-- around it like any local definition.

import Std (List, Nat, Option)

type Direction = | North | East | South | West

type Shape = { name: Nat, ends: List Direction }

def Shape.all: List Shape :=
  [{ name = 1, ends = [North, South] }, { name = 2, ends = [East, West] }, { name = 3, ends = [North, East] }]

-- The AoC shape: a method that uses `open`, a parameter of its owner, as a
-- section `.fitsHere` passed to `filter`, and as a dot call.
def fitting (open: List Direction): List Nat :=
  def Shape.fitsHere (shape: Shape): Bool := shape.ends.all (d => d ∈ open)
  let first := Shape.all.filter (.fitsHere)
  first.map (.name)

test "fitting" := fitting [North, East, South] == [1, 3]

def firstFits (open: List Direction): Bool :=
  def Shape.fitsHere (shape: Shape): Bool := shape.ends.all (d => d ∈ open)
  match Shape.all with
    | [s, .._] => s.fitsHere
    | [] => False

test "firstFits" := firstFits [North, South] ∧ not (firstFits [North])

-- On a library type, with an argument after the receiver, and called in
-- full as `List.countAbove` too.
def above (limit: Nat) (xs: List Nat): Nat :=
  def List.countAbove (ys: List Nat) (extra: Nat): Nat := ys.filter (y => limit < y) |> .length |> (+ extra)
  xs.countAbove 0 + List.countAbove xs 1

test "above" := above 2 [1, 3, 5] == 5

-- One local method calling another by dot, written before it: the second
-- is elaborated first (SW-6575).
def corners (open: List Direction): Nat :=
  def Shape.isCorner (shape: Shape): Bool := shape.fitsHere ∧ shape.ends.length == 2
  def Shape.fitsHere (shape: Shape): Bool := shape.ends.all (d => d ∈ open)
  Shape.all.filter (.isCorner) |> .length

test "corners" := corners [North, East] == 1

-- A local method and a plain local definition of the same short name.
def both (open: List Direction): Nat :=
  def Shape.fitsHere (shape: Shape): Bool := shape.ends.all (d => d ∈ open)
  def fitsHere (n: Nat): Nat := n + 1
  fitsHere (Shape.all.filter (.fitsHere) |> .length)

test "both" := both [North, South] == 2

-- In a `_` arm, checked in several cases: each copy is its own definition.
def candidates (here: Option Shape) (open: List Direction): List Nat := match here with
  | Some { name = 2, .. } => [2]
  | _ =>
    def Shape.fitsHere (shape: Shape): Bool := shape.ends.all (d => d ∈ open)
    Shape.all.filter (.fitsHere) |> .map (.name)

test "candidates None" := candidates None [North, South] == [1]
test "candidates Some" := candidates (Some { name = 2, ends = [] }) [] == [2]
test "candidates other" := candidates (Some { name = 9, ends = [] }) [North, East] == [3]

-- A lemma in the block, stated with the dot call.
def totals (k: Nat) (shapes: List Shape): List Nat :=
  def Shape.total (shape: Shape): Nat := k + shape.name
  theorem totalZero ∀ (ends: List Direction): ({ name = 0, ends }: Shape).total = k := byComputing
  shapes.map (.total)

test "totals" := totals 10 Shape.all == [11, 12, 13]

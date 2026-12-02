-- A derived index for enumerations (docs/proposals/enum-index.md, D3856-D3858):
-- a type whose constructors have no fields gets `T.index` (declaration order,
-- from 0, the order `<` uses), `T.count`, `T.fromIndex: Nat → Option T` and
-- lemmas tying them together. Nothing is written for them.

import Std (Finite, List, Nat, Option)

type Color = | Red | Orange | Yellow | Green | Blue | Violet

test "index" := Color.Yellow.index == 2
test "count" := Color.count == 6
test "fromIndex" := Color.fromIndex 4 == Some Blue
test "past the end" := Color.fromIndex 6 == None

-- AoC 2026 day 2: the steps from `here` forwards round the circle to `target`.
def distanceTo (here target: Color): Nat := (target.index + Color.count - 1 - here.index) % Color.count + 1

test "distanceTo" := distanceTo Red Blue == 4
test "distanceTo, round the end" := distanceTo Blue Red == 2

-- The next colour round the circle: there's always one, for any number of
-- colours, with no table of colours and no case split.
theorem nextExists ∀ (c: Color): Color.fromIndex ((c.index + 1) % Color.count) ≠ None :=
  Color.fromIndexBelow ((c.index + 1) % Color.count) (Nat.modLess (c.index + 1) Color.count (Nat.succNotZero 5))

-- Two colours with the same number are the same colour.
theorem sameIndex ∀ (a b: Color) (h: a.index = b.index): a = b := Color.indexInjective a b h

-- `<` on colours is `<` on their numbers.
theorem lessByIndex ∀ (a b: Color) (h: a < b): a.index < b.index := (Color.lessIndex a b).forward h

-- Reading a number back gives the colour with that number.
theorem readBack ∀ (i: Nat) (c: Color) (h: Color.fromIndex i = Some c): c.index = i := Color.indexFromIndex i c h

theorem roundTrip ∀ (c: Color): Color.fromIndex c.index = Some c := Color.fromIndexIndex c

theorem allColors: (Finite.all: List Color).length = Color.count := Color.allLength

-- A module that declares one of the names for its type keeps its own and
-- gets none of the derived ones: here `Cell.count` is a cell's rolls (2025
-- day 4), and `Cell` has no `index` or `fromIndex`.
type Cell = | Empty | Roll

def Cell.count: Cell → Nat
  | Empty => 0
  | Roll => 1

test "own count" := Cell.Roll.count == 1

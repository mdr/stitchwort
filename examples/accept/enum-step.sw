-- Stepping round an enumeration (D3856-D3858's index, SW-5538): `c.after k` is
-- the constructor `k` places on, wrapping round, and `c.before k` the one `k`
-- places back. Both are total, and nothing is written for them.

import Std (Nat)

type Heading = | North | East | South | West

test "after" := Heading.North.after 1 == East
test "after, round the end" := Heading.West.after 1 == North
test "after, more than a turn" := Heading.South.after 6 == North
test "before" := Heading.East.before 1 == North
test "before, round the start" := Heading.North.before 1 == West
test "before, more than a turn" := Heading.East.before 6 == West

-- Turns, as a program would write them.
def Heading.turnRight (h: Heading): Heading := h.after 1
def Heading.turnLeft (h: Heading): Heading := h.before 1
def Heading.opposite (h: Heading): Heading := h.after 2

test "turnRight" := Heading.South.turnRight == West
test "turnLeft" := Heading.North.turnLeft == West
test "opposite" := Heading.East.opposite == West

-- The index of a step is the sum, round the count.
theorem afterIndex ∀ (h: Heading) (k: Nat): (h.after k).index = (h.index + k) % Heading.count := Heading.afterIndex h k

-- Four quarter turns are a full turn, whatever the heading.
theorem fullTurn ∀ (h: Heading): h.after Heading.count = h := Heading.afterCount h

theorem noTurn ∀ (h: Heading): h.after 0 = h := Heading.afterZero h

-- Turning right then left is no turn, and the other way round.
theorem rightLeft ∀ (h: Heading): h.turnRight.turnLeft = h := Heading.beforeAfter h 1

theorem leftRight ∀ (h: Heading): h.turnLeft.turnRight = h := Heading.afterBefore h 1

-- Two turns are one turn of the total.
theorem twoTurns ∀ (h: Heading) (j k: Nat): (h.after j).after k = h.after (j + k) := Heading.afterAfter h j k

-- Only the remainder of a step matters.
theorem remainder ∀ (h: Heading) (k: Nat): h.after (k % Heading.count) = h.after k := Heading.afterMod h k

theorem beforeNone ∀ (h: Heading): h.before 0 = h := Heading.beforeZero h

theorem beforeIndex ∀ (h: Heading) (k: Nat):
    (h.before k).index = (h.index + (Heading.count - k % Heading.count)) % Heading.count :=
  Heading.beforeIndex h k

-- One constructor: stepping stays put.
type Solo = | Lone

test "one constructor" := Solo.Lone.after 5 == Solo.Lone
test "one constructor, before" := Solo.Lone.before 5 == Solo.Lone

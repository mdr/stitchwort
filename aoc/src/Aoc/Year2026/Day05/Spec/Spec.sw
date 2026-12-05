--| Day 5 as the puzzle states it: a value is reachable if some sequence of the microwave's buttons,
--| pressed in order from 0, shows it. Part 1 allows at most three presses; part 2 any number, on a
--| screen where a press that would show more than four digits does nothing.
--|
--| The proofs (Proofs/) show that `solvePart1` gives the sum of the distinct values reachable within
--| three presses, and `solvePart2` the sum of the distinct values reachable on the screen.

namespace Aoc.Year2026.Day05.Spec
import Aoc.Year2026.Day05 (..)
import Std (List, Nat)

def showsAfter (start: Nat) (sequence: List Button): Nat := sequence.foldLeft start (value button => button.press value)

def ReachableWithin (buttons: List Button) (presses value: Nat): Prop :=
  ∃ (sequence: List Button) => sequence.length ≤ presses ∧ sequence ⊆ buttons ∧ showsAfter 0 sequence = value

def Button.pressOnScreen (button: Button) (value: Nat): Nat :=
  if button.press value < displayLimit then button.press value else value

def showsOnScreenAfter (start: Nat) (sequence: List Button): Nat :=
  sequence.foldLeft start (value button => button.pressOnScreen value)

def ReachableOnScreen (buttons: List Button) (value: Nat): Prop :=
  ∃ (sequence: List Button) => sequence ⊆ buttons ∧ showsOnScreenAfter 0 sequence = value

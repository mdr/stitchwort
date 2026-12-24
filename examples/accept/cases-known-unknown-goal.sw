-- Where a known constructor makes a fact false, `cases` could close any goal
-- without looking at it. It tries `then t` first, and leaves a goal that
-- still holds an unknown alone: here the proof after `then` says what the
-- witness is (SW-8050).
import Std (Exists)

def five: Nat := 5

theorem viaThen ∀ (g: Nat → Option Nat) (n: Nat)
    (known: g n = Some 1)
    (fact: (g n).isNone = True):
    ∃ (m: Nat) => m = five :=
  Witness _ (cases then (byComputing: five = five))

theorem viaHypothesis ∀ (g: Nat → Option Nat) (n: Nat)
    (known: g n = Some 1)
    (fact: (g n).isNone = True)
    (given: n = five):
    ∃ (m: Nat) => m = five :=
  Witness _ (cases then given)

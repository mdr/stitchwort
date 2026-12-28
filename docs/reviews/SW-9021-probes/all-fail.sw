namespace Probe

import Std (Nat, Text, Fail, Effect)

-- A parser that never succeeds.
def parseAge (text: Text): Option Nat := None

-- Reads "a parsed age is under 150". Holds because nothing parses.
theorem ageSmall ∀ (text: Text) (age: Nat) (parsed: parseAge text = Some age): age < 150 := match parsed with | ()

-- The same promise written as a match: the interesting arm is never taken.
def ageOk (text: Text): Bool := match parseAge text with
  | Some age => age < 150
  | None => True

theorem ageOkAlways ∀ (text: Text): ageOk text = True := byComputing

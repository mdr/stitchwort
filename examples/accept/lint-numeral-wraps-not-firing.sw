-- Numerals below the modulus, `Mod.ofNat k` written out, and a `Mod n` whose
-- `n` isn't a known number don't get the `numeral-wraps` hint.
import Std (Mod)

def hour: Mod 12 := 11

def back: Mod 7 := -6

def meant: Mod 12 := Mod.ofNat 15

def one [n: Nat]: Mod n := 1

test "below the modulus" := hour == 11 ∧ back == 1 ∧ meant == 3 ∧ (one: Mod 5) == 1

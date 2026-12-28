namespace Probe

import Std (Nat, Fail, Effect)

-- Never returns: it always fails.
def readAge (n: Nat): {Fail} Nat := Fail.fail "not yet"

-- Reads "readAge gives an age under 150". Says "if it returns, the age is under 150".
theorem readAgeSpec ∀ (n: Nat): Effect.Always (age => age < 150) (readAge n) := y => match y with | ()

-- The same spec promises anything at all.
theorem readAgeAbsurd ∀ (n: Nat): Effect.Always (age => age < 0) (readAge n) := y => match y with | ()

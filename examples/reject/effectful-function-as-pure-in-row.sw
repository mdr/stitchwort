-- expect-error: E-TYPE-MISMATCH
-- A pure function fits any row, but an effectful one doesn't fit a pure
-- one's place: `parse` performs `Fail`, and `applyPure` takes a function
-- that performs nothing.

import Std (Fail)

def applyPure (f: Text → Nat) (t: Text): Nat := f t

def parse (t: Text): {Fail} Nat := if t == "1" then 1 else Fail.fail "not one"

def parsed (t: Text): {Fail} Nat := applyPure parse t

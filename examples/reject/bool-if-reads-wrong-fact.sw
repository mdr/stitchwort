-- expect-error: E-RECORD-FIELD
-- A `Bool` test's fact gives only what the test says: `n % 2 == 1` doesn't
-- give `n % 3 = 1`, so the proof field is still missing.

type Third = { n: Nat, third: n % 3 = 1 }

def make (n: Nat): Option Third := if n % 2 == 1 then Some { n } else None

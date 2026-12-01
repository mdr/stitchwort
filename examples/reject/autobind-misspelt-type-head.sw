-- expect-error: E-UNKNOWN-NAME
-- A misspelt type: the error is at `Lsit`, not at `a`, which is bound
-- automatically like any type variable (SW-5387).
import Std (List)

def first (xs: List a): Lsit a := xs

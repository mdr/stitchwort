-- expect-error: E-UNKNOWN-NAME
-- `NonEmptyList` isn't imported. The arguments of an unknown capitalised
-- head count as types, so `a` is bound automatically and the error is the
-- one that matters, at `NonEmptyList` with its import hint, not an unknown
-- `a` at its first use (SW-5387).
import Std (List)

def wrap (xs: List a): NonEmptyList a := xs

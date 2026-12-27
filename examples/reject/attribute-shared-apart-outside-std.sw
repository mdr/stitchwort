-- expect-error: E-ATTRIBUTE
-- `@[shared.apart]` says that a definition runs what it is given for others,
-- each by itself, as a server does. Only the standard library uses it.
import Std (Nat)

@[shared.apart]
def twice (work: () → {e} Nat): {e} Nat := work () + work ()

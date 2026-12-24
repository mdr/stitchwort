-- expect-error: E-MARK-FIELD
-- A pair doesn't convert whatever it holds, so the pair is named, not the
-- `Nat` in it: changing that would only lead to the next error.
import Std (List, Nat)

@[json]
type Route = { stops: List (Nat, Nat) }

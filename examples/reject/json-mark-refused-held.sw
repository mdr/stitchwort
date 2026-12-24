-- expect-error: E-MARK
-- A mark that can't be used is one error: a marked type that holds the type
-- isn't told that it has no mark.
import Std (Json, Ord, SafeNat)

@[json]
type Keyed (a: Type) [auto ord: Ord a] = { count: SafeNat }

@[json]
type Holder = { keyed: Keyed SafeNat }

-- expect-error: E-MARK
-- Code that converts a type whose mark can't be used isn't told to mark it,
-- and another type's mark that failed with it isn't mentioned.
import Std (Json, Ord, SafeNat, Text)

@[json]
type Keyed (a: Type) [auto ord: Ord a] = { count: SafeNat }

@[json]
type Holder = { keyed: Keyed SafeNat }

def written (keyed: Keyed SafeNat): Text := Json.encodeText keyed

import Std (Json, Result, List, Text, Option, SafeNat, Nat, Bool)
@[json]
type Box (value: Type) = { value: value, n: SafeNat }
test "box" := Json.encodeText ({ value = "a", n = 1 }: Box Text) == "?"

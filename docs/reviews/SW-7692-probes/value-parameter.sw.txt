import Std (Json, Result, List, Text, Option, SafeNat, Nat, Bool)
@[json]
type Bounded (max: Nat) = { value: SafeNat, ok: value.value ≤ max }
test "b" := (Json.decodeText "{\"value\":6}": Result (Bounded 5) Json.Error).map Json.encodeText == Ok "?"

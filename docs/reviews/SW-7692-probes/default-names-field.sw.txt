import Std (Json, Result, List, Text, Option, SafeNat, Nat, Bool, byDecision)

-- field named like a global used in a later proof / default: the field shadows
def limit: Nat := 3
@[json]
type Z = { limit: SafeNat, n: SafeNat, ok: n.value ≤ limit.value }
test "z" := (Json.decodeText "{\"limit\":5,\"n\":4}": Result Z Json.Error).map Json.encodeText == Ok "?"

-- a default that mentions an earlier field
@[json]
type Dd = { a: SafeNat, b: SafeNat := a }
test "dd" := (Json.decodeText "{\"a\":5}": Result Dd Json.Error).map Json.encodeText == Ok "?"

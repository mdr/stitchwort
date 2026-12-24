import Std (Json, Result, List, Text, Option, SafeNat, Nat, Bool, byDecision)

-- proof mentioning no field
@[json]
type Q = { a: SafeNat, ok: 1 = 1 }

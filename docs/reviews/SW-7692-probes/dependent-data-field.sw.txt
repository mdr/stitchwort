import Std (Json, Result, List, Text, Option, SafeNat, Nat, Bool, Vec, Fin, byDecision)

-- a dependent data field
@[json]
type V = { n: SafeNat, i: Fin n.value }

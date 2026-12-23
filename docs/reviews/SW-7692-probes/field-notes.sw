import Std (Json, Result, List, Text, Option, SafeNat, Nat, Bool, Float, Map, Int)
@[json]
type A = { b: Float }
@[json]
type B = { c: Nat → Nat }
@[json]
type C = { d: Map Text Nat }
@[json]
type D = { e: (Text, SafeNat) }
@[json]
type E = { f: List Int, g: List (Option Nat) }
def A.%json%x: Nat := 1

import Std (Json, Result, List, Text, Option, SafeNat, Nat, Bool)
@[json]
type H (f: Type → Type) = { item: f Text }
test "h" := Json.encodeText ({ item = ["a"] }: H List) == "?"

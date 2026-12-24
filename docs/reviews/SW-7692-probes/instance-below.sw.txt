import Std (Json, Result, List, Text, Option, SafeNat, Nat, Bool, Decidable, DecEq, Eq)
@[json]
type Pair = { a: Colour, b: Colour, differ: a ≠ b }

@[json]
type Colour = | Red | Green

def anyColour (x y: Colour): Decidable (x = y) := match x, y with
  | Red, Red => Decidable.yes byComputing
  | Green, Green => Decidable.yes byComputing
  | Red, Green => Decidable.no (e => Bool.falseNotTrue (Eq.cong isGreen e))
  | Green, Red => Decidable.no (e => Bool.falseNotTrue (Eq.cong isRed e))

def isGreen: Colour → Bool
  | Green => True
  | Red => False

def isRed: Colour → Bool
  | Red => True
  | Green => False

instance Colour.instDecEq: DecEq Colour := { decide = anyColour }

test "p" := (Json.decodeText "{\"a\":{\"tag\":\"Red\"},\"b\":{\"tag\":\"Red\"}}": Result Pair Json.Error).map Json.encodeText == Ok "?"
test "q" := (Json.decodeText "{\"a\":{\"tag\":\"Red\"},\"b\":{\"tag\":\"Green\"}}": Result Pair Json.Error).map Json.encodeText == Ok "?"

-- expect-error: E-MARK-FIELD
-- A map is an object in JSON, so its keys need a `Json.Key`, not a
-- `Json.Codec`: the error says so and shows the instance to write, in full
-- for a type that wraps one value that can be a key.
import Std (Json, List, Map, SafeNat, Text)

type ToolId = new SafeNat

type Shelf = { number: SafeNat }

type Colour = | Red | Green

@[json]
type Desk = {
  tools: Map ToolId Text,
  shelves: List (Map Shelf Text),
  paints: Map Colour Text
}

@[json]
type Index = { places: Map (List Text) Text }

-- A type whose own instance asks for a key: a parameter comes with its
-- `Json.Codec` alone.
type Names (k: Type) = { names: List k }

instance Names.json [auto key: Json.Key k]: Json.Codec (Names k) :=
  Json.Codec.via (names => names.names.map Json.Key.toText) ((_: List Text) => Err "written only")

@[json]
type Table (k: Type) = { rows: Names k }

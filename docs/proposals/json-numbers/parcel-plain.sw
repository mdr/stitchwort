-- Sample for json-numbers.md, option (a): digits always. `Nat` converts as
-- it is, and a field is quoted only where its author thought to say so.
-- Nothing here tells the author that `id` and `atoms` need the same care as
-- `trackingCode`. parcel-safe.sw is the same parcel under option (e).
namespace ParcelPlain

import Std (IO, List, Nat, Text)

type Json =
  | JNumber (number: Nat)
  | JText (text: Text)
  | JObject (fields: List (Text, Json))

def Json.render: Json → Text
  | JNumber n => "${n}"
  | JText t => "\"${t}\""
  | JObject fields => "{" ++ (Json.renderFields fields |> Text.join ',') ++ "}"

def Json.renderFields: List (Text, Json) → List Text
  | [] => []
  | [(name, value), ..rest] => ["\"${name}\":" ++ Json.render value, ..Json.renderFields rest]

interface Json.Codec (a: Type) = { encode: a → Json }

def Json.encode [auto codec: Json.Codec a] (x: a): Json := codec.encode x

instance natJson: Json.Codec Nat := { encode = n => JNumber n }

def Json.text: Json.Codec Nat := { encode = n => JText "${n}" }

-- @[json]
type Parcel = {
  id: Nat,
  grams: Nat,
  pence: Nat,
  -- @[json.text]
  trackingCode: Nat,
  atoms: Nat
}

instance Parcel.jsonCodec: Json.Codec Parcel := {
  encode = p =>
    JObject [
      ("id", Json.encode p.id),
      ("grams", Json.encode p.grams),
      ("pence", Json.encode p.pence),
      ("trackingCode", Json.text.encode p.trackingCode),
      ("atoms", Json.encode p.atoms)
    ]
}

-- An id from a 64-bit source, as a database or another service hands them out.
def sample: Parcel :=
  { id = 9007199254740993, grams = 1200, pence = 1250, trackingCode = 9007199254740993, atoms = 1180591620717411303424 }

def totalPence (parcels: List Parcel): Nat := parcels.sumBy .pence

-- Valid JSON, and read back exactly by us. Node's `JSON.parse` gives
-- id 9007199254740992 and atoms 1.1805916207174113e+21, with no error.
test "every number as its digits" :=
  Json.render (Json.encode sample)
    == "{\"id\":9007199254740993,\"grams\":1200,\"pence\":1250,\"trackingCode\":\"9007199254740993\",\"atoms\":1180591620717411303424}"

def main(): {IO} () := IO.print (Json.render (Json.encode sample))

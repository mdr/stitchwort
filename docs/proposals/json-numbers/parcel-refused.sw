-- expect-error: E-INSTANCE-NONE
-- Sample for json-numbers.md, option (e): a `Nat` field whose author has not
-- chosen. There is no `Json.Codec Nat`, so the request the mark makes for the
-- field fails when the type is declared. parcel-safe.sw is the fixed version.
namespace ParcelRefused

import Std (List, Nat, SafeNat, Text)

type Json =
  | JNumber (number: Nat)
  | JText (text: Text)
  | JObject (fields: List (Text, Json))

interface Json.Codec (a: Type) = { encode: a → Json }

def Json.encode [auto codec: Json.Codec a] (x: a): Json := codec.encode x

instance safeNatJson: Json.Codec SafeNat := { encode = n => JNumber n.value }

-- @[json]
type Parcel = { id: SafeNat, grams: Nat }

instance Parcel.jsonCodec: Json.Codec Parcel :=
  { encode = p => JObject [("id", Json.encode p.id), ("grams", Json.encode p.grams)] }

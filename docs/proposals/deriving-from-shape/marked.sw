-- Experiment for deriving-from-shape.md, §5.2: a mark checked through
-- ordinary instances. Each instance below is written as the mark would
-- generate it: one request for a `Json.Codec` per field. marked-refused.sw
-- is the same with a field that has none.
namespace Marked

import Std (IO, List, Nat, Text)

type Json =
  | JNumber (number: Nat)
  | JText (text: Text)
  | JList (items: List Json)
  | JObject (fields: List (Text, Json))

--| The promise that values of `a` can be written as JSON.
interface Json.Codec (a: Type) = { encode: a → Json }

def Json.encode [auto codec: Json.Codec a] (x: a): Json := codec.encode x

instance natJson: Json.Codec Nat := { encode = n => JNumber n }

instance textJson: Json.Codec Text := { encode = t => JText t }

instance listJson [auto codec: Json.Codec a]: Json.Codec (List a) := { encode = xs => JList (xs.map codec.encode) }

-- @[json]
type Booking = { postcode: Text, grams: Nat }

instance Booking.jsonCodec: Json.Codec Booking :=
  { encode = b => JObject [("postcode", Json.encode b.postcode), ("grams", Json.encode b.grams)] }

-- @[json], with a parameter: the instance asks for the parameter's
type Page (a: Type) = { items: List a, next: Nat }

instance Page.jsonCodec [auto codec: Json.Codec a]: Json.Codec (Page a) :=
  { encode = p => JObject [("items", Json.encode p.items), ("next", Json.encode p.next)] }

test "a page of bookings" :=
  Json.encode ({ items = [{ postcode = "EH1 1AA", grams = 1200 }], next = 2 }: Page Booking)
    == JObject [
      ("items", JList [JObject [("postcode", JText "EH1 1AA"), ("grams", JNumber 1200)]]),
      ("next", JNumber 2)
    ]

def main(): {IO} () := IO.print "ok"

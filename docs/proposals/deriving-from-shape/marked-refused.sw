-- expect-error: E-INSTANCE-NONE
-- marked.sw with a type that must not be marked: `Route` holds a function.
-- The request for its field's `Json.Codec` finds no instance.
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

-- @[json]
type Route = { path: Text, handler: Nat → Nat }

instance Route.jsonCodec: Json.Codec Route :=
  { encode = r => JObject [("path", Json.encode r.path), ("handler", Json.encode r.handler)] }

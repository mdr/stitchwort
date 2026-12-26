-- Three outside shapes written as codec values by hand today (SW-8610): a
-- number that comes quoted or not, an id that may come expanded, and one
-- thing where a list was meant. Run: stitchwort run docs/proposals/json-mapping/either.sw
namespace Probe

import Std (IO, Json, List, Nat, Option, Result, SafeNat, Text)
import Std.Json (JText)

-- Reads `1250` and `"1250"`; writes `1250`.
type Count = { value: SafeNat }

instance Count.json: Json.Codec Count :=
  Json.Codec.via [inner := Json.instJsonCodec] (count => Json.encode count.value) (json =>
    let digits := match json with
      | JText text => (Json.parse text).toOption.getOrElse json
      | other => other
    (Json.decode digits: Result SafeNat Json.Error).map (value => { value })
      |> .mapError (_ => "expected a whole number, in quotes or not, found ${json.brief}"))

@[json]
type Customer = { id: Text, email: Option Text }

-- Reads `"cus_1"` and `{"id":"cus_1",…}`; writes whichever it holds.
type CustomerRef = | Id (id: Text) | Expanded (customer: Customer)

instance CustomerRef.json: Json.Codec CustomerRef :=
  Json.Codec.via
    [inner := Json.instJsonCodec]
    (match
      | Id id => JText id
      | Expanded customer => Json.encode customer)
    (match
      | JText id => Ok (Id id)
      | json => (Json.decode json: Result Customer Json.Error).map Expanded |> .mapError (.message))

@[json]
type Charge = { amount: Count, customer: CustomerRef }

def show (text: Text): {IO} () := match (Json.decodeText text: Result Charge Json.Error) with
  | Ok charge => IO.print "ok: ${Json.encodeText charge}    outline: ${Json.outline Charge}"
  | Err error => IO.print error.message

def main(): {IO} () :=
  show "{\"amount\":1250,\"customer\":\"cus_1\"}"
  show "{\"amount\":\"1250\",\"customer\":{\"id\":\"cus_1\",\"email\":null,\"object\":\"customer\"}}"
  show "{\"amount\":\"12.50\",\"customer\":\"cus_1\"}"
  show "{\"amount\":1250,\"customer\":{\"email\":\"a@example.org\"}}"

-- Outside shapes that need no annotation today (SW-8610): an envelope as a
-- type with a parameter, an id that the caller asked to have expanded, a
-- wrapper read from the same object as its contents, keys that are no
-- names; and one that is refused, `null` where a list has a default. Run:
-- stitchwort run docs/proposals/json-mapping/shapes.sw
namespace Probe

import Std (IO, Json, List, Option, Result, SafeNat, Text)

@[json]
type Page (item: Type) = {
  data: List item,
  @[json.name "has_more"] hasMore: Bool
}

@[json]
type Customer = { id: Text, email: Option Text }

-- `Charge Text` where the id comes, `Charge Customer` where the call asked
-- for `expand[]=customer`.
@[json]
type Charge (customer: Type) = { id: Text, customer: customer }

-- Slack's wrapper is in the same object as the answer: read the object twice.
@[json]
type Outcome = { ok: Bool, error: Option Text }

@[json]
type Channel = { id: Text, name: Text }

@[json]
type Found = { channel: Channel }

def slack (text: Text): Result Found Text :=
  (Json.parse text).mapError (.message)
    |> .flatMap (json =>
      match (Json.decode json: Result Outcome Json.Error) with
        | Ok { ok = True, error = _ } => (Json.decode json: Result Found Json.Error).mapError (.message)
        | Ok { ok = False, error } => Err (error.getOrElse "refused")
        | Err error => Err error.message)

@[json]
type Rain = {
  @[json.name "1h"] lastHour: Option Text,
  @[json.name "@type"] kind: Option Text
}

@[json]
type Issue = { title: Text, labels: List Text := [] }

def said [auto codec: Json.Codec a] (result: Result a Json.Error): Text := match result with
  | Ok value => "ok: ${Json.encodeText value}"
  | Err error => error.message

def main(): {IO} () :=
  IO.print
    (said
      (Json.decodeText
          "{\"object\":\"list\",\"data\":[{\"id\":\"ch_1\",\"customer\":\"cus_1\"}],\"has_more\":true}": Result
        (Page (Charge Text))
        Json.Error))
  IO.print
    (said
      (Json.decodeText
          "{\"data\":[{\"id\":\"ch_1\",\"customer\":{\"id\":\"cus_1\",\"email\":null}}],\"has_more\":false}": Result
        (Page (Charge Customer))
        Json.Error))
  IO.print "${(slack "{\"ok\":true,\"channel\":{\"id\":\"C123456\",\"name\":\"general\"}}").map (.channel.name)}"
  IO.print "${(slack "{\"ok\":false,\"error\":\"channel_not_found\"}").map (.channel.name)}"
  IO.print (said (Json.decodeText "{\"1h\":\"3.16\",\"@type\":\"rain\"}": Result Rain Json.Error))
  IO.print (said (Json.decodeText "{\"title\":\"a\"}": Result Issue Json.Error))
  IO.print (said (Json.decodeText "{\"title\":\"a\",\"labels\":null}": Result Issue Json.Error))

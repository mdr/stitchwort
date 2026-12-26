-- `@[json.names "…"]` writes every name of a type marked `@[json]` in one
-- style: its fields' keys, its constructors' words or tags. `@[json.name "…"]`
-- on one of them is written exactly as given.

import Std (Http, Json, Option, Result, SafeNat, Text)

@[json, json.names "snake_case"]
type Issue = {
  number: SafeNat,
  stateReason: Option Reason,
  @[json.name "htmlURL"] page: Text,
  userID: SafeNat,
  line1: Text := "",
  viaHTTPServer: Text := "",
  type_: Text := "bug"
}

@[json, json.names "snake_case"]
type Reason = | Completed | NotPlanned | @[json.name "Re-opened"] Reopened

def text: Text :=
  "{\"number\":1347,\"state_reason\":\"not_planned\",\"htmlURL\":\"https://example.com/1\",\"user_id\":1,\"line1\":\"\",\"via_http_server\":\"\",\"type\":\"bug\"}"

test "every key and word is in the style, but one that is named" :=
  (Json.decodeText text: Result Issue Json.Error).map Json.encodeText == Ok text
    ∧ [Completed, NotPlanned, Reopened].map Json.encodeText == ["\"completed\"", "\"not_planned\"", "\"Re-opened\""]

test "a message has the names as written" :=
  (Json.decodeText "{\"number\":1,\"state_reason\":\"NotPlanned\",\"htmlURL\":\"\",\"user_id\":1}": Result Issue
      Json.Error).mapError
    (.message)
    == Err "state_reason: expected \"completed\", \"not_planned\" or \"Re-opened\", found \"NotPlanned\""
    ∧ (Json.decodeText "{\"number\":1,\"htmlURL\":\"\",\"userID\":1}": Result Issue Json.Error).mapError (.message)
      == Err "missing field \"user_id\""

-- Where words split: at each capital, but a run of capitals is one word;
-- digits stay with the word before them; an underscore or prime at the end
-- is dropped.
@[json, json.names "SCREAMING_SNAKE_CASE"]
type Association = | FirstTimeContributor | Member | HTTPServer2 | None_

@[json, json.names "camelCase"]
type Camel = | FirstTime | HTTPServer

@[json, json.names "PascalCase"]
type Pascal = { firstTime: Text, userID: Text, last4: Text }

@[json, json.names "kebab-case"]
type Kebab = | FirstTime | HTTPServer

test "each style" :=
  Json.outline Association == "\"FIRST_TIME_CONTRIBUTOR\" | \"MEMBER\" | \"HTTP_SERVER2\" | \"NONE\""
    ∧ Json.outline Camel == "\"firstTime\" | \"httpServer\""
    ∧ Json.outline Pascal == "{FirstTime: Text, UserId: Text, Last4: Text}"
    ∧ Json.outline Kebab == "\"first-time\" | \"http-server\""

-- The tag's key is as it is written, and the names of a type inside the type
-- are that type's own.
@[json]
type Money = { minorUnits: SafeNat }

@[json, json.tag "eventType", json.names "snake_case"]
type Event = | CardCharged (paidAmount: Money) | RefundSent

test "tags and their fields are in the style; the tag's key and a type inside are not" :=
  [CardCharged { minorUnits = 5 }, RefundSent].map Json.encodeText
    == ["{\"eventType\":\"card_charged\",\"paid_amount\":{\"minorUnits\":5}}", "{\"eventType\":\"refund_sent\"}"]

--| A style changes no law: every reason is read back.
theorem Reason.faithful: Json.IsFaithful Reason := { whole = byComputing, fits = (scope => cases), back = cases }

test "an OpenAPI document has the names as written" :=
  (Http.OpenApi.schema (Json.shapeOf Reason)).toText
    == "{\"type\":\"string\",\"title\":\"Reason\",\"enum\":[\"completed\",\"not_planned\",\"Re-opened\"]}"

-- `@[json.other]` on one constructor, whose one field is a `Text`, of a type
-- marked `@[json]`: it holds any word or tag that no other constructor has,
-- and is written as that. Without it an unknown one is refused.

import Std (Http, Json, List, Option, Result, Text)
import Std.Json (JObject)

@[json, json.names "snake_case"]
type Reason = | Completed | NotPlanned | @[json.other] Other (word: Text)

def Reason.read (text: Text): Result Reason Text := (Json.decodeText text).mapError (.message)

test "an unknown word is kept, whatever the style, and written as it is" :=
  ["\"completed\"", "\"not_planned\"", "\"movedElsewhere\"", "\"\""].map Reason.read
    == [Ok Completed, Ok NotPlanned, Ok (Other "movedElsewhere"), Ok (Other "")]
    ∧ [Completed, Other "movedElsewhere"].map Json.encodeText == ["\"completed\"", "\"movedElsewhere\""]

test "it takes no other JSON, and says so" :=
  ["7", "null", "{\"tag\":\"completed\"}"].map Reason.read
    == [
      Err "expected text, found 7",
      Err "expected text, found null",
      Err "expected text, found {\"tag\":\"completed\"}"
    ]

test "a kept word that is a known one is written as it is, and read as the known constructor" :=
  Json.encodeText (Other "completed") == "\"completed\"" ∧ Reason.read "\"completed\"" == Ok Completed

--| Every reason is read back, but for a kept word that is a known one. So
--| `Json.IsFaithful Reason`, which asks it of every value, isn't true.
theorem Reason.readBack ∀ (reason: Reason)
    (unknown: ∀ (word: Text) => reason = Other word → word ∉ ["completed", "not_planned"]):
    Json.decode (Json.encode reason) = Ok reason :=
  match reason with
    | Completed | NotPlanned => byComputing
    | Other word =>
      rewrite List.lookupNone [("completed", Completed), ("not_planned", NotPlanned)] word (unknown word byComputing)

-- Inside other types.
@[json]
type Issue = {
  reason: Option Reason,
  before: List Reason := [],
  now: Reason := Completed
}

test "in an option, a list and as a default" :=
  let text := "{\"reason\":\"spam\",\"before\":[\"completed\",\"lost\"],\"now\":\"completed\"}"
  (Json.decodeText text: Result Issue Json.Error).map Json.encodeText == Ok text
    ∧ (Json.decodeText "{\"before\":[1]}": Result Issue Json.Error).mapError (.message)
      == Err "before[0]: expected text, found 1"
    ∧ Json.outline Issue
      == "{reason?: (\"completed\" | \"not_planned\" | Text), before?: [\"completed\" | \"not_planned\" | Text], now?: (\"completed\" | \"not_planned\" | Text)}"

-- A type written as objects: an object whose tag isn't known is read as the
-- constructor, with its tag, and its other entries are dropped. The
-- constructor may stand anywhere, and its own name is a tag like any other.
@[json, json.tag "type"]
type Source =
  | @[json.other] Unlisted (tag: Text)
  | @[json.name "card"] Card (last4: Text)
  | @[json.name "Unlisted"] Named
  | @[json.name "all"] All (sources: List Source)

def Source.read (text: Text): Result Source Text := (Json.decodeText text).mapError (.message)

test "an object with an unknown tag keeps the tag alone" :=
  Source.read "{\"type\":\"wallet\",\"email\":\"a@example.com\"}" == Ok (Unlisted "wallet")
    ∧ Json.encodeText (Unlisted "wallet") == "{\"type\":\"wallet\"}"
    ∧ Source.read "{\"type\":\"card\",\"last4\":\"4242\"}" == Ok (Card "4242")
    ∧ Source.read "{\"type\":\"Unlisted\"}" == Ok Named
    ∧ Source.read "{\"type\":\"all\",\"sources\":[{\"type\":\"x\"},{\"type\":\"card\",\"last4\":\"1\"}]}"
      == Ok (All [Unlisted "x", Card "1"])

test "a known tag is still held to its fields, and a tag must be there and be text" :=
  ["{\"type\":\"card\"}", "{\"last4\":\"1\"}", "{\"type\":5}"].map Source.read
    == [Err "missing field \"last4\"", Err "missing field \"type\"", Err "type: expected text, found 5"]

--| A kept tag is read back, unless it is a known one.
theorem Source.unlistedReadBack ∀ (tag: Text)
    (unknown: tag ∉ ["card", "Unlisted", "all"]):
    Json.decode (Json.encode (Unlisted tag)) = Ok (Unlisted tag) :=
  let card: ("card" == tag) = False := same => unknown (Inl same)
  let named: ("Unlisted" == tag) = False := same => unknown (Inr (Inl same))
  let all: ("all" == tag) = False := same => unknown (Inr (Inr (Inl same)))
  rewrite card, named, all

test "the form, to pin in a test" :=
  Json.outline Source == "Source = _ {type: Text} | card {last4: Text} | Unlisted | all {sources: [Source]}"

-- With the tag's key named, a type without other fields is an object too.
@[json, json.tag "state"]
type Lamp = | On | @[json.other] Unknown (state: Text)

test "a type that names the key for its tag is an object" :=
  [On, Unknown "dim"].map Json.encodeText == ["{\"state\":\"On\"}", "{\"state\":\"dim\"}"]

test "an OpenAPI document doesn't close the list" :=
  (Http.OpenApi.schema (Json.shapeOf Reason)).toText
    == "{\"type\":\"string\",\"title\":\"Reason\",\"examples\":[\"completed\",\"not_planned\"]}"
    ∧ (JObject (Http.OpenApi.schemas (Json.shapeOf Lamp))).toText
      == "{\"Lamp\":{\"oneOf\":[{\"type\":\"object\",\"properties\":{\"state\":{\"const\":\"On\"}},\"required\":[\"state\"]},{\"type\":\"object\",\"properties\":{\"state\":{\"type\":\"string\",\"not\":{\"enum\":[\"On\"]}}},\"required\":[\"state\"]}]}}"

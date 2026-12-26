import Std (Bool, Instant, Json, List, Nat, Option, Result, SafeNat, Text)

@[json]
type Weight = { grams: SafeNat, ok: 0 < grams.value ∧ grams.value ≤ 30000 }

@[json]
type Parcel = {
  @[json.name "post_code"] postcode: Text,
  weight: Weight,
  fragile: Bool := False,
  note: Option Text
}

@[json]
type Speed = | @[json.name "express"] Express | @[json.name "standard"] Standard

@[json, json.names "snake_case"]
type Delay = | BadWeather | NoDriver | @[json.other] Other (word: Text)

@[json, json.tag "kind"]
type Event =
  | @[json.name "booked"] Booked (parcel: Parcel)
  | Collected (depot: Text)
  | Counted (@[json.text] parcels: Nat)

@[json]
type Scan = {
  @[json.as Json.seconds] at: Instant,
  @[json.either] shelf: SafeNat
}

def read (body: Text): Result Event Json.Error := Json.decodeText body

test "written" :=
  Json.encodeText (Collected "Lairg") == "{\"kind\":\"Collected\",\"depot\":\"Lairg\"}"
    ∧ Json.encodeText (Counted 18446744073709551616) == "{\"kind\":\"Counted\",\"parcels\":\"18446744073709551616\"}"

test "one of a few words" :=
  Json.encodeText Express == "\"express\""
    ∧ (Json.decodeText "\"slow\"": Result Speed Json.Error).mapError (.message)
      == Err "expected \"express\" or \"standard\", found \"slow\""

test "names in one style, and a word that isn't known" :=
  [BadWeather, Other "strike"].map Json.encodeText == ["\"bad_weather\"", "\"strike\""]
    ∧ (Json.decodeText "\"strike\"": Result Delay Json.Error) == Ok (Other "strike")

test "read, with the default and the proof found again" :=
  (read "{\"kind\":\"booked\",\"parcel\":{\"post_code\":\"IV27 4AA\",\"weight\":{\"grams\":250}}}").map Json.encodeText
    == Ok "{\"kind\":\"booked\",\"parcel\":{\"post_code\":\"IV27 4AA\",\"weight\":{\"grams\":250},\"fragile\":false}}"

test "a time in seconds, and a number in quotes or not" :=
  (Json.decodeText "{\"at\":1680800504,\"shelf\":\"12\"}": Result Scan Json.Error).map Json.encodeText
    == Ok "{\"at\":1680800504,\"shelf\":12}"

test "what is wrong, and where" :=
  ((read "{\"kind\":\"booked\",\"parcel\":{\"post_code\":7,\"weight\":{\"grams\":250}}}").map Json.encodeText).mapError
    (.message)
    == Err "parcel.post_code: expected text, found 7"

test "the form, to pin in a test" :=
  Json.outline Parcel == "{post_code: Text, weight: {grams: SafeNat}, fragile?: Bool, note?: Text}"

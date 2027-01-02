import Described.Data (DText)
import Described.Shape (SWords, SOpenWords)

-- A type with a `Spelling` in JSON: a string, one of its words, or a key of
-- an object.

--| The description of a type whose values are written as their words. What
--| is refused is told the words there are.
def Spelling.described (spelling: Spelling a): Described a := {
  shape = SWords None spelling.words,
  toData = x => DText (spelling.word x),
  fromData = match
    | DText text => (spelling.read text).toResult (Json.notWord spelling.words text)
    | _ => Described.notA "one of ${Spelling.listed spelling.words}"
}

--| The codec that writes a value as its word. For JSON alone `@[json]` on the
--| type does as much, with the constructor's name or its `@[json.name "…"]`
--| for the word; a spelling's words are also a column's, a key's or a query
--| parameter's:
--|
--|   import Std (Json, Spelling)
--|
--|   type Role = | Owner | Editor
--|
--|   def Role.spelling: Spelling Role := Spelling.of (match | Owner => "owner" | Editor => "editor")
--|
--|   instance Role.json: Json.Codec Role := Role.spelling.json
--|
--|   test "JSON" := Json.encodeText Owner == "\"owner\""
--|
--| Any other text is refused with the words there are: `role: expected
--| "owner" or "editor", found "boss"`. Every value is read back
--| ([`Spelling.jsonFaithful`]), and an OpenAPI document lists the words as
--| the schema's `enum`.
def Spelling.json (spelling: Spelling a): Json.Codec a := { described = spelling.described }

--| Every value is read back from its word in JSON.
theorem Spelling.jsonFaithful ∀ [a: Type] (spelling: Spelling a): Json.Faithful a spelling.json :=
  { whole = byComputing, fits = (scope x => byComputing), back = (x => rewrite spelling.readWord x) }

--| [`Spelling.jsonFaithful`], as text.
theorem Spelling.jsonFaithfulAsText ∀ [a: Type] (spelling: Spelling a): Json.FaithfulAsText a spelling.json :=
  spelling.jsonFaithful.asText byComputing

--| The key that writes a value as its word, so that a map keyed by the type
--| is an object with the words as its keys, `{"owner":3,"editor":1}`. With
--| `Role` and its spelling as at [`Spelling.json`]:
--|
--|   import Std (Json, Map, Nat, SafeNat, Spelling)
--|
--|   instance Role.jsonKey: Json.Key Role := Role.spelling.jsonKey
--|
--|   @[json]
--|   type Seats = { most: Map Role SafeNat }
--|
--| Any other key is refused with the words there are: `most: the key "boss"
--| isn't "owner" or "editor"`. Every key is read back
--| ([`Spelling.jsonFaithfulKey`]), and so is a map by them
--| ([`Json.faithfulMap`]). An OpenAPI document lists the words as the map's
--| `propertyNames`, and they are the keys that are read
--| ([`Spelling.jsonKeyReads`]). Not every word need be there: for one value for each word,
--| use a record.
def Spelling.jsonKey (spelling: Spelling a): Json.Key a := {
  toText = spelling.word,
  fromText = text =>
    (spelling.read text).toResult "the key \"${text.showingDirection}\" isn't ${Spelling.listed spelling.words}",
  shape = SWords None spelling.words
}

--| Every value is read back from its word as a key.
theorem Spelling.jsonFaithfulKey ∀ [a: Type] (spelling: Spelling a): Json.FaithfulKey a spelling.jsonKey :=
  { back = (x => rewrite spelling.readWord x) }

--| The words that the key's shape lists are the texts it reads, and no
--| others.
theorem Spelling.jsonKeyReads ∀ [a: Type] (spelling: Spelling a) (text: Text):
    text ∈ spelling.words ↔ (spelling.jsonKey.fromText text).isOk :=
  {
    forward = (listed =>
      match List.memMapElim spelling.word text spelling.values listed with
        | Witness x (_, same) => rewrite <- same, spelling.jsonFaithfulKey.back x),
    backward = (reads =>
      match found: spelling.read text with
        | Some x =>
          let (_, among) := List.findSome spelling.values (x => spelling.word x == text) x found
          rewrite <- spelling.wordOfRead text x found then List.memMapIntro spelling.values x among spelling.word)
  }

--| The word of a value of a type that `@[json]` writes as words.
def Json.word [auto codec: Json.Codec a] (x: a): Text := (codec.described.toData x).word

--| The known values of a type that `@[json]` writes as words and that has a
--| constructor for any other (`@[json.other]`), in the type's order. None for
--| any other type.
def Json.knownWords (a: Type) [auto codec: Json.Codec a]: List a := match codec.described.shape with
  | SOpenWords _ words => words.filterMap (word => (codec.described.fromData (DText word)).toOption)
  | _ => []

--| The spelling of a type marked `@[json]` whose words may grow, with the
--| words that it has in JSON. The first argument is the constructor marked
--| `@[json.other]`, and the second is always `cases`:
--|
--|   import Std (Json, Spelling, Sql)
--|
--|   @[json, json.names "snake_case"]
--|   type Status = | Pending | Succeeded | @[json.other] Other (word: Text)
--|
--|   def Status.spelling: Spelling.Open Status := Json.openSpelling Other cases
--|
--|   instance Status.stored: Sql.Stored Status := Status.spelling.stored
--|
--|   test "a word" := Status.spelling.word Succeeded == "succeeded"
--|
--| So the type is a column ([`Spelling.Open.stored`]) and a query parameter
--| ([`Http.Hole.openSpelled`]), and `Status.spelling.word` gives the word to
--| show. It is a key of a map already, by its mark. `rest`, that a value
--| that isn't known is an `other`, is what `cases` proves; for a type without
--| `@[json.other]`, or one written as objects (`@[json.tag "…"]`), it can't,
--| and [`Spelling.of`] or [`Spelling.Open.of`] takes the words from a function.
def Json.openSpelling [a: Type] [auto codec: Json.Codec a] (other: Text → a)
    (rest: ∀ (x: a) (unlisted: x ∉ Json.knownWords a) => x = other (Json.word x)) [auto same: DecEq a]
    [auto kept: Spelling.Open.Keeps (text => Json.word (other text))]
    [auto apart: Spelling.Open.faults Json.word (Json.knownWords a) = []]:
    Spelling.Open a :=
  Spelling.Open.of (Json.knownWords a) Json.word other rest

type Json.Tests.Light = | Red | Amber | Green

def Json.Tests.Light.spelling: Spelling Json.Tests.Light :=
  Spelling.of (match
    | Json.Tests.Light.Red => "red"
    | Json.Tests.Light.Amber => "amber"
    | Json.Tests.Light.Green => "green")

test "Spelling.json: a value is its word, and anything else is refused with the words there are" :=
  let codec := Json.Tests.Light.spelling.json
  let read := (text: Text) => (Json.decodeText [codec := codec] text).mapError (.message)
  Json.encodeText [codec := codec] Json.Tests.Light.Amber == "\"amber\""
    ∧ read "\"amber\"" == Ok Json.Tests.Light.Amber
    ∧ read "\"Amber\"" == Err "expected \"red\", \"amber\" or \"green\", found \"Amber\""
    ∧ read "7" == Err "expected \"red\", \"amber\" or \"green\", found 7"
    ∧ read "null" == Err "expected \"red\", \"amber\" or \"green\", found null"

test "Spelling.json: the outline lists the words" :=
  let codec := Json.Tests.Light.spelling.json
  Json.outline Json.Tests.Light [codec := codec] == "\"red\" | \"amber\" | \"green\""
    ∧ Json.outline (Option Json.Tests.Light) [codec := Option.instJsonCodec [codec := codec]]
      == "(\"red\" | \"amber\" | \"green\")?"

instance Json.Tests.Light.jsonKey: Json.Key Json.Tests.Light := Json.Tests.Light.spelling.jsonKey

test "Spelling.jsonKey: a map's keys are the words, and anything else is refused with the words there are" :=
  let timing: Map Json.Tests.Light Text :=
    Map.fromList [(Json.Tests.Light.Green, "long"), (Json.Tests.Light.Red, "short")]
  let read := (text: Text) => (Json.decodeText text: Result (Map Json.Tests.Light Text) Json.Error)
  Json.encodeText timing == "{\"red\":\"short\",\"green\":\"long\"}"
    ∧ (read (Json.encodeText timing)).map .toList == Ok timing.toList
    ∧ (read "{\"red\":\"short\",\"Green\":\"long\"}").mapError (.message)
      == Err "the key \"Green\" isn't \"red\", \"amber\" or \"green\""

test "Spelling.jsonKey: the outline says which keys a map has" :=
  Json.outline (Map Json.Tests.Light Text) == "{(\"red\" | \"amber\" | \"green\"): Text}"
    ∧ Json.outline (Map SafeNat Bool) == "{\"Nat\": Bool}"

--| A map by such a key is read back.
theorem Json.Tests.Light.mapFaithful: Json.Faithful (Map Json.Tests.Light Text) Map.instJsonCodec :=
  Json.faithfulMap Json.Tests.Light.spelling.jsonFaithfulKey Json.faithfulText

@[json, json.names "snake_case"]
type Json.Tests.Delay =
  | BadWeather
  | NoDriver
  | @[json.other] Other (word: Text)

def Json.Tests.Delay.spelling: Spelling.Open Json.Tests.Delay := Json.openSpelling Json.Tests.Delay.Other cases

test "Json.openSpelling: the words are the JSON's, and any other is kept" :=
  let spelling := Json.Tests.Delay.spelling
  spelling.words == ["bad_weather", "no_driver"]
    ∧ ["no_driver", "strike"].map spelling.read == [Json.Tests.Delay.NoDriver, Json.Tests.Delay.Other "strike"]
    ∧ [Json.Tests.Delay.NoDriver, Json.Tests.Delay.Other "strike"].map spelling.word == ["no_driver", "strike"]

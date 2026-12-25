import Described.Data (DText)
import Described.Shape (SWords)

-- A type with a `Spelling` in JSON: a string, one of its words, or a key of
-- an object.

--| The description of a type whose values are written as their words. What
--| is refused is told the words there are.
def Spelling.described (spelling: Spelling a): Described a := {
  shape = SWords spelling.words,
  toData = x => DText (spelling.word x),
  fromData = match
    | DText text =>
      (spelling.read text).toResult
        (Described.Refusal.of "expected ${Spelling.listed spelling.words}, found ${(JText text).brief}")
    | _ => Described.notA "one of ${Spelling.listed spelling.words}"
}

--| The codec that writes a value as its word, `"owner"`, where `@[json]` on
--| the type would write `{"tag":"Owner"}`:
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
--| is an object with the words as its keys, `{"owner":3,"editor":1}`:
--|
--|   import Std (Json, Map, Nat, SafeNat, Spelling)
--|
--|   type Role = | Owner | Editor
--|
--|   def Role.spelling: Spelling Role := Spelling.of (match | Owner => "owner" | Editor => "editor")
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
  shape = SWords spelling.words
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
          rewrite <- spelling.wordOfRead text x found then List.memMap spelling.values x among spelling.word
        | None => cases)
  }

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

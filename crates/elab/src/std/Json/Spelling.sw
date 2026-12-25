import Described.Data (DText)
import Described.Shape (SWords)

-- A type with a `Spelling` in JSON: a string, one of its words.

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

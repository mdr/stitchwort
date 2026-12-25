import Json.Patch (LeftOut, Null, Value)

-- Tests of the types for a PATCH's fields: `Json.Patch`, `Json.Replace`.

type Json.Tests.Place = { street: Text, city: Option Text }

type Json.Tests.Contact = {
  name: Text,
  email: Option Text,
  place: Option Json.Tests.Place
}

@[json]
type Json.Tests.PlaceBody = { street: Text, city: Option Text }

@[json]
type Json.Tests.ContactPatch = {
  name: Json.Replace Text,
  email: Json.Patch Text,
  place: Json.Patch Json.Tests.PlaceBody
}

--| The same with defaults, which say what a key left out means already.
@[json]
type Json.Tests.PatchWithDefaults = {
  name: Json.Replace Text := Json.Replace.LeftOut,
  email: Json.Patch Text := LeftOut
}

def Json.Tests.readPatch (text: Text): Result Json.Tests.ContactPatch Text :=
  (Json.decodeText text: Result Json.Tests.ContactPatch Json.Error).mapError .message

def Json.Tests.unchanged: Json.Tests.ContactPatch := { name = Json.Replace.LeftOut, email = LeftOut, place = LeftOut }

test "Json.Patch: a key left out, null and a value are three things" :=
  Json.Tests.readPatch "{}" == Ok Json.Tests.unchanged
    ∧ Json.Tests.readPatch "{\"email\":null}" == Ok { Json.Tests.unchanged | email = Null }
    ∧ Json.Tests.readPatch "{\"email\":\"a@b.org\"}" == Ok { Json.Tests.unchanged | email = Value "a@b.org" }

test "Json.Patch: a value of the wrong type is refused, with its place" :=
  Json.Tests.readPatch "{\"email\":3}" == Err "email: expected text, found 3"

test "Json.Patch: a nested record" :=
  Json.Tests.readPatch "{\"place\":null}" == Ok { Json.Tests.unchanged | place = Null }
    ∧ Json.Tests.readPatch "{\"place\":{\"street\":\"Elm\"}}"
      == Ok { Json.Tests.unchanged | place = Value { street = "Elm", city = None } }
    ∧ Json.Tests.readPatch "{\"place\":{\"street\":null}}" == Err "place.street: expected text, found null"

test "Json.Replace: a value or no key, and null is refused by the field's name" :=
  Json.Tests.readPatch "{\"name\":\"Bea\"}" == Ok { Json.Tests.unchanged | name = Json.Replace.Value "Bea" }
    ∧ Json.Tests.readPatch "{\"name\":null}" == Err "name: null isn't a value here: leave the key out to change nothing"
    ∧ Json.Tests.readPatch "{\"name\":3}" == Err "name: expected text, found 3"

test "Json.Patch: a key left out is written as no key" :=
  Json.encodeText Json.Tests.unchanged == "{}"
    ∧ Json.encodeText { Json.Tests.unchanged | name = Json.Replace.Value "Bea", email = Null }
      == "{\"name\":\"Bea\",\"email\":null}"

test "Json.Patch: the default LeftOut changes nothing in the JSON" :=
  let read := (text: Text) => (Json.decodeText text: Result Json.Tests.PatchWithDefaults Json.Error)
  read "{}" == Ok {}
    ∧ read "{\"email\":null}" == Ok { email = Null }
    ∧ read "{\"email\":\"x\",\"name\":\"y\"}" == Ok { email = Value "x", name = Json.Replace.Value "y" }
    ∧ Json.encodeText ({ email = Value "x" }: Json.Tests.PatchWithDefaults) == "{\"email\":\"x\"}"

test "Json.Patch: applied to a record's fields" :=
  [LeftOut, Null, Value "new"].map (.on (Some "old")) == [Some "old", None, Some "new"]
    ∧ [LeftOut, Null, Value "new"].map (.on None) == [None, None, Some "new"]
    ∧ [Json.Replace.LeftOut, Json.Replace.Value "new"].map (.on "old") == ["old", "new"]

test "Json.Patch: the outline and the OpenAPI document say that the key may be left out" :=
  Json.outline Json.Tests.PatchWithDefaults == "{name?: Text?, email?: Text?}"
    ∧ (JObject (Http.OpenApi.schemas (Json.shapeOf Json.Tests.PatchWithDefaults))).toText
      == "{\"Json.Tests.PatchWithDefaults\":{\"type\":\"object\",\"properties\":{\"name\":{\"anyOf\":[{\"anyOf\":[{\"type\":\"string\"},{\"type\":\"null\"}]},{\"type\":\"null\"}]},\"email\":{\"anyOf\":[{\"anyOf\":[{\"type\":\"string\"},{\"type\":\"null\"}]},{\"type\":\"null\"}]}},\"required\":[]}}"

--| Every value of a record of patches is read back from its JSON.
theorem Json.Tests.patchReadBack ∀ (patch: Json.Tests.PatchWithDefaults): Json.decode (Json.encode patch) = Ok patch :=
  match patch with
    | { name, email } =>
      let fits: Json.fits Described.Scope.empty (Json.shapeOf Json.Tests.PatchWithDefaults) (Json.dataOf patch) :=
        match name, email with
          | Json.Replace.LeftOut | Json.Replace.Value _, LeftOut | Null | Value _ => byComputing
      let back: Json.valueOf (Json.dataOf patch) = Ok patch := match name, email with
        | Json.Replace.LeftOut | Json.Replace.Value _, LeftOut | Null | Value _ => byComputing
      Json.decodeEncode patch fits back

-- A type marked `@[json]` whose constructors all have no fields is text in
-- JSON: the constructor's name, or its `@[json.name "…"]`. One that names the
-- key for its tag, `@[json.tag "…"]`, is an object, as a type with a field in
-- any constructor is.

import Std (Http, Json, List, Map, Option, Result, SafeNat, Spelling, Sql, Text)
import Std.Http (Path, Route)
import Std.Http.Method (Post)

@[json]
type Status = | @[json.name "paid"] Paid | @[json.name "open"] Open | Void

def Status.read (text: Text): Result Status Text := (Json.decodeText text).mapError (.message)

test "a value is its word" :=
  [Paid, Open, Void].map Json.encodeText == ["\"paid\"", "\"open\"", "\"Void\""]
    ∧ ["\"paid\"", "\"open\"", "\"Void\""].map Status.read == [Ok Paid, Ok Open, Ok Void]

test "anything else is refused with the words there are" :=
  ["\"payed\"", "\"Paid\"", "7", "null", "{\"tag\":\"paid\"}"].map Status.read
    == [
      Err "expected \"paid\", \"open\" or \"Void\", found \"payed\"",
      Err "expected \"paid\", \"open\" or \"Void\", found \"Paid\"",
      Err "expected \"paid\", \"open\" or \"Void\", found 7",
      Err "expected \"paid\", \"open\" or \"Void\", found null",
      Err "expected \"paid\", \"open\" or \"Void\", found {\"tag\":\"paid\"}"
    ]

--| Every status is read back.
theorem Status.faithful: Json.IsFaithful Status := { whole = byComputing, fits = (scope => cases), back = cases }

--| And from its text.
theorem Status.textReadBack ∀ (status: Status): Json.decodeText (Json.encodeText status) = Ok status :=
  Status.faithful.textReadBack status byComputing byComputing byComputing

--| And so is a record that holds one.
theorem Bill.faithful: Json.IsFaithful Bill := {
  whole = byComputing,
  fits = (scope bill => rewrite Status.faithful.fits (scope.inside (Json.shapeOf Bill)) bill.status),
  back = (bill => rewrite Status.faithful.back bill.status)
}

@[json]
type Bill = { status: Status }

-- Inside other types.
@[json]
type Invoice = {
  id: SafeNat,
  status: Status,
  before: Option Status,
  history: List Status := [],
  after: Status := Open,
  byDay: Map Text Status
}

def Invoice.reread (text: Text): Result Text Text :=
  (Json.decodeText text: Result Invoice Json.Error).map Json.encodeText |> .mapError (.message)

test "in a field, an option, a list, a map's values, and as a default" :=
  Invoice.reread
      "{\"id\":1,\"status\":\"paid\",\"before\":\"open\",\"history\":[\"open\",\"Void\"],\"byDay\":{\"mon\":\"paid\"}}"
    == Ok
        "{\"id\":1,\"status\":\"paid\",\"before\":\"open\",\"history\":[\"open\",\"Void\"],\"after\":\"open\",\"byDay\":{\"mon\":\"paid\"}}"
    ∧ Invoice.reread "{\"id\":1,\"status\":\"Void\",\"before\":null,\"byDay\":{}}"
      == Ok "{\"id\":1,\"status\":\"Void\",\"history\":[],\"after\":\"open\",\"byDay\":{}}"

test "a refusal says where" :=
  Invoice.reread "{\"id\":1,\"status\":\"payed\",\"byDay\":{}}"
    == Err "status: expected \"paid\", \"open\" or \"Void\", found \"payed\""
    ∧ Invoice.reread "{\"id\":1,\"status\":true,\"byDay\":{}}"
      == Err "status: expected \"paid\", \"open\" or \"Void\", found true"
    ∧ Invoice.reread "{\"id\":1,\"status\":\"paid\",\"history\":[\"open\",\"shut\"],\"byDay\":{}}"
      == Err "history[1]: expected \"paid\", \"open\" or \"Void\", found \"shut\""
    ∧ Invoice.reread "{\"id\":1,\"status\":\"paid\",\"byDay\":{\"mon\":\"shut\"}}"
      == Err "byDay.mon: expected \"paid\", \"open\" or \"Void\", found \"shut\""

test "the form, to pin in a test" :=
  Json.outline Invoice
    == "{id: SafeNat, status: (\"paid\" | \"open\" | \"Void\"), before?: (\"paid\" | \"open\" | \"Void\"), history?: [\"paid\" | \"open\" | \"Void\"], after?: (\"paid\" | \"open\" | \"Void\"), byDay: {Text: (\"paid\" | \"open\" | \"Void\")}}"

-- An object, since the key for the tag is named.
@[json, json.tag "state"]
type Lamp = | @[json.name "on"] On | Off

theorem Lamp.faithful: Json.IsFaithful Lamp := {
  whole = byComputing,
  fits = (scope =>
    match
      | On => byComputing
      | Off => byComputing),
  back = cases
}

test "a type that names the key for its tag is an object" :=
  [On, Off].map Json.encodeText == ["{\"state\":\"on\"}", "{\"state\":\"Off\"}"]
    ∧ (Json.decodeText "{\"state\":\"on\"}": Result Lamp Json.Error) == Ok On
    ∧ (Json.decodeText "\"on\"": Result Lamp Json.Error).mapError (.message) == Err "expected an object, found \"on\""

-- One field, a proof even, in one constructor makes the type an object.
@[json]
type Visit = | Booked | Done (minutes: SafeNat)

test "a type with a field in any constructor is an object" :=
  [Booked, Done 5].map Json.encodeText == ["{\"tag\":\"Booked\"}", "{\"tag\":\"Done\",\"minutes\":5}"]

-- One constructor, and a type with a parameter.
@[json]
type Only = | Only

@[json]
type Mode (of: Type) = | Fast | Slow

test "one word, and a parameter that no field uses" :=
  Json.encodeText Only.Only == "\"Only\""
    ∧ (Json.decodeText "\"Other\"": Result Only Json.Error).mapError (.message)
      == Err "expected \"Only\", found \"Other\""
    ∧ Json.encodeText (Slow: Mode SafeNat) == "\"Slow\""
    ∧ (Json.decodeText "\"Fast\"": Result (Mode SafeNat) Json.Error).map Json.encodeText == Ok "\"Fast\""

-- Many words: a message shows eight.
@[json]
type Month =
  | Jan
  | Feb
  | Mar
  | Apr
  | May
  | Jun
  | Jul
  | Aug
  | Sep
  | Oct
  | Nov
  | Dec

test "a message shows eight of the words" :=
  (Json.decodeText "\"Smarch\"": Result Month Json.Error).mapError (.message)
    == Err
        "expected \"Jan\", \"Feb\", \"Mar\", \"Apr\", \"May\", \"Jun\", \"Jul\", \"Aug\" or one of 4 more, found \"Smarch\""

-- A whole body, and a whole answer.
def routes: Http.Routes e :=
  [Route.on Post (Path.from "next" |> .body Status) (status => Http.ok (if status == Open then Paid else status))]

test "a request's body and an answer" :=
  routes.answer (Http.Test.post "/next" Open) == Http.ok Paid
    ∧ (routes.answer (Http.Test.postText "/next" "\"shut\"")).status.code == 400

test "an OpenAPI document has the words as an enum" :=
  (Http.OpenApi.schema (Json.shapeOf Status)).toText
    == "{\"type\":\"string\",\"title\":\"Status\",\"enum\":[\"paid\",\"open\",\"Void\"]}"
    ∧ (Http.OpenApi.schema (Json.shapeOf (List Status))).toText
      == "{\"type\":\"array\",\"items\":{\"type\":\"string\",\"title\":\"Status\",\"enum\":[\"paid\",\"open\",\"Void\"]}}"

-- A column's words come from a spelling, whatever JSON's are.
@[json]
type Size = | Small | Large

def Size.spelling: Spelling Size :=
  Spelling.of (match
    | Small => "s"
    | Large => "l")

instance Size.stored: Sql.Stored Size := Size.spelling.stored

@[json, sql]
type Shirt = { id: SafeNat, size: Size }

test "the mark's word in JSON, and the spelling's elsewhere" :=
  Json.encodeText ({ id = 1, size = Large }: Shirt) == "{\"id\":1,\"size\":\"Large\"}" ∧ Size.spelling.word Large == "l"

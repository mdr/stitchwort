-- `@[json.as VALUE]` on a field names the codec it is written with, and
-- `@[json.either]` reads a whole number in quotes or not.
import Std (Http, Instant, Int, Json, List, Map, Nat, Option, Result, SafeInt, SafeNat, Sql, Text)

-- A codec of the program's own, for a type that has none.
type Level = | Low | High

def Level.number: Json.Codec Level :=
  Json.Codec.via
    [inner := SafeNat.instJsonCodec]
    (match
      | Low => 0
      | High => 1)
    (number =>
      match number.value with
        | 0 => Ok Low
        | 1 => Ok High
        | _ => Err "a level is 0 or 1")

@[json]
type Event = {
  @[json.as Json.seconds] created: Instant,
  @[json.as Json.millis] updated: Option Instant,
  @[json.as Json.seconds] seen: List Instant := [],
  @[json.as Json.seconds] days: Map Text (List Instant) := Map.empty,
  @[json.as Level.number] level: Level,
  plain: Option Instant
}

def Event.first: Event := {
  created = Instant.ofSeconds 1680800504,
  updated = Some (Instant.ofMillis 1680800504123),
  seen = [Instant.ofSeconds 0, Instant.ofSeconds (-5)],
  days = Map.empty.insert "mon" [Instant.ofSeconds 7],
  level = High,
  plain = Some (Instant.ofSeconds 0)
}

def Event.written: Text :=
  "{\"created\":1680800504,\"updated\":1680800504123,\"seen\":[0,-5],\"days\":{\"mon\":[7]},\"level\":1,\"plain\":\"1970-01-01T00:00:00Z\"}"

test "a time in seconds, in an option, a list and a map's values, beside one as its text" :=
  Json.encodeText Event.first == Event.written ∧ Json.decodeText Event.written == Ok Event.first

def Event.problem (text: Text): Text := match (Json.decodeText text: Result Event Json.Error) with
  | Ok _ => "read"
  | Err error => error.message

test "what is wrong, and where" :=
  ["{\"created\":\"2026-12-24T14:08:01Z\",\"level\":0}", "{\"created\":1.5,\"level\":0}",
        "{\"created\":1,\"seen\":[1,null],\"level\":0}", "{\"created\":1,\"level\":2}",
        "{\"created\":1,\"level\":0,\"plain\":1303479228}"].map Event.problem
    == ["created: expected a whole number of seconds since 1970, found \"2026-12-24T14:08:01Z\"",
      "created: expected a whole number of seconds since 1970, found 1.5",
      "seen[1]: expected a whole number of seconds since 1970, found null", "level: a level is 0 or 1",
      "plain: expected a moment such as \"2026-12-24T14:08:01Z\" (six decimals at most), found 1303479228"]

-- What the seconds leave out is lost, so the law has a condition.
@[json]
type Payment = { id: Text, @[json.as Json.seconds] created: Instant }

test "the part of a second is left out" :=
  let payment: Payment := { id = "a", created = Instant.ofMillis 1500 }
  Json.decode (Json.encode payment) == Ok { payment | created = Instant.ofSeconds 1 }

theorem Payment.readBack ∀ (payment: Payment)
    (whole: Instant.ofSeconds payment.created.toSeconds = payment.created):
    Json.decode (Json.encode payment) = Ok payment :=
  Json.decodeEncode payment byComputing (rewrite whole)

-- A codec that is faithful leaves the type's law without one.
@[json]
type Alarm = {
  @[json.as Level.number] level: Level,
  @[json.either] room: SafeNat
}

theorem Alarm.faithful: Json.IsFaithful Alarm := {
  whole = byComputing,
  fits = (scope => match | { level = (Low | High), room } => rewrite room.fits),
  back = match | { level = (Low | High), room } => rewrite SafeNat.ofNatOfValue room
}

-- In quotes or not.
@[json]
type Job = {
  @[json.either] retries: SafeNat,
  @[json.either] shift: SafeInt := 0,
  @[json.text, json.either] id: Nat,
  @[json.digits, json.either] total: Option Int,
  @[json.either] sizes: List SafeNat := []
}

theorem Job.faithful: Json.IsFaithful Job :=
  let sizes := Json.faithfulList Json.faithfulEitherSafeNat
  let total := Json.faithfulOption Json.faithfulEitherIntDigits
  {
    whole = byComputing,
    fits = (scope job =>
      let inner := scope.inside (Json.shapeOf Job)
      rewrite job.retries.fits, job.shift.fits, total.fits inner job.total, sizes.fits inner job.sizes),
    back = (job =>
      rewrite SafeNat.ofNatOfValue job.retries,
          SafeInt.ofIntOfValue job.shift,
          total.back job.total,
          sizes.back job.sizes)
  }

def Job.first: Job := { retries = 3, id = 9007199254740993, total = Some (-4), sizes = [1, 2] }

test "read as a number or in quotes, and written as without the annotation" :=
  let written := "{\"retries\":3,\"shift\":0,\"id\":\"9007199254740993\",\"total\":-4,\"sizes\":[1,2]}"
  Json.encodeText Job.first == written
    ∧ Json.decodeText written == Ok Job.first
    ∧ Json.decodeText "{\"retries\":\"3\",\"id\":9007199254740993,\"total\":\"-4\",\"sizes\":[\"1\",2]}" == Ok Job.first

def Job.problem (text: Text): Text := match (Json.decodeText text: Result Job Json.Error) with
  | Ok _ => "read"
  | Err error => error.message

test "what is no whole number is refused in either form" :=
  ["{\"retries\":\"12.50\",\"id\":1}", "{\"retries\":\"03\",\"id\":1}", "{\"retries\":true,\"id\":1}",
        "{\"retries\":\"9007199254740992\",\"id\":1}", "{\"retries\":1.5,\"id\":1}"].map Job.problem
    == ["retries: expected a whole number, in quotes or not, found \"12.50\"",
      "retries: expected a whole number, in quotes or not, found \"03\"",
      "retries: expected a whole number, in quotes or not, found true",
      "retries: 9007199254740992 is over 9007199254740991", "retries: expected a whole number, found 1.5"]

test "the forms, to pin in a test" :=
  Json.outline Payment == "{id: Text, created: Int(seconds since 1970)}"
    ∧ Json.outline Alarm == "{level: SafeNat, room: (SafeNat | \"SafeNat\")}"
    ∧ Json.outline Job
      == "{retries: (SafeNat | \"SafeNat\"), shift?: (SafeInt | \"SafeInt\"), id: (\"Nat\" | Nat), total?: (Int | \"Int\"), sizes?: [SafeNat | \"SafeNat\"]}"

def openApi (codec: Json.Codec a): Text := (Http.OpenApi.schema (Json.shapeOf a)).toText

test "an OpenAPI document says what a number counts, and both forms of one read either way" :=
  [openApi Json.seconds, openApi Json.millis, openApi Json.eitherText, openApi Json.eitherSafeInt]
    == ["{\"type\":\"integer\",\"format\":\"unixtime\",\"description\":\"A whole number of seconds since 1970\"}",
      "{\"type\":\"integer\",\"description\":\"A whole number of milliseconds since 1970\"}",
      "{\"anyOf\":[{\"type\":\"string\",\"pattern\":\"^(0|[1-9][0-9]*)$\"},{\"type\":\"integer\",\"minimum\":0}]}",
      "{\"anyOf\":[{\"type\":\"integer\",\"minimum\":-9007199254740991,\"maximum\":9007199254740991},{\"type\":\"string\",\"pattern\":\"^(0|-?[1-9][0-9]*)$\"}]}"]

-- A field that holds the type itself can have a codec of its own, made
-- below from another type's. In a type with parameters, the rest of the
-- fields ask for the parameter's codec as before.
@[json]
type Folder (label: Type) = {
  name: label,
  @[json.as Json.seconds] made: Option Instant,
  inside: List (Folder label) := [],
  @[json.as Shelf.word] shelf: Shelf
}

type Shelf = | Numbered (number: Nat)

def Shelf.word: Json.Codec Shelf :=
  Json.Codec.via [inner := Json.text] (match | Numbered number => number) (number => Ok (Numbered number))

def Folder.first: Folder Text := {
  name = "a",
  made = None,
  inside = [{ name = "b", made = Some (Instant.ofSeconds 1), shelf = Numbered 2 }],
  shelf = Numbered 1
}

test "in a type that holds itself, with a parameter" :=
  let written :=
    "{\"name\":\"a\",\"inside\":[{\"name\":\"b\",\"made\":1,\"inside\":[],\"shelf\":\"2\"}],\"shelf\":\"1\"}"
  Json.encodeText Folder.first == written ∧ Json.decodeText written == Ok Folder.first

-- In a marked type's parameter; a default is read as itself, though the
-- codec would lose part of it.
@[json]
type Page (item: Type) = { data: List item, more: Option item }

@[json]
type Log = {
  @[json.as Json.seconds] seen: Page Instant,
  plain: Page Instant,
  @[json.as Json.seconds] since: Instant := Instant.ofMillis 1500
}

test "in a parameter, beside the same type without it" :=
  Json.outline Log
    == "{seen: {data: [Int(seconds since 1970)], more?: Int(seconds since 1970)}, plain: {data: [Text(date-time)], more?: Text(date-time)}, since?: Int(seconds since 1970)}"

test "a default that the codec can't write" :=
  let none := "{\"seen\":{\"data\":[]},\"plain\":{\"data\":[]}}"
  (Json.decodeText none: Result Log Json.Error).map (.since) == Ok (Instant.ofMillis 1500)

-- A table's columns are what they are without the annotations.
@[json, sql]
type Visit = {
  id: Text,
  @[json.as Json.seconds] at: Instant,
  @[json.either] room: SafeNat
}

type Clinic = { visits: List Visit }

def Visits.table: Sql.Table Clinic Visit := Sql.table .visits (key := .id)

theorem Visits.columns: Visits.table
      = Sql.table .visits
        (key := .id)
        [columns := Sql.Shape.of (id at room => { id, at, room })
          |> .with (.id)
          |> .with (.at)
          |> .with (.room)
          |> .columns] :=
  byComputing

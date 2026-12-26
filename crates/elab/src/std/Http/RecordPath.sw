import Http.Method (Get, Post)
import Http.Fit (Fits, Refused)

--| Paths whose holes go into a record of the program's own, each tied to
--| its field by name: for an address with several parameters, where the
--| pairs a [`Http.Path`] nests are hard to read, and two parameters of one
--| type can change places unseen.
--|
--|   import Std (Http, Nat, Option, Text)
--|   import Std.Http (Hole, Path, Route)
--|   import Std.Http.Method (Get)
--|
--|   type ListAsk = { team: Nat, part: Option Text, limit: Option Nat, skip: Option Nat }
--|
--|   def Paths.list: Path ListAsk :=
--|     Path.of (team part limit skip => { team, part, limit, skip })
--|       |> .at "teams"
--|       |> .hole .team (Hole.nat "id")
--|       |> .at "contacts"
--|       |> .query .part (Hole.text "q")
--|       |> .query .limit (Hole.nat "limit")
--|       |> .query .skip (Hole.nat "skip")
--|       |> .path
--|
--|   def routes: Http.Routes e := [
--|     Route.on Get Paths.list (ask => Http.ok "team ${ask.team}, ${ask.limit.getOrElse 20} at most")
--|   ]
--|
--|   test "a link is written from the record, and read back as it" :=
--|     let ask: ListAsk := { team = 3, part = None, limit = Some 5, skip = None }
--|     Paths.list.link ask == "/teams/3/contacts?limit=5" ∧ Paths.list.parse "/teams/3/contacts?limit=5" == Some ask
--|
--| [`Http.Path.of`] starts one on the function that makes the record, which
--| takes the fields in the order the holes come. `.at`, `.hole`, `.query`,
--| `.queryAll` and `.body` are a path's own ([`Http.Path.hole`]), with the hole's
--| field before the hole, `.with` puts what a path made elsewhere holds
--| into a field, and `.path` ends it. What comes out is a [`Http.Path`] of
--| the record like any other: a route's handler takes the record, a link is
--| written from one, and a listing, [`Http.Routes.hidden`] and
--| [`Http.OpenApi.document`] see the same segments and parameters as for
--| the path that holds pairs.
--|
--| None of these compiles: a hole left out (the error names its field), a
--| hole read as another type than its field's, and two fields in another
--| order in the function than in the holes ([`Http.RecordPath.Whole`]).

--| A path being given its holes, each of them a field of `row`: `f` is
--| what they have made so far, a function from the values of the holes
--| still to come, and in the end `row` itself, when
--| [`Http.RecordPath.path`] makes it a [`Http.Path`]. `again` is the
--| record made from another's own fields, taken as the holes are.
type Http.RecordPath (row: Type) (f: Type) = {
  shape: List Http.Segment,
  queryHoles: List Http.QueryHole,
  bodyKind: Option Described.Shape,
  bodyIsForm: Bool := False,
  read: Http.Request → List Text → Http.Fit (f, List Text),
  refusesBadly: ∀ (request: Http.Request) (segments: List Text) (error: Http.ApiError) (refused: read request segments
    = Refused error) => error.status = Http.Status.badRequest,
  print: row → Http.Request → Http.Request,
  again: row → f,
  hides: List Text := []
}

--| That a record made again from its own fields is the record: each hole's
--| value goes where a link takes it from. Two holes of one type whose
--| fields the function given to [`Http.Path.of`] has the other way round
--| break it, and the error shows them: `{ r | limit = r.skip, skip = r.limit }`.
type Http.RecordPath.Whole (row: Type) (again: row → row): Prop = {
  same: ∀ (r: row) => again r = r
}

--| Finds a [`Http.RecordPath.Whole`] by comparing the record made with the
--| one it is made from.
instance Http.RecordPath.decWhole: Decidable (Http.RecordPath.Whole row (r => r)) :=
  { holds = True, sound = yes => { same = r => byComputing }, complete = given => byComputing }

--| Starts a path that holds a record, at `/`: `make` takes the holes'
--| values in the order they come and gives the record,
--| `Path.of (team limit => { team, limit })`.
def Http.Path.of (make: f): Http.RecordPath row f := {
  shape = [],
  queryHoles = [],
  bodyKind = None,
  read = request segments => Fits (make, segments),
  refusesBadly = request segments error refused => cases,
  print = r request => request,
  again = r => make
}

--| What `path` holds, as the field `of`, after what is there already: for
--| a path that is used elsewhere too,
--| `Path.of (team limit => { team, limit }) |> .with .team Paths.contacts`.
--| `.hole`, `.query` and `.body` are this with a path of one hole.
def Http.RecordPath.with (record: Http.RecordPath row (a → f)) (of: FieldOf row a) (path: Http.Path a):
    Http.RecordPath row f :=
  {
    shape = record.shape ++ path.shape,
    queryHoles = record.queryHoles ++ path.queryHoles,
    bodyKind = record.bodyKind.orElse path.bodyKind,
    bodyIsForm = if record.bodyKind.isSome then record.bodyIsForm else path.bodyIsForm,
    read = Http.Path.readsJoined record.read path.read (make value => make value),
    refusesBadly = Http.Path.readsJoinedRefusesBadly record.read path.read
      (make value => make value)
      record.refusesBadly
      path.refusesBadly,
    print = r request => path.print (of.get r) (record.print r request),
    hides = record.hides ++ path.hides,
    again = r => record.again r (of.get r)
  }

--| One more fixed segment: `|> .at "teams"`.
def Http.RecordPath.at (record: Http.RecordPath row f) (segment: Text)
    [auto whole: Http.Link.segmentFaults segment = []]:
    Http.RecordPath row f :=
  let fixed := (Http.Path.from segment).path
  { record |
    shape = record.shape ++ fixed.shape,
    read = Http.Path.readsJoined record.read fixed.read (make _ => make),
    refusesBadly = Http.Path.readsJoinedRefusesBadly record.read fixed.read
      (make _ => make)
      record.refusesBadly
      fixed.refusesBadly,
    print = r request => fixed.print () (record.print r request)
  }

--| One more segment, read by `hole` into the field `of`:
--| `|> .hole .team (Hole.nat "id")`. A segment that doesn't read is not
--| this path's address (a 404).
def Http.RecordPath.hole (record: Http.RecordPath row (a → f)) (of: FieldOf row a) (hole: Http.Hole a):
    Http.RecordPath row f :=
  record.with of (Http.Path.ofHole hole)

--| A query parameter that may be absent, read by `hole` into the field
--| `of`, an `Option`: `|> .query .limit (Hole.nat "limit")`. One that is
--| there and doesn't read is a 400, `bad_query`.
def Http.RecordPath.query (record: Http.RecordPath row (Option a → f)) (of: FieldOf row (Option a)) (hole: Http.Hole a):
    Http.RecordPath row f :=
  record.with of (Http.Path.ofQuery hole)

--| A query parameter that may be given any number of times, read by `hole`
--| into the field `of`, a `List`: `|> .queryAll .states (Hole.spelled "state" State.spelling)`.
--| With none the list is empty; one that doesn't read is a 400,
--| `bad_query`.
def Http.RecordPath.queryAll (record: Http.RecordPath row (List a → f)) (of: FieldOf row (List a)) (hole: Http.Hole a):
    Http.RecordPath row f :=
  record.with of (Http.Path.ofQueries hole)

--| The request's JSON body, read into the field `of` as that field's type,
--| last: `|> .body .contact`. A body that doesn't read is a 400,
--| `bad_body`.
def Http.RecordPath.body (record: Http.RecordPath row (a → f)) (of: FieldOf row a) [auto codec: Json.Codec a]:
    Http.RecordPath row f :=
  record.with of (Http.Path.ofBody a)

--| The body as a form's fields ([`Http.FixedPath.form`]), into the field
--| `of`, last: `|> .form .fields`.
def Http.RecordPath.form (record: Http.RecordPath row (List (Text, Text) → f)) (of: FieldOf row (List (Text, Text))):
    Http.RecordPath row f :=
  record.with of Http.Path.ofForm

--| The path of the record, once every field has its hole. `whole` is found
--| by computing ([`Http.RecordPath.Whole`]).
def Http.RecordPath.path (record: Http.RecordPath row row)
    [auto whole: Http.RecordPath.Whole row record.again]:
    Http.Path row :=
  {
    shape = record.shape,
    queryHoles = record.queryHoles,
    bodyKind = record.bodyKind,
    bodyIsForm = record.bodyIsForm,
    read = record.read,
    refusesBadly = record.refusesBadly,
    print = record.print,
    hides = record.hides
  }

type Http.Tests.Page = {
  team: Nat,
  stage: Option Http.Tests.Stage,
  limit: Option Nat,
  skip: Option Nat
}

def Http.Tests.Paths.teams: Http.Path Nat := Http.Path.from "teams" |> .hole (Http.Hole.nat "id") |> .at "parcels"

def Http.Tests.Paths.page: Http.Path Http.Tests.Page :=
  Http.Path.of (team stage limit skip => { team, stage, limit, skip })
    |> .at "teams"
    |> .hole .team (Http.Hole.nat "id")
    |> .at "parcels"
    |> .query .stage Http.Tests.stage
    |> .query .limit (Http.Hole.nat "limit")
    |> .query .skip (Http.Hole.nat "skip")
    |> .path

--| The same address, its values in pairs.
def Http.Tests.Paths.pagePairs: Http.Path (((Nat, Option Http.Tests.Stage), Option Nat), Option Nat) :=
  Http.Tests.Paths.teams |> .query Http.Tests.stage |> .query (Http.Hole.nat "limit") |> .query (Http.Hole.nat "skip")

type Http.Tests.Booking = {
  team: Nat,
  notify: Option Bool,
  ask: Http.Tests.Ask
}

def Http.Tests.Paths.booking: Http.Path Http.Tests.Booking :=
  Http.Path.of (team notify ask => { team, notify, ask })
    |> .with .team Http.Tests.Paths.teams
    |> .query .notify (Http.Hole.bool "notify")
    |> .body .ask
    |> .path

def Http.Tests.recordRoutes: Http.Routes e := [
  Http.Route.on Get Http.Tests.Paths.page (page =>
    Http.ok "team ${page.team}: ${page.limit.getOrElse 20} after ${page.skip.getOrElse 0}"),
  Http.Route.on Post Http.Tests.Paths.booking (booking => Http.ok "team ${booking.team} to ${booking.ask.postcode}")
]

def Http.Tests.byRecord: Http.Routes e := [Http.Route.on Get Http.Tests.Paths.page (_ => Http.noContent)]

def Http.Tests.byPairs: Http.Routes e := [Http.Route.on Get Http.Tests.Paths.pagePairs (_ => Http.noContent)]

test "RecordPath: a link is written from the record and reads back as it" :=
  let full: Http.Tests.Page := { team = 3, stage = Some Http.Tests.Stage.Booked, limit = Some 5, skip = Some 10 }
  let bare: Http.Tests.Page := { team = 3, stage = None, limit = None, skip = None }
  [full, bare, { bare | limit = Some 5 }, { bare | skip = Some 5 }].map Http.Tests.Paths.page.link
    == ["/teams/3/parcels?status=booked&limit=5&skip=10", "/teams/3/parcels", "/teams/3/parcels?limit=5",
      "/teams/3/parcels?skip=5"]
    ∧ [full, bare, { bare | limit = Some 5 }, { bare | skip = Some 5 }].all (page =>
      Http.Tests.Paths.page.parse (Http.Tests.Paths.page.link page) == Some page)
test "RecordPath: the handler takes the record, and what doesn't read is refused as for any path" :=
  [
    Http.Test.get "/teams/3/parcels?skip=10&limit=5",
    Http.Test.get "/teams/3/parcels",
    Http.Test.get "/teams/three/parcels",
    Http.Test.get "/teams/3",
    Http.Test.get "/teams/3/parcels/7",
    Http.Test.get "/teams/3/parcels?limit=few"
  ].map
    (request =>
      let response := Http.Tests.recordRoutes.answer request
      (response.status.code, Http.Tests.bodyText response))
    == [
      (200, "\"team 3: 5 after 10\""),
      (200, "\"team 3: 20 after 0\""),
      (404, Http.Tests.refusal "no_such_route" "nothing here"),
      (404, Http.Tests.refusal "no_such_route" "nothing here"),
      (404, Http.Tests.refusal "no_such_route" "nothing here"),
      (400, Http.Tests.refusal "bad_query" "limit: expected a whole number, got 'few'")
    ]
type Http.Tests.Search = { stages: List Http.Tests.Stage, limit: Option Nat }

test "RecordPath: a field may hold every value of a parameter given several times" :=
  let path: Http.Path Http.Tests.Search :=
    Http.Path.of (stages limit => { stages, limit })
      |> .at "parcels"
      |> .queryAll .stages Http.Tests.stage
      |> .query .limit (Http.Hole.nat "limit")
      |> .path
  let both: Http.Tests.Search := { stages = [Http.Tests.Stage.Booked, Http.Tests.Stage.Delivered], limit = Some 5 }
  path.link both == "/parcels?status=booked&status=delivered&limit=5"
    ∧ path.parse (path.link both) == Some both
    ∧ path.parse "/parcels" == Some { stages = [], limit = None }
    ∧ path.parse "/parcels?status=booked&status=lost" == None
test "RecordPath: a field may hold what another path does, and the body" :=
  let booking: Http.Tests.Booking := { team = 3, notify = Some True, ask = { postcode = "EH1 1AA", grams = 1200 } }
  let answer := Http.Tests.recordRoutes.answer (Http.Test.to Post Http.Tests.Paths.booking booking)
  (Http.Tests.bodyText answer, Http.Tests.Paths.booking.link booking)
    == ("\"team 3 to EH1 1AA\"", "/teams/3/parcels?notify=true")
    ∧ (Http.Tests.recordRoutes.answer (Http.Test.postText "/teams/3/parcels" "{")).status.code == 400
test "RecordPath: a listing and a description of the service are those of the path that holds pairs" :=
  Http.Tests.byRecord.describe == ["GET /teams/{id: Nat}/parcels ?status: Stage ?limit: Nat ?skip: Nat"]
    ∧ Http.Tests.byRecord.describe == Http.Tests.byPairs.describe
    ∧ (Http.OpenApi.document "Parcels" "1" Http.Tests.byRecord).toText
      == (Http.OpenApi.document "Parcels" "1" Http.Tests.byPairs).toText
test "RecordPath: a route hidden by one with a record is found, and one with a record that is hidden" :=
  [
    [..Http.Tests.byRecord, ..Http.Tests.byPairs],
    [..Http.Tests.byPairs, ..Http.Tests.byRecord],
    Http.Tests.byRecord
  ].map
    (routes => (Http.Routes.hidden routes).length)
    == [1, 1, 0]

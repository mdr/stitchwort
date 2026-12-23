-- microservices/layered.sw (the parcel service: a controller over a service,
-- fakes, two tests) with its `main` taken off and, below the line "Routes,
-- three ways", its controller's routes written in the three styles of
-- docs/proposals/http.md §5, each run against the same requests. Everything
-- above that line is layered.sw unchanged.
namespace HttpRoutes

import Std (Empty, IO, Fail, List, Map, Nat, Option, State, Text)

-- JSON: what a library would give

type Json =
  | JNull
  | JBool (bool: Bool)
  | JNumber (number: Nat)
  | JText (text: Text)
  | JList (items: List Json)
  | JObject (fields: List (Text, Json))

def Json.render: Json → Text
  | JNull => "null"
  | JBool b => if b then "true" else "false"
  | JNumber n => "${n}"
  | JText t => "\"${t}\""
  | JList items => "[" ++ (Json.renderItems items |> Text.join ',') ++ "]"
  | JObject fields => "{" ++ (Json.renderFields fields |> Text.join ',') ++ "}"

def Json.renderItems: List Json → List Text
  | [] => []
  | [item, ..rest] => [Json.render item, ..Json.renderItems rest]

def Json.renderFields: List (Text, Json) → List Text
  | [] => []
  | [(name, value), ..rest] => ["\"${name}\":" ++ Json.render value, ..Json.renderFields rest]

def Json.field (json: Json) (name: Text): {Fail} Json := match json with
  | JObject fields => (fields.lookup name).orFail "missing field '${name}'"
  | _ => Fail.fail "expected an object"

def Json.asNat: Json → {Fail} Nat
  | JNumber n => n
  | _ => Fail.fail "expected a number"

def Json.asText: Json → {Fail} Text
  | JText t => t
  | _ => Fail.fail "expected text"

-- HTTP: what a framework would give

type Method = | Get | Post

type Request = {
  method: Method,
  path: List Text,
  headers: List (Text, Text),
  body: Json
}

type Response = { status: Nat, body: Json }

-- The domain

type ParcelId = new Nat

type UserId = new Text

--| A weight a courier will take: over nothing, and at most 30 kg.
type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

theorem Weight.courierTakesIt ∀ (weight: Weight): weight.grams ≤ 30000 := weight.ok.right

def Weight.parse (grams: Nat): {Fail} Weight :=
  if h: 0 < grams ∧ grams ≤ 30000 then { grams, ok = h }
  else Fail.fail "a parcel weighs between 1 g and 30 kg, not ${grams} g"

type Parcel = { owner: UserId, postcode: Text, weight: Weight, pence: Nat }

def Parcel.toJson (parcel: Parcel): Json :=
  JObject [("postcode", JText parcel.postcode), ("grams", JNumber parcel.weight.grams), ("pence", JNumber parcel.pence)]

-- What the service may touch

ability Parcels where
  insert: Parcel → {Parcels} ParcelId
  find: ParcelId → {Parcels} Option Parcel

ability Courier where
  -- the price in pence, from the courier's own service
  quote: (Text, Weight) → {Courier} Result Nat Text

ability Log where
  info: (Text, List (Text, Json)) → {Log} ()

-- What a framework gives: stopping with a typed error

ability Throw (e: Type) where
  raise: e → {Throw e} Empty

def throw (error: e): {Throw e} a := Empty.absurd (Throw.raise error)

-- The service layer: knows nothing of HTTP, and uses JSON only for log fields

type ParcelError =
  | WeightRefused (grams: Nat)
  | CourierRefused (why: Text)
  | NoSuchParcel (id: ParcelId)

type Booking = { postcode: Text, grams: Nat }

def ParcelService.book (user: UserId) (booking: Booking): {Parcels, Courier, Log, Throw ParcelError} (ParcelId, Nat) :=
  let Ok weight := Fail.toResult (() => Weight.parse booking.grams) else throw (WeightRefused booking.grams)
  match Courier.quote (booking.postcode, weight) with
    | Err why => throw (CourierRefused why)
    | Ok pence =>
      let id := Parcels.insert { owner = user, postcode = booking.postcode, weight, pence }
      Log.info ("parcel booked", [("id", JNumber id.value), ("pence", JNumber pence)])
      (id, pence)

def ParcelService.show (user: UserId) (id: ParcelId): {Parcels, Throw ParcelError} Parcel :=
  let Some parcel := Parcels.find id else throw (NoSuchParcel id)
  if parcel.owner == user then parcel else throw (NoSuchParcel id)

-- The controller layer: routes, status codes, JSON

type ApiError = {
  status: Nat,
  code: Text,
  message: Text,
  details: List (Text, Json)
}

def ApiError.toResponse (error: ApiError): Response := {
  status = error.status,
  body = JObject [("code", JText error.code), ("message", JText error.message), ("details", JObject error.details)]
}

def ParcelError.toApi: ParcelError → ApiError
  | WeightRefused grams => {
    status = 422,
    code = "weight_refused",
    message = "a parcel weighs between 1 g and 30 kg",
    details = [("grams", JNumber grams)]
  }
  | CourierRefused why =>
    { status = 502, code = "courier_refused", message = "the courier won't take it", details = [("reason", JText why)] }
  | NoSuchParcel id =>
    { status = 404, code = "no_such_parcel", message = "no such parcel", details = [("id", JNumber id.value)] }

def notFound: ApiError := { status = 404, code = "no_such_route", message = "nothing here", details = [] }

def unauthorized: ApiError := { status = 401, code = "unauthorized", message = "who are you?", details = [] }

def badBody (why: Text): ApiError := { status = 400, code = "bad_body", message = why, details = [] }

def Booking.fromJson (body: Json): {Fail} Booking :=
  { postcode = (body.field "postcode").asText, grams = (body.field "grams").asNat }

def authenticate (tokens: Map Text UserId) (request: Request): {Throw ApiError} UserId :=
  let Some ("Bearer " ++ token) := request.headers.lookup "authorization" else throw unauthorized
  let Some user := tokens.get token else throw unauthorized
  user

--| Runs service code in a controller: its errors become the API's.
def calling (prog: () → {Throw ParcelError | e} a): {Throw ApiError | e} a :=
  handle prog() with
    | return result => result
    | Throw.raise error, _ => throw error.toApi

def ParcelController.book (tokens: Map Text UserId) (request: Request):
    {Parcels, Courier, Log, Throw ApiError} Response :=
  let user := authenticate tokens request
  let booking := Fail.recover (why => throw (badBody why)) (() => Booking.fromJson request.body)
  let (id, pence) := calling (() => ParcelService.book user booking)
  { status = 201, body = JObject [("id", JNumber id.value), ("pence", JNumber pence)] }

def ParcelController.show (tokens: Map Text UserId) (id: Text) (request: Request): {Parcels, Throw ApiError} Response :=
  let user := authenticate tokens request
  let Some n := id.toNat else throw notFound
  { status = 200, body = (calling (() => ParcelService.show user (ParcelId n))).toJson }

def routes (tokens: Map Text UserId) (request: Request): {Parcels, Courier, Log, Throw ApiError} Response :=
  match (request.method, request.path) with
    | (Post, ["parcels"]) => ParcelController.book tokens request
    | (Get, ["parcels", id]) => ParcelController.show tokens id request
    | _ => throw notFound

def serve (tokens: Map Text UserId) (request: Request): {Parcels, Courier, Log} Response :=
  handle routes tokens request with
    | return response => response
    | Throw.raise error, _ => error.toResponse

-- Fakes: the same service, run in memory

type World = { parcels: List Parcel, log: List Text }

def World.empty: World := { parcels = [], log = [] }

--| A parcel table kept in a list.
def parcelsInMemory (prog: () → {Parcels, State World | e} a): {State World | e} a :=
  handle prog() with
    | return result => result
    | Parcels.insert parcel, resume =>
      let id := (State.get ()).parcels.length
      State.modify (world => { world | parcels = world.parcels ++ [parcel] })
      resume (ParcelId id)
    | Parcels.find id, resume => resume ((State.get ()).parcels.get id.value)

--| A courier that charges a penny a gram and won't go to Rockall.
def fakeCourier (prog: () → {Courier | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Courier.quote parcel, resume =>
      let (postcode, weight) := parcel
      resume (if postcode == "ROCKALL" then Err "no service" else Ok weight.grams)

--| A log kept as lines.
def logInMemory (prog: () → {Log, State World | e} a): {State World | e} a :=
  handle prog() with
    | return result => result
    | Log.info entry, resume =>
      let (message, fields) := entry
      State.modify (world => { world | log = world.log ++ ["${message} ${(JObject fields).render}"] })
      resume ()

def inMemory (prog: () → {Parcels, Courier, Log} a): {State World} a :=
  logInMemory (() => parcelsInMemory (() => fakeCourier prog))

def tokens: Map Text UserId := Map.fromList [("s3cret", UserId "ada"), ("hunter2", UserId "grace")]

def post (token: Text) (body: Json): Request :=
  { method = Post, path = ["parcels"], headers = [("authorization", "Bearer ${token}")], body }

def get (token: Text) (path: List Text): Request :=
  { method = Get, path, headers = [("authorization", "Bearer ${token}")], body = JNull }

def parcelTo (postcode: Text) (grams: Nat): Json := JObject [("postcode", JText postcode), ("grams", JNumber grams)]

--| What a list of requests, sent in order to a fresh service, is answered with:
--| each status and body, and the log at the end.
def answers (requests: List Request): (List (Nat, Text), List Text) :=
  let (world, responses) :=
    State.run World.empty (() => requests.map (request => inMemory (() => serve tokens request)))
  (responses.map (response => (response.status, response.body.render)), world.log)

test "booked, then read back" :=
  (answers [post "s3cret" (parcelTo "EH1 1AA" 1200), get "s3cret" ["parcels", "0"]]).fst
    == [(201, "{\"id\":0,\"pence\":1200}"), (200, "{\"postcode\":\"EH1 1AA\",\"grams\":1200,\"pence\":1200}")]

test "errors are structured" :=
  (answers [
        post "s3cret" (parcelTo "EH1 1AA" 5000000),
        post "s3cret" (parcelTo "ROCKALL" 10),
        post "s3cret" JNull,
        get "x" ["parcels", "0"],
        get "hunter2" ["parcels", "7"]
      ]).fst.map .fst
    == [422, 502, 400, 401, 404]

-- Routes, three ways
--
-- Style 1, a `match` on the method and the path's segments, is `routes` above.

-- A computing endpoint, the first milestone's kind: no database, no courier.

--| A penny a gram, and half as much again north of Inverness.
def Quote.pence (postcode: Text) (weight: Weight): Nat :=
  if postcode.startsWith "IV" then weight.grams + weight.grams / 2 else weight.grams

def QuoteController.quote (request: Request): {Throw ApiError} Response :=
  let booking := Fail.recover (why => throw (badBody why)) (() => Booking.fromJson request.body)
  let Ok weight := Fail.toResult (() => Weight.parse booking.grams) else throw (WeightRefused booking.grams).toApi
  { status = 200, body = JObject [("pence", JNumber (Quote.pence booking.postcode weight))] }

-- Styles 2 and 3 share these: a path pattern whose holes have types, and a
-- route as a value.

type Segment = | Fixed (text: Text) | Typed (name: Text) (kind: Text)

--| How to read one path segment as an `a`, and what to call it in a listing.
type Hole (a: Type) = { name: Text, kind: Text, read: Text → Option a }

--| A path pattern. `f` is the handler it wants (a function of its holes'
--| values) and `h` what is left once they are all given.
type Path (f: Type) (h: Type) = {
  shape: List Segment,
  feed: f → List Text → Option (h, List Text)
}

def Path.root: Path h h := { shape = [], feed = handler segments => Some (handler, segments) }

def Path.at (path: Path f g) (name: Text): Path f g := {
  shape = path.shape ++ [Fixed name],
  feed = handler segments =>
    match path.feed handler segments with
      | Some (next, [segment, ..rest]) => if segment == name then Some (next, rest) else None
      | _ => None
}

def Path.hole (path: Path f (a → g)) (hole: Hole a): Path f g := {
  shape = path.shape ++ [Typed hole.name hole.kind],
  feed = handler segments =>
    match path.feed handler segments with
      | Some (next, [segment, ..rest]) => (hole.read segment).map (value => (next value, rest))
      | _ => None
}

def Method.name: Method → Text
  | Get => "GET"
  | Post => "POST"

def Method.same (a b: Method): Bool := a.name == b.name

--| One route: `run` gives the handler when the path fits.
type Route (h: Type) = {
  method: Method,
  shape: List Segment,
  run: List Text → Option h
}

def Route.on (method: Method) (path: Path f h) (handler: f): Route h := {
  method,
  shape = path.shape,
  run = segments =>
    match path.feed handler segments with
      | Some (found, []) => Some found
      | _ => None
}

type Found (h: Type) =
  | Handler (handler: h)
  | WrongMethod (allowed: List Method)
  | NoSuchPath

--| The first route that fits the method and path. When only the path fits,
--| the methods that would have: a 405 must list them (RFC 9110 §15.5.6).
def Routes.find (routes: List (Route h)) (method: Method) (path: List Text): Found h :=
  let onPath := routes.filterMap (route => (route.run path).map (handler => (route.method, handler)))
  match onPath.find (candidate => candidate.fst.same method) with
    | Some (_, handler) => Handler handler
    | None => if onPath.isEmpty then NoSuchPath else WrongMethod (onPath.map (.fst))

def Segment.shown: Segment → Text
  | Fixed text => text
  | Typed name kind => "{${name}: ${kind}}"

--| The routes as lines, `GET /parcels/{id: ParcelId}`: what a listing or an
--| OpenAPI description is printed from.
def Routes.describe (routes: List (Route h)): List Text :=
  routes.map (route => "${route.method.name} /" ++ (route.shape.map Segment.shown |> Text.join '/'))

-- Style 2: the pattern is text, as in Go's `"GET /parcels/{id}"`, and the
-- handler looks its holes up by name. Nothing ties the name in the pattern
-- to the name the handler asks for, or says what type the hole has.

def Pattern.segments (pattern: Text): List Segment :=
  (pattern.split '/').toList.filter (segment => ¬segment.isEmpty)
    |> .map (segment =>
      match segment.stripPrefix "{" with
        | Some name => Typed (name.stripSuffix "}" |> .getOr name) "Text"
        | None => Fixed segment)

--| The holes' texts by name, when the path fits the pattern.
def Pattern.fit: List Segment → List Text → Option (List (Text, Text))
  | [], [] => Some []
  | [Fixed text, ..shape], [segment, ..path] => if text == segment then Pattern.fit shape path else None
  | [Typed name _, ..shape], [segment, ..path] => (Pattern.fit shape path).map (found => [(name, segment), ..found])
  | _, _ => None

def Route.text (method: Method) (pattern: Text) (handler: List (Text, Text) → h): Route h :=
  { method, shape = Pattern.segments pattern, run = path => (Pattern.fit (Pattern.segments pattern) path).map handler }

def textRoutes (tokens: Map Text UserId): List (Route (Request → {Parcels, Courier, Log, Throw ApiError} Response)) := [
  Route.text Post "/quotes" (_ request => QuoteController.quote request),
  Route.text Post "/parcels" (_ request => ParcelController.book tokens request),
  Route.text Get "/parcels/{id}" (holes request => ParcelController.show tokens ((holes.lookup "id").getOr "") request)
]

-- Style 3: the pattern is a value whose type says what the handler takes.

-- The parcel service's routes as data

def parcelId: Hole ParcelId := { name = "id", kind = "ParcelId", read = text => text.toNat.map ParcelId }

--| `ParcelController.show` taking the id the route read, not text.
def ParcelController.showById (tokens: Map Text UserId) (id: ParcelId) (request: Request):
    {Parcels, Throw ApiError} Response :=
  let user := authenticate tokens request
  { status = 200, body = (calling (() => ParcelService.show user id)).toJson }

def methodNotAllowed (allowed: List Method): ApiError := {
  status = 405,
  code = "method_not_allowed",
  message = "try ${allowed.map Method.name |> Text.join ','}",
  details = []
}

def parcelRoutes (tokens: Map Text UserId): List (Route (Request → {Parcels, Courier, Log, Throw ApiError} Response)) :=
  [
    Route.on Post (Path.root |> .at "quotes") QuoteController.quote,
    Route.on Post (Path.root |> .at "parcels") (ParcelController.book tokens),
    Route.on Get (Path.root |> .at "parcels" |> .hole parcelId) (id request =>
      ParcelController.showById tokens id request)
  ]

def routedBy (routes: List (Route (Request → {Parcels, Courier, Log, Throw ApiError} Response))) (request: Request):
    {Parcels, Courier, Log, Throw ApiError} Response :=
  match Routes.find routes request.method request.path with
    | Handler handler => handler request
    | WrongMethod allowed => throw (methodNotAllowed allowed)
    | NoSuchPath => throw notFound

def serveBy (routes: List (Route (Request → {Parcels, Courier, Log, Throw ApiError} Response))) (request: Request):
    {Parcels, Courier, Log} Response :=
  handle routedBy routes request with
    | return response => response
    | Throw.raise error, _ => error.toResponse

def serveRouted (tokens: Map Text UserId) (request: Request): {Parcels, Courier, Log} Response :=
  serveBy (parcelRoutes tokens) request

def statuses (serving: Request → {Parcels, Courier, Log} Response) (requests: List Request): List Nat :=
  (State.run World.empty (() => requests.map (request => inMemory (() => serving request)))).snd.map (.status)

def sample: List Request := [
  post "s3cret" (parcelTo "EH1 1AA" 1200),
  get "s3cret" ["parcels", "0"],
  get "s3cret" ["parcels", "seven"],
  get "s3cret" ["nowhere"],
  post "s3cret" (parcelTo "ROCKALL" 10)
]

test "routes as data answer as the match does" := statuses (serveRouted tokens) sample == statuses (serve tokens) sample

test "the statuses" := statuses (serveRouted tokens) sample == [201, 200, 404, 404, 502]

test "a path that is there, with another method, is 405" :=
  statuses (serveRouted tokens) [get "s3cret" ["parcels"], get "s3cret" ["quotes"]] == [405, 405]

test "text patterns answer the same" := statuses (serveBy (textRoutes tokens)) sample == statuses (serve tokens) sample

test "the match can only say 404" := statuses (serve tokens) [get "s3cret" ["parcels"]] == [404]

test "a quote is computed" :=
  (State.run World.empty (() =>
    inMemory (() =>
      serveRouted tokens {
        method = Post,
        path = ["quotes"],
        headers = [],
        body = parcelTo "IV27 4AA" 1000
      }))).snd.body.render
    == "{\"pence\":1500}"

test "the routes, listed" :=
  Routes.describe (parcelRoutes tokens) == ["POST /quotes", "POST /parcels", "GET /parcels/{id: ParcelId}"]

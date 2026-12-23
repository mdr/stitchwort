-- Option (d) of ../host-abilities.md, working with today's compiler: the
-- service of ../microservices/layered.sw, unchanged down to its tests, with a
-- `main` whose abilities are performed by another process (sidecar.py: SQLite,
-- a clock, a courier and the request loop) over standard input and output.
-- Everything from "The door" down is new; the rest is layered.sw as it stands.
namespace Parcels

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

-- The door: one operation, text out and text back, performed by whoever holds
-- the other end of standard input and output.

ability Host where
  -- an operation's name and its arguments; the host's one-line answer
  call: (Text, List Text) → {Host} Text

--| Performs each call by printing it as a tab-separated line and reading the
--| answer as the next line of input.
def Host.overPipes (prog: () → {Host, IO | e} a): {IO | e} a :=
  handle prog() with
    | return result => result
    | Host.call request, resume =>
      let (name, arguments) := request
      IO.print ([name, ..arguments] |> Text.join '\t')
      resume ((IO.readLine ()).getOrElse "")

-- Real handlers: each ability becomes calls on the door

--| A parcel from a database row. The host's answer is only text: the weight's
--| proof is made here, by checking again, and a row that fails is no parcel.
def Parcel.fromRow (row: Text): Option Parcel :=
  let [owner, postcode, grams, pence] := (row.split '\t').toList else None
  match Fail.toResult (() => Weight.parse (grams.toNat.getOrElse 0)) with
    | Ok weight => Some { owner = UserId owner, postcode, weight, pence = pence.toNat.getOrElse 0 }
    | Err _ => None

def parcelsInSqlite (prog: () → {Parcels, Host | e} a): {Host | e} a :=
  handle prog() with
    | return result => result
    | Parcels.insert parcel, resume =>
      let id :=
        Host.call ("sql.insert", [parcel.owner.value, parcel.postcode, "${parcel.weight.grams}", "${parcel.pence}"])
      resume (ParcelId (id.toNat.getOrElse 0))
    | Parcels.find id, resume => resume (Parcel.fromRow (Host.call ("sql.find", ["${id.value}"])))

def courierOverHost (prog: () → {Courier, Host | e} a): {Host | e} a :=
  handle prog() with
    | return result => result
    | Courier.quote parcel, resume =>
      let (postcode, weight) := parcel
      match Host.call ("courier.quote", [postcode, "${weight.grams}"]) with
        | "ok " ++ pence => resume (Ok (pence.toNat.getOrElse 0))
        | why => resume (Err why)

--| Log lines stamped with the host's clock.
def logOverHost (prog: () → {Log, Host | e} a): {Host | e} a :=
  handle prog() with
    | return result => result
    | Log.info entry, resume =>
      let (message, fields) := entry
      let now := Host.call ("clock.now", [])
      let _ := Host.call ("log.line", [now, message, (JObject fields).render])
      resume ()

def real (prog: () → {Parcels, Courier, Log} a): {Host} a :=
  logOverHost (() => parcelsInSqlite (() => courierOverHost prog))

--| A request as the host sends it: method, path, token, then a booking's
--| postcode and weight if it has a body.
def Request.fromLine (line: Text): Request := match (line.split '\t').toList with
  | ["POST", path, token, postcode, grams] =>
    { post token (parcelTo postcode (grams.toNat.getOrElse 0)) | path = (path.split '/').toList }
  | [_, path, token, .._] => get token (path.split '/').toList
  | _ => get "" []

--| Asks the host for requests until it has none. The loop is the program's;
--| the handlers are put on inside it, once for each request.
def serveAll (count: Nat): {IO, Partial} Nat :=
  let line := Host.overPipes (() => Host.call ("server.next", []))
  if line == "" then count
  else
    let _ := Host.overPipes (() =>
      let response := real (() => serve tokens (Request.fromLine line))
      Host.call ("server.reply", ["${response.status}", response.body.render]))
    serveAll (count + 1)

def main(): {IO, Partial} () :=
  let served := serveAll 0
  IO.printError "served ${served} requests"

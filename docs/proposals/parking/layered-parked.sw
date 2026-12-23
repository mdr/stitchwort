-- layered.sw's controller under a scheduler (docs/proposals/parking-experiment.md
-- §2). Everything down to "Under a scheduler" is ../microservices/layered.sw
-- as it stands, less its `main`; nothing in the service or the controller is
-- changed. Below that line each request runs until it asks for something
-- outside itself, the rest of it is kept as a value, and a schedule says which
-- request moves next.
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

-- Under a scheduler

-- Everything a request asks of the outside, as one ability: a handler handles
-- one ability, and the scheduler is one handler.
ability Host where
  quote: (Text, Weight) → {Host} Result Nat Text
  insert: Parcel → {Host} ParcelId
  find: ParcelId → {Host} Option Parcel
  info: (Text, List (Text, Json)) → {Host} ()

def parcelsOnHost (prog: () → {Parcels, Host | e} a): {Host | e} a :=
  handle prog() with
    | return result => result
    | Parcels.insert parcel, resume => resume (Host.insert parcel)
    | Parcels.find id, resume => resume (Host.find id)

def courierOnHost (prog: () → {Courier, Host | e} a): {Host | e} a :=
  handle prog() with
    | return result => result
    | Courier.quote parcel, resume => resume (Host.quote parcel)

def logOnHost (prog: () → {Log, Host | e} a): {Host | e} a :=
  handle prog() with
    | return result => result
    | Log.info entry, resume => resume (Host.info entry)

--| The service's three abilities turned into the one the scheduler parks at.
def onHost (prog: () → {Parcels, Courier, Log} a): {Host} a :=
  logOnHost (() => parcelsOnHost (() => courierOnHost prog))

--| A request that has answered, or is stopped at an operation with the rest
--| of itself: `rest` takes the operation's answer.
type Parked (a: Type): Type =
  | Done (result: a)
  | AtQuote (parcel: (Text, Weight)) (rest: Result Nat Text → Parked a)
  | AtInsert (parcel: Parcel) (rest: ParcelId → Parked a)
  | AtFind (id: ParcelId) (rest: Option Parcel → Parked a)
  | AtInfo (entry: (Text, List (Text, Json))) (rest: () → Parked a)

--| Runs a request up to its first operation.
def start (request: () → {Host} a): Parked a :=
  handle request() with
    | return result => Done result
    | Host.quote parcel, resume => AtQuote parcel (answer => resume answer)
    | Host.insert parcel, resume => AtInsert parcel (answer => resume answer)
    | Host.find id, resume => AtFind id (answer => resume answer)
    | Host.info entry, resume => AtInfo entry (answer => resume answer)

--| Answers the operation a request waits at, as the fakes do, and runs it to
--| its next one. The world is what every request shares.
def move: Parked a → World → (Parked a, World)
  | Done result, world => (Done result, world)
  | AtQuote (postcode, weight) rest, world =>
    (rest (if postcode == "ROCKALL" then Err "no service" else Ok weight.grams), world)
  | AtInsert parcel rest, world =>
    (rest (ParcelId world.parcels.length), { world | parcels = world.parcels ++ [parcel] })
  | AtFind id rest, world => (rest (world.parcels.get id.value), world)
  | AtInfo (message, fields) rest, world =>
    (rest (), { world | log = world.log ++ ["${message} ${(JObject fields).render}"] })

def moveAt: List (Parked a) → Nat → World → (List (Parked a), World)
  | [], _, world => ([], world)
  | [first, ..others], 0, world =>
    let (moved, after) := move first world
    ([moved, ..others], after)
  | [first, ..others], Succ index, world =>
    let (moved, after) := moveAt others index world
    ([first, ..moved], after)

--| Each request's status and body, or `None` if it is still parked.
def shown: List (Parked Response) → List (Option (Nat, Text))
  | [] => []
  | [Done response, ..others] => [Some (response.status, response.body.render), ..shown others]
  | [_, ..others] => [None, ..shown others]

def parked (requests: List Request): List (Parked Response) :=
  requests.map (request => start (() => onHost (() => serve tokens request)))

--| The requests moved in the schedule's order: their answers and the log.
def runIn (schedule: List Nat) (requests: List Request): (List (Option (Nat, Text)), List Text) :=
  let step := (state: (List (Parked Response), World)) (index: Nat) => moveAt state.fst index state.snd
  let (finished, world) := schedule.foldLeft (parked requests, World.empty) step
  (shown finished, world.log)

--| The positions of the requests still parked.
def waiting: List (Parked a) → Nat → List Nat
  | [], _ => []
  | [Done _, ..others], index => waiting others (index + 1)
  | [_, ..others], index => [index, ..waiting others (index + 1)]

--| Every way the requests can be interleaved, each run to the end (or to
--| `steps` moves): the answers and the log of each. A parked request is
--| resumed once in every order that reaches it, which is what a value allows.
def everyOrder: Nat → List (Parked Response) → World → List (List (Option (Nat, Text)), List Text)
  | 0, requests, world => [(shown requests, world.log)]
  | Succ steps, requests, world =>
    match waiting requests 0 with
      | [] => [(shown requests, world.log)]
      | indexes => indexes.flatMap (index =>
        let (moved, after) := moveAt requests index world
        everyOrder steps moved after)

def ada: Request := post "s3cret" (parcelTo "EH1 1AA" 1200)

def grace: Request := post "hunter2" (parcelTo "G1 1AA" 300)

def rockall: Request := post "s3cret" (parcelTo "ROCKALL" 10)

-- A booking is three operations: quote, insert, info.

test "one after the other, as layered.sw's own test" :=
  (runIn [0, 0, 0, 1, 1, 1] [ada, grace]).fst
    == [Some (201, "{\"id\":0,\"pence\":1200}"), Some (201, "{\"id\":1,\"pence\":300}")]

test "interleaved: the second to insert gets the second id" :=
  (runIn [0, 1, 1, 0, 0, 1] [ada, grace]).fst
    == [Some (201, "{\"id\":1,\"pence\":1200}"), Some (201, "{\"id\":0,\"pence\":300}")]

test "a typed error raised after a park still becomes its response" :=
  (runIn [0, 1, 1, 0, 1, 0] [rockall, grace]).fst
    == [
      Some (
        502,
        "{\"code\":\"courier_refused\",\"message\":\"the courier won't take it\",\"details\":{\"reason\":\"no service\"}}"
      ),
      Some (201, "{\"id\":0,\"pence\":300}")
    ]

test "a request left parked has no answer, and nothing of it is in the log" :=
  runIn [0, 0, 1, 1, 1] [ada, grace]
    == ([None, Some (201, "{\"id\":1,\"pence\":300}")], ["parcel booked {\"id\":1,\"pence\":300}"])

test "two bookings interleave in 20 ways, with 2 different sets of answers and 4 different logs" :=
  let all := everyOrder 10 (parked [ada, grace]) World.empty
  all.length == 20 ∧ (all.map .fst).unique.length == 2 ∧ (all.map .snd).unique.length == 4

test "statuses are the same in every order" :=
  (everyOrder 10 (parked [ada, grace, rockall]) World.empty).all
    (.fst.map (.map .fst) == [Some 201, Some 201, Some 502])

--| Every request moved once, in order.
def round: List (Parked a) → World → (List (Parked a), World)
  | [], world => ([], world)
  | [first, ..others], world =>
    let (moved, after) := move first world
    let (rest, last) := round others after
    ([moved, ..rest], last)

def stillParked (requests: List (Parked a)): Nat := (waiting requests 0).length

-- For the measurements: `layered-parked COUNT ROUNDS` parks COUNT bookings at
-- their quotes, all before any is answered, then moves them all ROUNDS times
-- (3 finishes a booking), and says how many are still parked.
def main(): {IO} () :=
  let numbers := (IO.args ()).filterMap .toNat
  let count := (numbers.get 0).getOrElse 1
  let rounds := (numbers.get 1).getOrElse 0
  let requests := (0 ..< count).map (index => post "s3cret" (parcelTo "EH1 1AA" (index + 1)))
  let step := (state: (List (Parked Response), World)) (_: Nat) => round state.fst state.snd
  let (after, world) := (0 ..< rounds).foldLeft (parked requests, World.empty) step
  IO.print "${count} requests, ${rounds} rounds: ${stillParked after} parked, ${world.parcels.length} booked"

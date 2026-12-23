-- A parcel-booking service with no network: the abilities a real one would
-- perform, the service written against them, fake handlers, and tests.
-- docs/proposals/microservices.md §1 says what each part stands in for.
namespace Parcels

import Std (Empty, Fail, List, Map, Nat, Option, State, Text)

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

def Response.error (status: Nat) (message: Text): Response := { status, body = JObject [("error", JText message)] }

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

-- Errors a handler may stop with, each of which becomes a response

type ApiError =
  | BadRequest (why: Text)
  | Unauthorized
  | NotFound
  | Upstream (why: Text)

ability Stop where
  stopWith: ApiError → {Stop} Empty

def stop (error: ApiError): {Stop} a := Empty.absurd (Stop.stopWith error)

def ApiError.toResponse: ApiError → Response
  | BadRequest why => Response.error 400 why
  | Unauthorized => Response.error 401 "who are you?"
  | NotFound => Response.error 404 "no such parcel"
  | Upstream why => Response.error 502 why

def decoding (prog: () → {Fail, Stop | e} a): {Stop | e} a := Fail.recover (why => stop (BadRequest why)) prog

-- Auth: an endpoint that needs a caller takes one, and only `authenticate` makes one

type Caller = { user: UserId }

def authenticate (tokens: Map Text UserId) (request: Request): {Stop} Caller :=
  let Some ("Bearer " ++ token) := request.headers.lookup "authorization" else stop Unauthorized
  let Some user := tokens.get token else stop Unauthorized
  { user }

-- The endpoints

def book (caller: Caller) (body: Json): {Parcels, Courier, Log, Stop} Response :=
  let (postcode, weight) := decoding (() => ((body.field "postcode").asText, Weight.parse (body.field "grams").asNat))
  match Courier.quote (postcode, weight) with
    | Err why => stop (Upstream "the courier said: ${why}")
    | Ok pence =>
      let id := Parcels.insert { owner = caller.user, postcode, weight, pence }
      Log.info ("parcel booked", [("id", JNumber id.value), ("pence", JNumber pence)])
      { status = 201, body = JObject [("id", JNumber id.value), ("pence", JNumber pence)] }

def show (caller: Caller) (id: ParcelId): {Parcels, Stop} Response := match Parcels.find id with
  | Some parcel => if parcel.owner == caller.user then { status = 200, body = parcel.toJson } else stop NotFound
  | None => stop NotFound

def route (tokens: Map Text UserId) (request: Request): {Parcels, Courier, Log, Stop} Response :=
  match (request.method, request.path) with
    | (Get, ["health"]) => { status = 200, body = JText "ok" }
    | (Post, ["parcels"]) => book (authenticate tokens request) request.body
    | (Get, ["parcels", id]) =>
      match id.toNat with
        | Some n => show (authenticate tokens request) (ParcelId n)
        | None => stop NotFound
    | _ => stop NotFound

def serve (tokens: Map Text UserId) (request: Request): {Parcels, Courier, Log} Response :=
  handle route tokens request with
    | return response => response
    | Stop.stopWith error, _ => error.toResponse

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

test "book a parcel, then read it back" :=
  answers [post "s3cret" (parcelTo "EH1 1AA" 1200), get "s3cret" ["parcels", "0"]]
    == (
      [(201, "{\"id\":0,\"pence\":1200}"), (200, "{\"postcode\":\"EH1 1AA\",\"grams\":1200,\"pence\":1200}")],
      ["parcel booked {\"id\":0,\"pence\":1200}"]
    )

test "no token, no parcel" :=
  (answers [{ post "" (parcelTo "EH1 1AA" 1200) | headers = [] }]).fst == [(401, "{\"error\":\"who are you?\"}")]

test "someone else's parcel isn't there" :=
  (answers [post "s3cret" (parcelTo "EH1 1AA" 1200), get "hunter2" ["parcels", "0"]]).fst.map .fst == [201, 404]

test "an elephant is refused before the courier is asked" :=
  (answers [post "s3cret" (parcelTo "EH1 1AA" 5000000)]).fst
    == [(400, "{\"error\":\"a parcel weighs between 1 g and 30 kg, not 5000000 g\"}")]

test "the courier's refusal is a 502" := (answers [post "s3cret" (parcelTo "ROCKALL" 10)]).fst.map .fst == [502]

def main(): {IO} () :=
  let (responses, log) :=
    answers [post "s3cret" (parcelTo "EH1 1AA" 1200), get "s3cret" ["parcels", "0"], get "s3cret" ["nowhere"]]
  responses.map (response => IO.print "${response.fst} ${response.snd}")
  log.map (line => IO.print "log: ${line}")
  ()

-- Chapter 12: one definition of an API call, for the service that answers it, for the program that calls it, or for both.
import Std (Http, Option, Result, SafeNat, Text)
import Std.Http (Client, Endpoint, Hole, Origin, Path, Problem, Route, Status)
import Std.Http.Method (Get, Post)

-- begin shared
@[json]
type Zone = { zone: SafeNat }

@[json]
type NoZone = { postcode: Text }

def Addresses.zone: Endpoint Text (Result Zone NoZone) :=
  Endpoint.on Get (Path.from "postcodes" |> .hole (Hole.text "postcode") |> .at "zone") Zone
    |> .refusing Status.unprocessable NoZone
-- end shared

-- begin service
def Addresses.routes: Http.Routes e := [
  Route.fixed Get (Path.from "health") (() => Http.ok "up"),
  Route.serving Addresses.zone (postcode => if postcode.startsWith "IV" then Ok { zone = 4 } else Err { postcode })
]
-- end service

-- begin caller
def addresses: Origin := Origin.of "http://addresses:8080"

def deliverable (postcode: Text): {Client} Text := match Addresses.zone.call addresses postcode with
  | Ok (Ok found) => "zone ${found.zone}"
  | Ok (Err missing) => "not delivered to ${missing.postcode}"
  | Err problem => "try again later (${problem})"
-- end caller

-- begin together
test "the parcel service against the address service's own routes" :=
  let asked := (postcode: Text) => Client.answeredBy Addresses.routes.answer (() => deliverable postcode)
  [asked "IV27 4AA", asked "XX1"] == ["zone 4", "not delivered to XX1"]
-- end together

-- begin caller-only
@[json]
type Repo = { name: Text, stars: SafeNat }

def Tracker.repo: Endpoint Text Repo := Endpoint.on Get (Path.from "repos" |> .hole (Hole.text "name")) Repo

def stars (name: Text): {Client} Result SafeNat Problem :=
  (Tracker.repo.call (Origin.of "https://api.tracker.example/v2") name).map (.stars)

def Tracker.pretend: Http.Routes e := [Route.serving Tracker.repo (name => { name, stars = 3 })]

test "the tracker isn't ours, and its endpoint gives the pretend one its route" :=
  (Client.answeredBy Tracker.pretend.answer (() => stars "wort")).toOption == Some 3
-- end caller-only

-- begin service-only
@[json]
type Order = { item: Text, count: SafeNat }

@[json]
type Receipt = { number: SafeNat }

def Shop.order: Endpoint Order Receipt :=
  Endpoint.on Post (Path.from "orders" |> .body Order) Receipt (status := Status.created)

def Shop.routes: Http.Routes e := [Route.serving Shop.order (order => { number = order.count })]

test "whoever calls the shop, its document says what is answered" :=
  let document := Http.OpenApi.document "Shop" "1" Shop.routes
  let answers :=
    (document.field "paths").flatMap (.field "/orders") |> .flatMap (.field "post") |> .flatMap (.field "responses")
  (answers.flatMap (.field "201")).isSome
-- end service-only

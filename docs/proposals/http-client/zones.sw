-- The sketch behind docs/proposals/http-client.md (SW-7771): the parcel service
-- asks the address service for a postcode's zone. `Client` and its handlers
-- stand in for what std would hold; everything else is today's library.
-- Run: stitchwort test docs/proposals/http-client/zones.sw
-- The first sketch: its `Zones.overHttp` takes a function `down`, which the
-- design has since dropped for a `Fail` (with-database.sw is the current shape).

import Std (SafeNat, Fail, Http, IO, Instant, List, Nat, Option, Result, Text, Throw, Net, Duration, Json)
import Std.Http (ApiError, Hole, Path, Response, Route, Status)
import Std.Http.Method (Get, Post)

-- What std would hold (a sketch of it, to see that the shapes check).
type Origin = { host: Text, port: Nat }

type ClientError =
  | NotSent (why: Text)
  | NoAnswer (why: Text)
  | BadAnswer (why: Text)

type Call = {
  to: Origin,
  request: Http.Request,
  within: Duration := Duration.ofSeconds 5
}

ability Client where
  send: Call → {Client} Result Response ClientError

-- A fake: the other service's own routes answer, in memory.
def Client.answeredBy (respond: Http.Request → {e} Response) (prog: () → {Client | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Client.send call, resume => resume (Ok (respond call.request))

def Client.down (prog: () → {Client | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Client.send call, resume => resume (Err (NotSent "connection refused"))

-- The address service.
@[json]
type Zone = { zone: SafeNat }

def Addresses.zone: Path Text := Path.from "postcodes" |> .hole (Hole.text "postcode") |> .at "zone"

def Addresses.routes: Http.Routes e := [
  Route.on Get Addresses.zone (postcode =>
    if postcode.startsWith "IV" then Http.ok ({ zone = 4 }: Zone)
    else Http.refuse Status.notFound "no_such_postcode" "no zone for that postcode")
]

-- The parcel service: the domain's ability.
ability Zones where
  find: Text → {Zones} Option Nat

--| What went wrong with a typed call.
type Problem =
  | Unaddressed
  | Failed (error: ClientError)
  | Refused (status: Status) (code: Option Text)
  | Misread (why: Text)

--| `Addresses.zone.call` (§4), written out by hand.
def Addresses.ask (addresses: Origin) (postcode: Text): {Client} Result Zone Problem :=
  match Http.Request.to Get Addresses.zone postcode with
    | None => Err Unaddressed
    | Some request =>
      match Client.send { to = addresses, request } with
        | Err error => Err (Failed error)
        | Ok response =>
          if response.status == Status.ok then (response.json Zone).mapError Misread
          else
            Err
              (Refused response.status
                (match (response.json Json).toOption.flatMap (.field "code") with
                  | Some (Json.JText code) => Some code
                  | _ => None))

--| `down` says what a failed call is among the service's own refusals.
def Zones.overHttp (addresses: Origin) (down: Problem → err) (prog: () → {Zones, Throw err | e} a):
    {Client, Throw err | e} a :=
  handle prog() with
    | return result => result
    | Zones.find postcode, resume =>
      match Addresses.ask addresses postcode with
        | Ok found => resume (Some found.zone.toNat)
        | Err Unaddressed | Err (Refused _ (Some "no_such_postcode")) => resume None
        | Err problem => Throw.throw (down problem)

def zonesDown (problem: Problem): ApiError :=
  let status := match problem with
    | Failed (NotSent _) | Failed (NoAnswer _) => Status.of 503
    | _ => Status.of 502
  { status, code = "zones_unavailable", message = "try again shortly", details = Json.JNull }

@[json]
type Ask = { postcode: Text, grams: SafeNat }

def quote (ask: Ask): {Zones, Throw ApiError} Text := match Zones.find ask.postcode with
  | Some zone => "${zone * 100 + ask.grams.toNat / 10}"
  | None => Http.refuse Status.unprocessable "unknown_postcode" "we don't deliver there"

def addresses: Origin := { host = "addresses", port = 8080 }

-- The service as a function: its own ability is on the arrow (D4186).
def respond (request: Http.Request): {Zones, Throw ApiError, Fail} Response :=
  Http.Routes.respond [Route.on Post (Path.from "quotes" |> .body Ask) (ask => Http.ok (quote ask))] request

-- The same with `Zones` handled into the client, as `main` serves it.
def overHttp (request: Http.Request): {Client, Throw ApiError, Fail} Response :=
  Zones.overHttp addresses zonesDown (() => respond request)

def Zones.fixed (table: List (Text, Nat)) (prog: () → {Zones | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Zones.find postcode, resume => resume ((table.find (pair => pair.fst == postcode)).map (.snd))

test "the domain's fake: no HTTP at all" :=
  text ((Zones.fixed [("IV27 4AA", 4)] (() => Http.answer respond (ask "IV27 4AA")))) == "200 \"500\""

def ask (postcode: Text): Http.Request := Http.Test.post "/quotes" ({ postcode, grams = 1000 }: Ask)

def text (response: Response): Text := "${response.status.code} ${response.body.toText.getOrElse "?"}"

test "the other service's own routes are the fake" :=
  text (Client.answeredBy Addresses.routes.answer (() => Http.answer overHttp (ask "IV27 4AA"))) == "200 \"500\""

test "its refusal is ours to translate" :=
  (Client.answeredBy Addresses.routes.answer (() => Http.answer overHttp (ask "XX1 1XX"))).status
    == Status.unprocessable

test "a service with no such route isn't a postcode we don't deliver to" :=
  (Client.answeredBy (_ => Http.Routes.notFound.toResponse) (() => Http.answer overHttp (ask "IV27 4AA"))).status.code
    == 502

test "a postcode with no address is the customer's mistake" :=
  (Client.answeredBy Addresses.routes.answer (() => Http.answer overHttp (ask ""))).status == Status.unprocessable

test "down" := (Client.down (() => Http.answer overHttp (ask "IV27 4AA"))).status.code == 503

-- The server over a scripted network, with a client that is over the same `Net`.
def Client.overNet (prog: () → {Client, Net | e} a): {Net | e} a :=
  handle prog() with
    | return result => result
    | Client.send call, resume =>
      let _ := Net.listen (Net.Interface.Loopback, call.to.port)
      resume (Err (NotSent "a sketch"))

def served (): {Net, Fail, Partial} () := Client.overNet (() =>
  Http.serveOver
    { now = () => Instant.ofSeconds 0, elapsed = () => Duration.ofSeconds 0, pause = _ => (), say = _ => () }
    Net.Interface.Loopback
    8099
    {}
    (request => Http.outcome overHttp request))

def main(): {IO, Fail, Partial} () := Net.real (() => Client.overNet (() => Http.serveWith (port := 8099) overHttp))

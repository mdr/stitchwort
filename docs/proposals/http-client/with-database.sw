-- docs/proposals/http-client.md, §1 and §13 (SW-7771): the parcel service
-- keeps its quotes in a database and asks the address service for a
-- postcode's zone. `Client` stands in for what std would hold; the rest is
-- today's library. `requoted` reads, calls and writes, and gets the warning
-- `L-SPLIT-TRANSACTION`, on purpose.
-- Run: stitchwort test docs/proposals/http-client/with-database.sw
import Std (
  Clock,
  Duration,
  Entropy,
  Fail,
  Http,
  IO,
  Json,
  List,
  Nat,
  Net,
  Option,
  Postgres,
  Result,
  SafeNat,
  Sql,
  Text,
  Throw
)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Post)
import Std.Sql.Way (Kept)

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

def Client.answeredBy (respond: Http.Request → {e} Response) (prog: () → {Client | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Client.send call, resume => resume (Ok (respond call.request))

def Client.failing (error: ClientError) (prog: () → {Client | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Client.send call, resume => resume (Err error)

def Client.overNet (prog: () → {Client, Net, Clock | e} a): {Net, Clock | e} a :=
  handle prog() with
    | return result => result
    | Client.send call, resume =>
      let _ := Clock.elapsed ()
      match Net.connect ({ host = call.to.host, port = call.to.port }, call.within) with
        | Err _ => resume (Err (NotSent "refused"))
        | Ok socket =>
          let _ := Net.close socket
          resume (Err (NoAnswer "a sketch"))

type Problem =
  | Unaddressed
  | Failed (error: ClientError)
  | Refused (status: Status) (code: Option Text)
  | Misread (why: Text)

def Problem.describe: (problem: Problem) → Text
  | Unaddressed => "not sent: no address"
  | Failed (NotSent why) => "not sent: ${why}"
  | Failed (NoAnswer why) => "no answer: ${why}"
  | Failed (BadAnswer why) => "an answer we don't read: ${why}"
  | Refused status _ => "refused, ${status.code}"
  | Misread why => "not the answer promised: ${why}"

def Problem.fail (problem: Problem) (origin: Origin): {Fail} a :=
  Fail.fail "${origin.host}:${origin.port}: ${problem.describe}"

@[json]
type Zone = { zone: SafeNat }

def Addresses.zone: Path Text := Path.from "postcodes" |> .hole (Hole.text "postcode") |> .at "zone"

def Addresses.routes: Http.Routes e := [
  Route.on Get Addresses.zone (postcode =>
    if postcode.startsWith "IV" then Http.ok ({ zone = 4 }: Zone)
    else Http.refuse Status.notFound "no_such_postcode" "no zone for that postcode")
]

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

ability Zones where
  find: Text → {Zones} Option Nat

def Zones.overHttp (addresses: Origin) (prog: () → {Zones, Fail | e} a): {Client, Fail | e} a :=
  handle prog() with
    | return result => result
    | Zones.find postcode, resume =>
      match Addresses.ask addresses postcode with
        | Ok found => resume (Some found.zone.toNat)
        | Err Unaddressed | Err (Refused _ (Some "no_such_postcode")) => resume None
        | Err problem => problem.fail addresses

def Zones.fixed (table: List (Text, Nat)) (prog: () → {Zones | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Zones.find postcode, resume => resume ((table.find (pair => pair.fst == postcode)).map (.snd))

@[sql]
type Quote = { id: Nat, postcode: Text, pence: Nat }

type Book = { quotes: List Quote }

def Quotes.table: Sql.Table Book Quote := Sql.table .quotes (key := .id) |> .withMade .id

@[json]
type Ask = { postcode: Text, grams: SafeNat }

--| Asks for the zone, then saves the quote: the call is made before the database is written.
def quoted (ask: Ask): {Zones, Sql Book, Fail, Throw ApiError} Response := match Zones.find ask.postcode with
  | None => Http.refuse Status.unprocessable "unknown_postcode" "we don't deliver there"
  | Some zone =>
    match (Quotes.table.add (id =>
      { id, postcode = ask.postcode, pence = zone * 100 + ask.grams.toNat / 10 })).save with
      | Ok id => Http.created [codec := Json.digits] id
      | Err _ => Http.refuse Status.conflict "not_saved" "the quote could not be saved"

--| Reads a quote, asks for its zone again, and writes the new price.
def requoted (id: Nat): {Zones, Sql Book, Fail, Throw ApiError} Response :=
  match (Quotes.table.all |> .whereIs .id id).first.fetch with
    | None => Http.refuse Status.notFound "no_such_quote" "no quote has that number"
    | Some quote =>
      match Zones.find quote.postcode with
        | None => Http.refuse Status.unprocessable "unknown_postcode" "we don't deliver there"
        | Some zone =>
          match (Quotes.table.set [Sql.to .pence (zone * 100)] .id (Sql.is id)).save with
            | Ok _ => Http.ok "repriced"
            | Err _ => Http.refuse Status.conflict "not_saved" "the quote could not be saved"

def respond (request: Request): {Zones, Sql Book, Throw ApiError, Fail} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "quotes" |> .body Ask) quoted,
      Route.on Post (Path.from "quotes" |> .hole (Hole.nat "id") |> .at "requote") requoted
    ]
    request

def addresses: Origin := { host = "addresses", port = 8080 }

def overHttp (request: Request): {Client, Sql Book, Throw ApiError, Fail} Response :=
  Zones.overHttp addresses (() => respond request)

def ask (postcode: Text): Request := Http.Test.post "/quotes" ({ postcode, grams = 1000 }: Ask)

def empty: Book := { quotes = [] }

--| The status of the answer, and the quotes saved.
def served (other: Http.Request → Response) (request: Request): (Nat, List Nat) :=
  let (book, response) := Sql.onModel empty Kept (() => Client.answeredBy other (() => Http.answer overHttp request))
  (response.status.code, book.quotes.map .pence)

test "a quote is saved from what the address service said" :=
  served Addresses.routes.answer (ask "IV27 4AA") == (201, [500])

test "its refusal is ours to translate, and nothing is saved" :=
  served Addresses.routes.answer (ask "XX1 1XX") == (422, [])

test "the address service down: a 500, nothing saved, and the reason beside it" :=
  let (book, outcome) :=
    Sql.onModel empty Kept (() => Client.failing (NotSent "Refused") (() => Http.outcome overHttp (ask "IV27 4AA")))
  (outcome.response.status.code, outcome.failure, book.quotes.length)
    == (500, Some "addresses:8080: not sent: Refused", 0)

def serve (settings: Postgres.Settings) (schema: Sql.Schema): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Sql.overPostgres settings schema (tables := [Quotes.table.described]) (() =>
        Client.overNet (() => Http.serveWith (port := 8080) overHttp)))))

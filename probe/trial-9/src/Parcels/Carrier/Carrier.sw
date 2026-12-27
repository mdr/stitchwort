-- The carrier's API: its shipments in our words, and the calls we make.
namespace Parcels.Carrier
import Std (Duration, Instant, List, Nat, Option, Result, SafeNat, Secret, Text)
import Std.Http (Client, Hole, Origin, Path, Problem, Response, Unfinished)
import Std.Http.Method (Delete, Get, Post)

@[json, json.names "snake_case"]
type Stage =
  | @[json.name "label_created"] Booked
  | InTransit
  | OutForDelivery
  | Delivered
  | @[json.other] Other (word: Text)

@[json, json.names "snake_case"]
type Speed = | Economy | NextDay

@[json, json.names "snake_case"]
type Place = { postalCode: Text, country: Text }

@[json, json.names "snake_case"]
type Parcel = {
  @[json.name "id"] number: Text,
  @[json.name "status"] stage: Stage,
  @[json.name "created_at"] bookedAt: Instant,
  @[json.name "weight_grams"] grams: SafeNat,
  @[json.name "service_level"] speed: Speed,
  deliveredAt: Option Instant,
  destination: Place,
  @[json.name "carrier_notes"] notes: List Text
}

@[json, json.names "snake_case"]
type Booking = {
  @[json.name "weight_grams"] grams: SafeNat,
  @[json.name "service_level"] speed: Speed,
  destination: Place
}

@[json, json.names "snake_case"]
type Page = { data: List Parcel, hasMore: Bool }

--| What the carrier says when it refuses, the same whatever the status.
@[json, json.names "snake_case"]
type Refusal = { code: Text, message: Text, requestId: Text }

@[json]
type Refused = { error: Refusal }

--| What can go wrong with a call to the carrier.
type Trouble =
  | NoSuchShipment
  | AlreadySent
  | TooHeavy (most: Text)
  --| Asked too often, and the seconds to wait where the carrier says.
  | TooOften (seconds: Option Nat)
  --| Down or slow. `perhapsDone` if it may have acted on the call.
  | Down (perhapsDone: Bool) (why: Text)
  --| Something we have wrong: the key, a call or our picture of its answers.
  | Unexpected (why: Text)

def Trouble.ofRefusal (response: Response) (problem: Problem): Trouble := match problem.refusedAs Refused with
  | Ok refused =>
    match refused.error.code with
      | "no_such_shipment" => NoSuchShipment
      | "already_sent" => AlreadySent
      | "too_heavy" => TooHeavy refused.error.message
      | "rate_limited" => TooOften ((response.headers.get "retry-after").flatMap .toNat)
      | code => Unexpected "${problem} (${code}, ${refused.error.requestId})"
  | Err _ => if response.status.code >= 500 then Down True problem.describe else Unexpected problem.describe

def Trouble.of (problem: Problem): Trouble := match problem with
  | Unaddressed _ => NoSuchShipment
  | NotSent _ _ => Down False problem.describe
  | NoAnswer _ _ => Down True problem.describe
  | Problem.Refused response _ => Trouble.ofRefusal response problem
  | Misread _ => Unexpected problem.describe

--| How long the carrier has for each call: our own callers are waiting.
def limit: Duration := Duration.ofSeconds 2

def Paths.shipment: Path Text := Path.from "shipments" |> .hole (Hole.text "id")

def Paths.shipments: Path (Option Text, Option Text) :=
  Path.from "shipments" |> .query (Hole.text "q") |> .query (Hole.text "cursor")

def Paths.book: Path Booking := Path.from "shipments" |> .body Booking

def parcel (carrier: Origin) (number: Text): {Client} Result Parcel Trouble :=
  (Client.call Get carrier Paths.shipment number Parcel (within := limit)).mapError Trouble.of

--| One page of the parcels that hold `text`, and the cursor of the page after it, from the `link` header.
def page (carrier: Origin) (text: Text) (cursor: Option Text): {Client} Result (List Parcel, Option Text) Problem :=
  let response <- Client.callWhole Get carrier Paths.shipments (Some text, cursor) (within := limit)
  let wrong := (why: Text) =>
    Misread { asked = "GET ${carrier.text}/shipments", status = response.status, why, start = "" }
  let page <- (response.json Page).mapError wrong
  let next <- response.nextLink.mapError wrong
  match next with
    | None => if page.hasMore then Err (wrong "there is more, and no link to it") else Ok (page.data, None)
    | Some address =>
      match carrier.follow address |> .flatMap ((_, query, _) => query.find (.fst == "cursor")) with
        | Some (_, after) => Ok (page.data, Some after)
        | None => Err (wrong "the link to the next page has no cursor")

type Listing = { parcels: List Parcel, complete: Bool }

--| The parcels that hold `text`, of `most` pages of ten at most.
def parcels (carrier: Origin) (text: Text) (most: Nat := 5): {Client} Result Listing Trouble :=
  match Client.pages (most := most) (page carrier text) (.fst) (.snd) with
    | Ok parcels => Ok { parcels, complete = True }
    | Err (TooMany parcels) => Ok { parcels, complete = False }
    | Err (Broken _ problem) => Err (Trouble.of problem)

--| Books a parcel, once however often it is asked with the same `reference`.
def book (carrier: Origin) (reference: Text) (booking: Booking): {Client} Result Parcel Trouble :=
  (Client.call Post carrier Paths.book booking Parcel (within := limit) (headers := [("idempotency-key", reference)]))
    |> .mapError Trouble.of

def cancel (carrier: Origin) (number: Text): {Client} Result () Trouble :=
  match Client.callWhole Delete carrier Paths.shipment number (within := limit) with
    | Ok _ => Ok ()
    | Err problem => Err (Trouble.of problem)

--| Runs `prog` with what the carrier wants of every call: our key, and who is calling.
def calling (carrier: Origin) (key: Secret) (prog: () → {Client | e} a): {Client | e} a :=
  Client.signedIn carrier key (header := "x-api-key") (() =>
    Client.withHeaders carrier [("user-agent", "parcel-desk")] prog)

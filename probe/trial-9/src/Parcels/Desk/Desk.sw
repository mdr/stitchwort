-- Our own service: a customer's parcel, booking one, cancelling one, and what is late.
namespace Parcels.Desk
import Parcels.Carrier (Parcel, Place, Speed, Stage, Trouble, book, calling, cancel, parcel, parcels)
import Std (
  Bool,
  Clock,
  Duration,
  Env,
  Fail,
  Http,
  IO,
  Instant,
  Json,
  List,
  Nat,
  Net,
  Option,
  Result,
  SafeNat,
  Secret,
  Text,
  Throw
)
import Std.Http (ApiError, Client, Endpoint, Hole, Origin, Path, Request, Response, Route, Status)
import Std.Http.Method (Delete, Get, Post)

@[json]
type Shown = { number: Text, state: Text, delivered: Option Instant }

@[json]
type Order = {
  reference: Text,
  grams: SafeNat,
  postcode: Text,
  country: Text := "GB",
  nextDay: Bool := False
}

@[json]
type LateParcel = {
  number: Text,
  postcode: Text,
  state: Text,
  @[json.digits] daysOld: Nat
}

@[json]
type LateList = { late: List LateParcel, complete: Bool }

--| A parcel's state as a customer reads it.
def Stage.words: Stage → Text
  | Booked => "We're waiting for the carrier to collect it"
  | InTransit => "On its way"
  | OutForDelivery => "Out for delivery today"
  | Delivered => "Delivered"
  | Other _ => "With the carrier"

def shown (parcel: Parcel): Shown :=
  { number = parcel.number, state = Stage.words parcel.stage, delivered = parcel.deliveredAt }

--| How long a parcel may take.
def Speed.promise: Speed → Duration
  | Economy => Duration.ofDays 5
  | NextDay => Duration.ofDays 2

def isLate (now: Instant) (parcel: Parcel): Bool :=
  parcel.stage != Delivered ∧ now.since parcel.bookedAt > Speed.promise parcel.speed

--| Refuses for the carrier's trouble. What is the carrier's doing is a 503 that says so, with when to ask again.
def refuse (trouble: Trouble): {Throw ApiError, Fail} a := match trouble with
  | NoSuchShipment => Http.refuse Status.notFound "no_such_parcel" "we know no parcel with this number"
  | AlreadySent => Http.refuse Status.conflict "already_sent" "it has been sent, so it can't be cancelled"
  | TooHeavy most => Http.refuse Status.unprocessable "too_heavy" "the carrier won't take it: ${most}"
  | TooOften seconds =>
    unavailable "carrier_busy" "the carrier is busy just now" "asked too often" (seconds.getOrElse 30)
  | Down True why =>
    unavailable "carrier_down" "the carrier isn't answering, and may or may not have done it: ask again" why 30
  | Down False why => unavailable "carrier_down" "the carrier can't be reached just now: ask again" why 30
  | Unexpected why => Fail.fail why

def unavailable (code message why: Text) (seconds: Nat): {Throw ApiError} a := Throw.throw {
  status = Status.serviceUnavailable,
  code,
  message,
  details = Json.JNull,
  headers = (Http.Header.parse "retry-after" "${seconds}").toList,
  reason = Some why
}

def orRefuse (result: Result a Trouble): {Throw ApiError, Fail} a := match result with
  | Ok value => value
  | Err trouble => refuse trouble

def Paths.parcel: Path Text := Path.from "parcels" |> .hole (Hole.text "number")

--| A look at one parcel, for our own programs too.
def Desk.look: Endpoint Text Shown := Endpoint.on Get Paths.parcel Shown

def respond (carrier: Origin) (request: Request): {Client, Clock, Throw ApiError, Fail} Response :=
  Http.Routes.respond
    [
      Route.serving Desk.look (number => shown (orRefuse (parcel carrier number))),
      Route.on Delete Paths.parcel (number =>
        orRefuse (cancel carrier number)
        Http.noContent),
      Route.on Post (Path.from "parcels" |> .body Order) (order =>
        if (Http.Header.parse "idempotency-key" order.reference).isNone ∨ order.reference.isEmpty then
          Http.refuse Status.unprocessable "bad_reference" "a reference is a line of text"
        let speed := if order.nextDay then NextDay else Economy
        let destination: Place := { postalCode = order.postcode, country = order.country }
        Http.created (shown (orRefuse (book carrier order.reference { grams = order.grams, speed, destination })))),
      Route.on Get (Path.from "late" |> .query (Hole.text "place")) (place =>
        let listing := orRefuse (parcels carrier (place.getOrElse ""))
        let now := Clock.now ()
        let late :=
          listing.parcels.filter (isLate now)
            |> .map (parcel =>
              {
                number = parcel.number,
                postcode = parcel.destination.postalCode,
                state = Stage.words parcel.stage,
                daysOld = (now.since parcel.bookedAt).toDays
              })
        Http.ok ({ late, complete = listing.complete }: LateList))
    ]
    request

def main(): {IO, Fail, Partial} () := Net.real (() =>
  Clock.real (() =>
    Env.real (() =>
      let carrier := Origin.fromEnv "CARRIER_URL"
      let key := (Secret.fromEnv "CARRIER_KEY").orFail "CARRIER_KEY isn't set"
      let port := ((Env.getOr "PORT" "8941").toNat).orFail "PORT: expected a number"
      Client.overNet (() => calling carrier key (() => Http.serveWith (port := port) (respond carrier))))))

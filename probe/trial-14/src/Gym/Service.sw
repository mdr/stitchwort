namespace Gym.Service
-- The routes, and what each does.
import Std (Clock, Crypto, Fail, Http, Instant, Json, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Http (ApiError, Client, Path, Problem, Request, Response, Route, Status)
import Std.Http.Method (Post)
import Std.Http.Problem (Refused)
import Gym.Api (Ask, Booked, Calls, Cancelled, Listed, Page, Paths, Standing, ToPay)
import Gym.Data (..)
import Gym.Data (Standing.givenBack)
import Gym.Mollie (Payment, Shop)

--| Answers with `handler`, given who the request's token is for, or refuses with a 401. Looking the token up and
--| what `handler` does are one transaction.
def signedIn (request: Request) (handler: Person → {Sql Gym, Fail, Throw ApiError} a):
    {Sql Gym, Fail, Throw ApiError} a :=
  Sql.transaction (busy := Http.busy) (() =>
    let person := request.bearer.flatMap (token => (personBy (Crypto.sha256Hex token.reveal)).first.fetch)
    handler (person.orThrow request.notSignedIn))

def pageSize: Nat := 20

--| The classes from a day on, a page at a time, each with its free places.
def listed (ask: Ask): {Sql Gym, Fail, Throw ApiError} Page :=
  let classes := ask.listed
  let Some rest := classes.afterGiven ask.after
    else Http.refuse Status.badRequest "bad_after" "after: not a place in this list"
  let found := (rest.limit (pageSize + 1)).fetch
  let page := found.take pageSize
  let taken := (takenIn (page.map .id)).fetch
  let next := match page.last with
    | Some last if found.length > pageSize => Some (Paths.classes.link { ask | after = Some (classes.cursor last) })
    | _ => None
  let shown := (class: Class) =>
    {
      id = class.id,
      name = class.name,
      starts = class.starts,
      cents = class.cents,
      free = class.places - (taken.filter (.class == class.id)).length
    }
  { classes = page.map shown, next }

def Booking.shown (booking: Booking): Booked := {
  id = booking.id,
  class = booking.class,
  member = booking.member,
  held = booking.held,
  cents = booking.cents,
  standing = booking.standing
}

def mine (person: Person): {Sql Gym, Fail} List Booked := (bookingsOf (Some person.id)).fetch.map .shown

def everybodys (person: Person): {Sql Gym, Fail, Throw ApiError} List Booked :=
  if person.role != Staff then Http.refuse Status.forbidden "staff_only" "only staff see everybody's bookings"
  (bookingsOf None).fetch.map .shown

--| Holds a place for a member. One who holds a place in the class already is given that booking, so that asking
--| again after an answer that got lost takes no second place.
def reserved (now: Instant) (class: Nat) (person: Person): {Sql Gym, Fail, Throw ApiError} Booking :=
  let Some lesson := (classById class).first.fetch
    else Http.refuse Status.notFound "no_such_class" "no class has that number"
  match (placeOf class person.id).first.fetch with
    | Some booking =>
      if booking.standing == Paid then Http.refuse Status.conflict "already_booked" "you have a place in this class"
      booking
    | None =>
      if lesson.starts ≤ now then Http.refuse Status.conflict "started" "that class has begun"
      if (placesTaken class).fetch ≥ lesson.places then Http.refuse Status.conflict "full" "no place is free"
      match (holding class person.id lesson.cents now).save with
        | Ok id => placeHeld class person.id lesson.cents now id
        | Err _ => Http.refuse Status.conflict "not_booked" "the place could not be held"

--| The service's answer when Mollie gave none that helps. The place stays held, and asking again asks for the same
--| payment.
def notReady (why: Text): {Throw ApiError} a :=
  let error: ApiError := {
    status = Status.serviceUnavailable,
    code = "payment_not_ready",
    message = "your place is held, but there is no address to pay at yet: ask again",
    details = Json.JNull,
    reason = Some why
  }
  Throw.throw (error.withHeaders [("retry-after", "2")])

--| Saves where the member pays, and answers it.
def payable (booking: Booking) (answer: Result Payment Problem): {Sql Gym, Fail, Throw ApiError} ToPay :=
  match answer with
    | Err problem => notReady problem.describe
    | Ok payment =>
      let Some link := payment.links.checkout else notReady "payment ${payment.id} has no checkout address"
      match (payAt booking.member booking.id payment.id link.href).save with
        | Ok _ => { booking = booking.id, pay = link.href }
        | Err clash => Fail.fail "booking ${booking.id}: Mollie's payment can't be saved: ${clash}"

--| The place held for whoever sent the request.
@[allow "unused-ability"] -- as for `priced`
def reservedFor (request: Request) (now: Instant) (class: Nat):
    {Client, Clock, Sql Gym, Fail, Throw ApiError} Booking :=
  signedIn request (reserved now class)

--| Where to pay for a place that is held: as saved, or as Mollie says now.
@[allow "unused-ability"] -- the clock is there for the law of a handler's steps, which needs this row
def priced (shop: Shop) (booking: Booking): {Client, Clock, Sql Gym, Fail, Throw ApiError} ToPay :=
  match booking.checkout with
    | Some pay => { booking = booking.id, pay }
    | None => payable booking (shop.ask booking.id booking.cents)

--| Holds the place, asks Mollie for the payment, and saves its address: two transactions and a call between them.
@[allow "split-transaction"] -- a call can't be in a transaction, and `payAt` changes nothing but where to pay
def booked (shop: Shop) (request: Request) (class: Nat): {Client, Clock, Sql Gym, Fail, Throw ApiError} ToPay :=
  let now := Clock.now ()
  priced shop (reservedFor request now class)

--| Gives a booking back. One that was given back before stays as it is. The refund is the worker's.
def cancelled (id: Nat) (person: Person): {Sql Gym, Fail, Throw ApiError} Cancelled :=
  let Some booking := (bookingById id).first.fetch
    else Http.refuse Status.notFound "no_such_booking" "no booking of yours has that number"
  if person.role != Staff && booking.member != person.id then
    Http.refuse Status.notFound "no_such_booking" "no booking of yours has that number"
  let to := booking.standing.givenBack
  match (movedOf booking.member booking.id booking.standing to).save with
    | Ok _ => { standing = to }
    | Err _ => Http.refuse Status.conflict "not_cancelled" "the booking could not be given back"

--| Saves what Mollie says of a payment, whoever asked.
def heard (payment: Payment): {Sql Gym, Fail} () :=
  let Some booking := payment.booking else ()
  match (settled booking payment.id payment.status).save with
    | Ok _ => ()
    | Err clash => Fail.fail "booking ${booking}: Mollie's payment can't be saved: ${clash}"

--| What the hook does with Mollie's answer. One that Mollie doesn't know is answered like any other, as Mollie's
--| page asks, so that nobody learns which payments are ours.
def told (answer: Result Payment Problem): {Sql Gym, Fail, Throw ApiError} Response := match answer with
  | Ok payment =>
    heard payment
    Http.okText "text/plain" ""
  | Err (Refused response _) if response.status == Status.notFound => Http.okText "text/plain" ""
  | Err problem => notReady problem.describe

def hookPath: Path (List (Text, Text)) := Path.from "payments" |> .at "hook" |> .form

--| Mollie calls here when a payment changed, and says only which. Anybody could, so we ask Mollie how it stands.
@[allow "unused-ability"] -- as for `priced`
def hooked (shop: Shop) (form: List (Text, Text)): {Client, Clock, Sql Gym, Fail, Throw ApiError} Response :=
  let Some (_, id) := form.find (.fst == "id") else Http.refuse Status.badRequest "no_id" "id: missing"
  told (shop.payment id)

def respond (shop: Shop) (request: Request): {Client, Clock, Sql Gym, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.serving Calls.classes listed,
      Route.serving Calls.book (booked shop request),
      Route.serving Calls.cancel (id => signedIn request (cancelled id)),
      Route.serving Calls.mine (_ => signedIn request mine),
      Route.serving Calls.all (_ => signedIn request everybodys),
      Route.on Post hookPath (hooked shop)
    ]
    request

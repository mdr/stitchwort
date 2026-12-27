namespace Workshop.Service

--| The service: its routes, and what each does.
import Std (
  Bool,
  Clock,
  Crypto,
  Date,
  Duration,
  Entropy,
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
  Postgres,
  Result,
  SafeNat,
  Secret,
  Sql,
  Text,
  Throw
)
import Std.Http (ApiError, Client, Hole, Origin, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Post)
import Std.Sql.Clash (Taken)
import Workshop (Payments, Work)
import Workshop.Schema (Schema)
import Workshop.Tables (
  Asked,
  Booked,
  Booking,
  Bookings,
  Cancelled,
  Deposit,
  Deposits,
  Desk,
  Events,
  Failed,
  Owed,
  Paid,
  RefundOwed,
  Refunded,
  Role,
  Shop,
  Staff,
  Staffs,
  Standing,
  Tables,
  Taking,
  Void
)
import Workshop.Work (Apis)

type Settings = { apis: Apis, hookKey: Secret }

-- Signing in

--| Answers with `handler` if the caller may do this, in one transaction with looking the caller up.
def signedIn (needs: Role) (request: Request) (handler: () → {Sql Shop, Fail, Throw ApiError} a):
    {Sql Shop, Fail, Throw ApiError} a :=
  Sql.transaction (busy := Http.busy) (() =>
    let byToken := (token: Text) => Staffs.table.all |> .whereIs .token_hash (Crypto.sha256Hex token)
    let caller := request.bearer.flatMap (token => (byToken token).first.fetch)
    let staff := caller.orThrow request.notSignedIn
    if needs == Desk ∧ staff.role != Desk then
      Http.refuse Status.forbidden "read_only" "you may look, and not change anything"
    handler ())

-- Booking

@[json]
type NewBooking = {
  reference: Text,
  customer: Text,
  bike: Text,
  day: Date,
  pence: SafeNat,
  card: Text
}

@[json]
type Shown = {
  id: SafeNat,
  customer: Text,
  bike: Text,
  day: Date,
  @[json.digits] pence: Nat,
  state: Standing,
  deposit: Option Taking
}

def shownWith (booking: Booking) (deposit: Option Deposit): {Fail} Shown := {
  id = (SafeNat.ofNat booking.id).orFail "a booking's number is too big",
  customer = booking.customer,
  bike = booking.bike,
  day = booking.day,
  pence = booking.pence,
  state = booking.state,
  deposit = deposit.map .state
}

def bookingBy (id: Nat): Sql.Query Shop Booking := Bookings.table.all |> .whereIs .id id

def bookingAs (reference: Text): Sql.Query Shop Booking := Bookings.table.all |> .whereIs .reference (Some reference)

def bookingAdd (new: NewBooking): Sql.Add Shop := Bookings.table.add (id =>
  {
    id,
    customer = new.customer,
    bike = new.bike,
    day = new.day,
    pence = new.pence.toNat,
    state = Booked,
    reference = Some new.reference
  })

def depositInsert (booking: Nat) (new: NewBooking): Sql.Write Shop :=
  Deposits.table.insert { booking, pence = new.pence.toNat, source = new.card, state = Owed, payment = None }

--| Saves the booking and what its customer owes, both or neither: the
--| booking's number. One with the same reference is given back as it is, so a
--| caller who heard no answer asks again and books nothing new.
def booked (new: NewBooking): {Sql Shop, Fail, Throw ApiError} Nat := Sql.transaction (busy := Http.busy) (() =>
  match (bookingAs new.reference).first.fetch with
    | Some booking => booking.id
    | None =>
      match (bookingAdd new).save with
        | Err _ => Http.refuse Status.conflict "not_booked" "the booking could not be saved"
        | Ok id =>
          match (depositInsert id new).save with
            | Err _ => Http.refuse Status.conflict "not_booked" "the booking could not be saved"
            | Ok _ => id)

def shown (id: Nat): {Sql Shop, Fail, Throw ApiError} Shown :=
  let Some booking := (bookingBy id).first.fetch
    else Http.refuse Status.notFound "no_such_booking" "no booking has that number"
  shownWith booking (Work.depositOf id).first.fetch

--| Books, then asks for the deposit at once. Whatever comes of asking, the
--| booking is saved and the answer says so: the worker asks again.
@[allow "split-transaction"] -- a call to an API can't be in a transaction; what is written after it looks at the state again
def book (settings: Settings) (request: Request) (new: NewBooking):
    {Client, Clock, IO, Sql Shop, Fail, Throw ApiError} Response :=
  if new.pence.toNat == 0 ∨ new.customer.trim == "" then
    Http.refuse Status.unprocessable "bad_booking" "a booking has a customer and a price"
  let id := signedIn Desk request (() => booked new)
  match Fail.toResult (() => Throw.toResult (() => Work.collect settings.apis id)) with
    | Ok (Ok None) => ()
    | Ok (Ok (Some line)) => IO.printError line
    | Ok (Err refusal) => IO.printError "deposit ${id}: ${refusal.message}"
    | Err why => IO.printError "deposit ${id}: ${why}"
  Http.created (signedIn Desk request (() => shown id))

-- Listing

type Ask = { state: Option Standing, day: Option Date, after: Option Text }

def Paths.bookings: Path Ask :=
  Path.of (state day after => { state, day, after })
    |> .at "bookings"
    |> .query .state (Hole.spelled "state" Standing.spelling)
    |> .query .day (Hole.date "day")
    |> .query .after (Hole.text "after")
    |> .path

def Ask.bookings (ask: Ask): Sql.Ordered Shop Booking Booking :=
  Bookings.table.all
    |> .whereGiven .state Sql.is ask.state
    |> .whereGiven .day Sql.is ask.day
    |> .ordered (Sql.descending .day)
    |> .thenBy (Sql.descending .id)

@[json]
type Page = { bookings: List Shown, next: Option Text }

def pageSize: Nat := 20

def listed (ask: Ask): {Sql Shop, Fail, Throw ApiError} Response :=
  let bookings := ask.bookings
  let Some rest := bookings.afterGiven ask.after
    else Http.refuse Status.badRequest "bad_after" "after: not a place in this list"
  let found := (rest.limit (pageSize + 1)).fetch
  let page := found.take pageSize
  let deposits := (Deposits.table.all |> .where .booking (Sql.isIn (page.map .id)) |> .orderBy .booking).fetch
  let next := match page.last with
    | Some last if found.length > pageSize => Some (Paths.bookings.link { ask | after = Some (bookings.cursor last) })
    | _ => None
  let bookings := page.map (booking => shownWith booking (deposits.find (.booking == booking.id)))
  Http.ok ({ bookings, next }: Page)

-- Cancelling

--| What becomes of a deposit when its booking is cancelled, or `None` while a
--| call may be under way: then nobody knows yet whether there is money to give back.
def Taking.cancelled: Taking → Option Taking
  | Asked => None
  | Owed => Some Void
  | Paid => Some RefundOwed
  | taking => Some taking

def cancelWrite (deposit: Deposit) (state: Taking): Sql.Write Shop :=
  Bookings.table.set [Sql.to .state Cancelled] .id (Sql.is deposit.booking)
    |> .then (Deposits.table.change { deposit | state })

def cancel (id: Nat): {Sql Shop, Fail, Throw ApiError} Response := Sql.transaction (busy := Http.busy) (() =>
  match (Work.depositOf id).first.fetch with
    | None => Http.refuse Status.notFound "no_such_booking" "no booking has that number"
    | Some deposit =>
      match deposit.state.cancelled with
        | None => Http.refuse Status.conflict "payment_under_way" "the deposit is being taken: ask again in a minute"
        | Some state =>
          match (cancelWrite deposit state).save with
            | Ok _ => Http.ok (shown id)
            | Err _ => Http.refuse Status.conflict "not_cancelled" "the booking could not be cancelled")

-- The payment API calls back

--| The payment that an event is about, if it is of a kind we know. One of such
--| a kind that doesn't read is a failure, so that the API sends it again.
def paymentIn (event: Payments.Event): {Fail} Option Payments.Payment := match event.kind with
  | "payment." ++ _ =>
    Json.decode event.data.object
      |> match
        | Ok payment => Some payment
        | Err error => Fail.fail "event ${event.id}: not a payment: ${error.shown}"
  | _ => None

--| Which booking a payment is for, and what we learn of it.
def learnt (payment: Payments.Payment): Option (Nat, Work.News) :=
  let booking <- (payment.metadata.get "booking").flatMap .toNat
  let news <- Work.News.of payment
  Some (booking, news)

--| Notes the event, and acts on it, in one transaction. An event that was noted before is only answered.
def heard (now: Instant) (id: Text) (about: Option Payments.Payment): {Sql Shop, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    match (Events.table.insert { id, received = now }).save with
      | Err (Taken _) => Http.ok "seen before"
      | Err _ => Http.refuse Status.conflict "not_noted" "the event could not be noted"
      | Ok _ =>
        match about with
          | None => Http.ok "nothing to do"
          | Some payment =>
            match learnt payment with
              | None => Http.ok "nothing to do"
              | Some (booking, news) =>
                Work.settle now booking (Some payment.id) news
                Http.ok "done")

def hook (settings: Settings) (request: Request): {Clock, Sql Shop, Fail, Throw ApiError} Response :=
  let now := Clock.now ()
  let signature := (request.headers.get "pay-signature").getOr ""
  if !(Payments.signed settings.hookKey now signature request.body) then
    Http.refuse Status.unauthorized "bad_signature" "the event isn't signed by the payment API"
  let event := request.json Payments.Event
  heard now event.id (paymentIn event)

-- The service

def Paths.booking: Path Nat := Path.from "bookings" |> .hole (Hole.nat "id")

def respond (settings: Settings) (request: Request): {Client, Clock, IO, Sql Shop, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "bookings" |> .body NewBooking) (book settings request),
      Route.on Get Paths.bookings (ask => signedIn Role.Reader request (() => listed ask)),
      Route.on Get Paths.booking (id => signedIn Role.Reader request (() => Http.ok (shown id))),
      Route.on Post (Paths.booking |> .at "cancel") (id => signedIn Desk request (() => cancel id)),
      Route.fixed Post (Path.from "webhooks" |> .at "payments") (() => hook settings request)
    ]
    request

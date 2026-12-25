-- The box office of a small theatre: shows, their seats, orders and tickets.
namespace Theatre.Service

import Std (
  Bool,
  Clock,
  Date,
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
  Sql,
  Text,
  Throw,
  byDecision
)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Delete, Get, Post)
import Std.Sql.Clash (Taken)
import Theatre.Schema (Schema)

--| A show. `most` is how many tickets one order may have.
@[sql]
type Show = { id: Nat, title: Text, starts: Instant, most: Nat }

--| A seat of a show, by its row and its number in the row.
@[sql]
type Seat = { id: Nat, show: Nat, row: Text, number: Nat }

@[sql]
type Order = { id: Nat, show: Nat, customer: Text, made: Instant }

--| A seat sold: it is on one ticket at most.
@[sql]
type Ticket = { id: Nat, order: Nat, seat: Nat }

type Theatre = {
  shows: List Show,
  seats: List Seat,
  orders: List Order,
  tickets: List Ticket
}

def Theatre.seatOfShow: Sql.Link Theatre Seat Show := Sql.link .seats .show (to := .shows) (key := .id)
def Theatre.orderOfShow: Sql.Link Theatre Order Show := Sql.link .orders .show (to := .shows) (key := .id)
def Theatre.ticketOfOrder: Sql.Link Theatre Ticket Order := Sql.link .tickets .order (to := .orders) (key := .id)
def Theatre.ticketOfSeat: Sql.Link Theatre Ticket Seat := Sql.link .tickets .seat (to := .seats) (key := .id)

def Shows.table: Sql.Table Theatre Show :=
  Sql.table .shows (key := .id)
    |> .withMade .id
    |> .referredToBy Theatre.seatOfShow
    |> .referredToBy Theatre.orderOfShow

def Seats.table: Sql.Table Theatre Seat :=
  Sql.table .seats (key := .id)
    |> .withMade .id
    |> .withUniqueAll (.show, .row) (more := [Sql.field .number])
    |> .refersBy Theatre.seatOfShow
    |> .referredToBy Theatre.ticketOfSeat

def Orders.table: Sql.Table Theatre Order :=
  Sql.table .orders (key := .id)
    |> .withMade .id
    |> .refersBy Theatre.orderOfShow
    |> .referredToBy Theatre.ticketOfOrder

def Tickets.table: Sql.Table Theatre Ticket :=
  Sql.table .tickets (key := .id)
    |> .withMade .id
    |> .withUnique .seat
    |> .refersBy Theatre.ticketOfOrder
    |> .refersBy Theatre.ticketOfSeat

def Tables.all: List Sql.Described :=
  [Shows.table.described, Seats.table.described, Orders.table.described, Tickets.table.described]

theorem tablesFit: Schema.current.faults Tables.all = [] := byDecision

-- Queries

def showById (id: Nat): Sql.Query Theatre Show := Shows.table.all |> .whereIs .id id
def orderById (id: Nat): Sql.Query Theatre Order := Orders.table.all |> .whereIs .id id
def seatsOf (show: Nat): Sql.Query Theatre Seat := Seats.table.all |> .whereIs .show show

--| The seats of a show on no ticket, by row and then number.
def freeSeats (show: Nat): Sql.Ordered Theatre Seat Seat :=
  seatsOf show
    |> .whereNone Tickets.table.all Theatre.ticketOfSeat.fromTarget
    |> .ordered (Sql.byCodePoint .row).ascending
    |> .thenBy (Sql.ascending .number)

--| The shows of the days from `first` to `last`, both included, the soonest first.
def showsBetween (first last: Option Date): Sql.Ordered Theatre Show Show :=
  let since := match first with
    | Some day => Shows.table.all |> .where .starts (Sql.atLeast (Instant.at day 0 0 0))
    | None => Shows.table.all
  let within := match last with
    | Some day => since |> .where .starts (Sql.lessThan (Instant.at (day.addDays 1) 0 0 0))
    | None => since
  within.ordered (Sql.ascending .starts) |> .thenBy (Sql.ascending .id)

--| Customers by how many tickets they have, the most first.
def mostTickets: Sql.Ordered Theatre (Sql.Group Text Nat) (Sql.Group Text Nat) :=
  Tickets.table.all.join Orders.table.all Theatre.ticketOfOrder.toTarget
    |> .groupBy (Sql.ofRight .customer) Sql.count
    |> .ordered Sql.byTotal.descending
    |> .thenBy Sql.byKey.byCodePoint.ascending

-- Writes

def newShow (title: Text) (starts: Instant) (most: Nat): Sql.Add Theatre :=
  Shows.table.add (id => { id, title, starts, most })

--| Where a seat is in the theatre.
type Place = { row: Text, number: Nat }

def newSeat (show: Nat) (place: Place): Sql.Add Theatre :=
  Seats.table.add (id => { id, show, row = place.row, number = place.number })

def newOrder (show: Nat) (customer: Text) (made: Instant): Sql.Add Theatre :=
  Orders.table.add (id => { id, show, customer, made })

def newTicket (order: Nat) (seat: Seat): Sql.Add Theatre := Tickets.table.add (id => { id, order, seat = seat.id })

--| Gives an order's tickets back, and removes the order.
def cancel (id: Nat): Sql.Write Theatre :=
  Tickets.table.delete .order (Sql.is id) |> .then (Orders.table.delete .id (Sql.is id))

-- Handlers

@[json]
type RowAsked = { row: Text, seats: SafeNat }

@[json]
type ShowAsked = {
  title: Text,
  starts: Instant,
  most: SafeNat,
  rows: List RowAsked
}

@[json]
type SeatAsked = { row: Text, number: SafeNat }

@[json]
type OrderAsked = { show: SafeNat, customer: Text, seats: List SeatAsked }

@[json]
type ShowListed = {
  @[json.digits] id: Nat,
  title: Text,
  starts: Instant,
  @[json.digits] most: Nat
}

@[json]
type SeatListed = { row: Text, @[json.digits] number: Nat }

@[json]
type CustomerListed = { customer: Text, @[json.digits] tickets: Nat }

--| The places of a row of so many seats, numbered from 1.
def RowAsked.places (asked: RowAsked): List Place :=
  (List.range 1 (asked.seats.toNat + 1)).map (number => { row = asked.row, number })

def SeatAsked.place (asked: SeatAsked): Place := { row = asked.row, number = asked.number.toNat }

--| Saves a show and its seats, all or none, and answers its number.
def opened (title: Text) (starts: Instant) (most: Nat) (places: List Place):
    {Sql Theatre, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    match (newShow title starts most).save with
      | Err _ => Http.refuse Status.unprocessable "show_refused" "the show could not be saved"
      | Ok show =>
        places.forEach (place =>
          match (newSeat show place).save with
            | Ok _ => ()
            | Err (Taken _) => Http.refuse Status.unprocessable "row_twice" "a row is there twice"
            | Err _ => Http.refuse Status.unprocessable "seat_refused" "a seat could not be saved")
        Http.created [codec := Json.digits] show)

def showPosted (asked: ShowAsked): {Sql Theatre, Fail, Throw ApiError} Response :=
  if asked.most.toNat == 0 then
    Http.refuse Status.unprocessable "no_tickets" "an order must be allowed at least one ticket"
  if asked.rows.isEmpty ∨ asked.rows.length > 50 then
    Http.refuse Status.unprocessable "bad_rows" "a show has between 1 and 50 rows"
  if asked.rows.any (row => row.seats.toNat == 0 ∨ row.seats.toNat > 100) then
    Http.refuse Status.unprocessable "bad_row" "a row has between 1 and 100 seats"
  opened asked.title asked.starts asked.most.toNat (asked.rows.flatMap .places)

def Seat.isAt (seat: Seat) (place: Place): Bool := seat.row == place.row && seat.number == place.number

--| The seat at each place, if every place has one.
def chosen (seats: List Seat): (asked: List Place) → Option (List Seat)
  | [] => Some []
  | [place, ..rest] =>
    match seats.find (.isAt place) with
      | None => None
      | Some seat => (chosen seats rest).map (others => [seat, ..others])

--| Saves an order with a ticket for each place, all or none.
def ordered (number: Nat) (customer: Text) (asked: List Place) (now: Instant):
    {Sql Theatre, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    let Some show := (showById number).first.fetch
      else Http.refuse Status.notFound "no_such_show" "no show has that number"
    if show.starts ≤ now then Http.refuse Status.conflict "started" "the show has started"
    if asked.length > show.most then
      Http.refuse Status.unprocessable "too_many" "that is more tickets than an order for this show may have"
    let Some seats := chosen (seatsOf number).fetch asked
      else Http.refuse Status.notFound "no_such_seat" "the show has no such seat"
    match (newOrder number customer now).save with
      | Err _ => Http.refuse Status.unprocessable "order_refused" "the order could not be saved"
      | Ok order =>
        seats.forEach (seat =>
          match (newTicket order seat).save with
            | Ok _ => ()
            | Err _ => Http.refuse Status.conflict "seat_taken" "one of those seats is taken")
        Http.created [codec := Json.digits] order)

def orderPosted (asked: OrderAsked): {Clock, Sql Theatre, Fail, Throw ApiError} Response :=
  let places := asked.seats.map .place
  if places.isEmpty then Http.refuse Status.unprocessable "no_seats" "an order is for one seat at least"
  if !places.isDistinct then Http.refuse Status.unprocessable "seat_twice" "a seat is asked for twice"
  ordered asked.show.toNat asked.customer places (Clock.now ())

def cancelled (id: Nat) (now: Instant): {Sql Theatre, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    let Some order := (orderById id).first.fetch
      else Http.refuse Status.notFound "no_such_order" "no order has that number"
    let Some show := (showById order.show).first.fetch
      else Http.refuse Status.notFound "no_such_show" "no show has that number"
    if show.starts ≤ now then Http.refuse Status.conflict "started" "the show has started"
    match (cancel id).save with
      | Ok _ => Http.noContent
      | Err _ => Http.refuse Status.conflict "not_cancelled" "the order could not be cancelled")

def orderDeleted (id: Nat): {Clock, Sql Theatre, Fail, Throw ApiError} Response := cancelled id (Clock.now ())

def freeListed (show: Nat): {Sql Theatre, Fail, Throw ApiError} Response := Sql.transaction (busy := Http.busy) (() =>
  if !(showById show).any.fetch then Http.refuse Status.notFound "no_such_show" "no show has that number"
  Http.ok ((freeSeats show).fetch.map (seat => ({ row = seat.row, number = seat.number }: SeatListed))))

def showsListed (first last: Option Date): {Sql Theatre, Fail} Response :=
  Http.ok
    ((showsBetween first last).fetch.map (show =>
      ({ id = show.id, title = show.title, starts = show.starts, most = show.most }: ShowListed)))

def mostListed: {Sql Theatre, Fail} Response :=
  Http.ok (mostTickets.fetch.map (group => ({ customer = group.key, tickets = group.total }: CustomerListed)))

def Paths.order: Path Nat := Path.from "orders" |> .hole (Hole.nat "id")
def Paths.free: Path Nat := Path.from "shows" |> .hole (Hole.nat "id") |> .at "free"

def respond (request: Request): {Throw ApiError, Fail, Clock, Sql Theatre} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "shows" |> .body ShowAsked) showPosted,
      Route.on Post (Path.from "orders" |> .body OrderAsked) orderPosted,
      Route.on Delete Paths.order orderDeleted,
      Route.on Get Paths.free freeListed,
      Route.on Get (Path.from "shows" |> .query (Hole.date "from") |> .query (Hole.date "to")) ((first, last) =>
        showsListed first last),
      Route.fixed Get (Path.from "customers" |> .at "most") (() => mostListed)
    ]
    request

-- Running it

type Settings = { database: Postgres.Settings, port: Nat }

def Settings.read (): {Env, Fail} Settings :=
  let written := Env.getOr "THEATRE_PORT" "8080"
  {
    database = Postgres.Settings.fromEnv "THEATRE_DB",
    port = (written.toNat.filter (n => n ≤ 65535)).orFail
      "THEATRE_PORT: expected a number up to 65535, got '${written}'"
  }

def noted (notes: List Text): {IO} () := notes.forEach (note => IO.printError "the database: ${note}")

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let settings := Settings.read ()
        Sql.overPostgres settings.database Schema.current (tables := Tables.all) (notes := noted) (() =>
          Http.serveWith (port := settings.port) (request => respond request))))))

namespace Gym.Api
-- What the gym's service and its callers share: each call once, with the types that cross the wire.
import Std (Date, Instant, Json, List, Nat, Option, Spelling, Sql, Text)
import Std.Http (Endpoint, Hole, Path, Status)
import Std.Http.Method (Delete, Get, Post)

--| How a booking stands. `Held` and `Paid` take a place in the class. `Refunding` is given back, and the money
--| not yet; `Released` was never paid for.
type Standing = | Held | Paid | Released | Refunding | Refunded

def Standing.spelling: Spelling Standing :=
  Spelling.of (match
    | Held => "held"
    | Paid => "paid"
    | Released => "released"
    | Refunding => "refunding"
    | Refunded => "refunded")

instance Standing.json: Json.Codec Standing := Standing.spelling.json
instance Standing.stored: Sql.Stored Standing := Standing.spelling.stored

--| A class as a caller sees it, with the places that nobody holds or has paid for.
@[json]
type Listed = {
  @[json.digits] id: Nat,
  name: Text,
  starts: Instant,
  @[json.digits] cents: Nat,
  @[json.digits] free: Nat
}

@[json]
type Page = { classes: List Listed, next: Option Text }

--| A place that is held, and the address where the member pays for it.
@[json]
type ToPay = { @[json.digits] booking: Nat, pay: Text }

@[json]
type Booked = {
  @[json.digits] id: Nat,
  @[json.digits] class: Nat,
  @[json.digits] member: Nat,
  held: Instant,
  @[json.digits] cents: Nat,
  standing: Standing
}

--| How a booking stands after it was given back.
@[json]
type Cancelled = { standing: Standing }

--| What a request for classes may ask: from which day, and after which place in the list.
type Ask = { from: Option Date, after: Option Text }

def Paths.classes: Path Ask :=
  Path.of (from after => { from, after })
    |> .at "classes"
    |> .query .from (Hole.date "from")
    |> .query .after (Hole.text "after")
    |> .path

def Calls.classes: Endpoint Ask Page := Endpoint.on Get Paths.classes Page

--| Holds a place in a class.
def Calls.book: Endpoint Nat ToPay :=
  Endpoint.on Post (Path.from "classes" |> .hole (Hole.nat "id") |> .at "bookings") ToPay (status := Status.created)

def Calls.cancel: Endpoint Nat Cancelled := Endpoint.on Delete (Path.from "bookings" |> .hole (Hole.nat "id")) Cancelled

--| The caller's own bookings, the newest first.
def Calls.mine: Endpoint () (List Booked) :=
  Endpoint.fixed Get (Path.from "members" |> .at "me" |> .at "bookings") (List Booked)

--| Everybody's bookings, for staff.
def Calls.all: Endpoint () (List Booked) := Endpoint.fixed Get (Path.from "bookings") (List Booked)

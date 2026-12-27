namespace Workshop.Tables

--| What the workshop keeps, and its tables.
import Std (Bool, Date, Instant, Json, List, Nat, Option, Spelling, Sql, Text, byDecision)
import Workshop.Schema (Schema)

--| What somebody who signs in may do: the desk everything, a reader only look.
type Role = | Desk | Reader

def Role.spelling: Spelling Role :=
  Spelling.of (match
    | Desk => "desk"
    | Reader => "reader")

instance Role.stored: Sql.Stored Role := Role.spelling.stored

type Standing = | Booked | Cancelled

def Standing.spelling: Spelling Standing :=
  Spelling.of (match
    | Booked => "booked"
    | Cancelled => "cancelled")

instance Standing.stored: Sql.Stored Standing := Standing.spelling.stored
instance Standing.json: Json.Codec Standing := Standing.spelling.json

--| How far taking a deposit has come. `Owed` is before the payment API has
--| heard of it, and `Asked` from just before the first call until we know.
type Taking = | Owed | Asked | Paid | Failed | RefundOwed | Refunded | Void

def Taking.spelling: Spelling Taking :=
  Spelling.of (match
    | Owed => "owed"
    | Asked => "asked"
    | Paid => "paid"
    | Failed => "failed"
    | RefundOwed => "refund_owed"
    | Refunded => "refunded"
    | Void => "void")

instance Taking.stored: Sql.Stored Taking := Taking.spelling.stored
instance Taking.json: Json.Codec Taking := Taking.spelling.json

--| `token_hash` is the SHA-256 of the token they sign in with.
@[sql]
type Staff = { id: Nat, name: Text, token_hash: Text, role: Role }

@[sql]
type Booking = {
  id: Nat,
  customer: Text,
  bike: Text,
  day: Date,
  pence: Nat,
  state: Standing,
  reference: Option Text
}

@[sql]
type Deposit = {
  booking: Nat,
  pence: Nat,
  source: Text,
  state: Taking,
  payment: Option Text
}

--| Something a customer is to be told, not before `due`.
@[sql]
type Notice = { id: Nat, booking: Nat, body: Text, due: Instant, sent: Bool }

@[sql]
type Event = { id: Text, received: Instant }

type Shop = {
  staff: List Staff,
  bookings: List Booking,
  deposits: List Deposit,
  notices: List Notice,
  events: List Event
}

def Shop.empty: Shop := { staff = [], bookings = [], deposits = [], notices = [], events = [] }

def Shop.depositOf: Sql.Link Shop Deposit Booking := Sql.link .deposits .booking (to := .bookings) (key := .id)
def Shop.noticeOf: Sql.Link Shop Notice Booking := Sql.link .notices .booking (to := .bookings) (key := .id)

def Staffs.table: Sql.Table Shop Staff := Sql.table .staff (key := .id) |> .withMade .id |> .withUnique .token_hash

def Bookings.table: Sql.Table Shop Booking :=
  Sql.table .bookings (key := .id)
    |> .withMade .id
    |> .withUnique .reference
    |> .referredToBy Shop.depositOf
    |> .referredToBy Shop.noticeOf

def Deposits.table: Sql.Table Shop Deposit := Sql.table .deposits (key := .booking) |> .refersBy Shop.depositOf

def Notices.table: Sql.Table Shop Notice := Sql.table .notices (key := .id) |> .withMade .id |> .refersBy Shop.noticeOf

def Events.table: Sql.Table Shop Event := Sql.table .events (key := .id)

def Tables.all: List Sql.Described := [
  Staffs.table.described,
  Bookings.table.described,
  Deposits.table.described,
  Notices.table.described,
  Events.table.described
]

theorem tablesFit: Schema.current.faults Tables.all = [] := byDecision

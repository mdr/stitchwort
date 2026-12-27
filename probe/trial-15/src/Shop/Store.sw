namespace Shop.Store

-- The shop's tables, its queries and its writes.
import Std (Crypto, Date, Instant, List, Nat, Option, Secret, Spelling, Sql, Text, byDecision)
import Shop.Api (Standing)
import Shop.Schema (Schema)

--| Somebody who works here. The token they sign in with is kept nowhere, only its SHA-256.
@[sql]
type Clerk = { id: Nat, name: Text, tokenHash: Text }

@[sql]
type Bike = { id: Nat, name: Text }

--| `starts` and `ends` are both hired days.
@[sql]
type Hired = {
  id: Nat,
  bike: Nat,
  customer: Text,
  phone: Text,
  starts: Date,
  ends: Date,
  standing: Standing
}

--| How a reminder stands. `Unsure`: the provider may or may not have it, and it is too late to ask again safely.
type Progress = | Waiting | Accepted | Refused | Unsure

def Progress.spelling: Spelling Progress :=
  Spelling.of (match
    | Waiting => "waiting"
    | Accepted => "accepted"
    | Refused => "refused"
    | Unsure => "unsure")

instance Progress.stored: Sql.Stored Progress := Progress.spelling.stored

--| The one text message for a hire. Its words are kept, so that sending it again sends the same. `tried` is the
--| first time the provider may have got it, and it is of no use after `until`.
@[sql]
type Reminder = {
  hire: Nat,
  phone: Text,
  message: Text,
  until: Date,
  tried: Option Instant,
  standing: Progress
}

type Shop = {
  staff: List Clerk,
  bikes: List Bike,
  hires: List Hired,
  reminders: List Reminder
}

def Shop.bikeOf: Sql.Link Shop Hired Bike := Sql.link .hires .bike (to := .bikes) (key := .id)

def Shop.hireOf: Sql.Link Shop Reminder Hired := Sql.link .reminders .hire (to := .hires) (key := .id)

def Staff.table: Sql.Table Shop Clerk := Sql.table .staff (key := .id) |> .withMade .id |> .withUnique .tokenHash

def Bikes.table: Sql.Table Shop Bike := Sql.table .bikes (key := .id) |> .referredToBy Shop.bikeOf

def Hires.table: Sql.Table Shop Hired :=
  Sql.table .hires (key := .id)
    |> .withMade .id
    |> .refersBy Shop.bikeOf
    |> .referredToBy Shop.hireOf
    |> .withCheck "ends_not_before_start" (hire => hire.starts ≤ hire.ends)

def Reminders.table: Sql.Table Shop Reminder := Sql.table .reminders (key := .hire) |> .refersBy Shop.hireOf

def Tables.all: List Sql.Described :=
  [Staff.table.described, Bikes.table.described, Hires.table.described, Reminders.table.described]

theorem tablesFit: Schema.current.faults Tables.all = [] := byDecision

def clerkBy (token: Secret): Sql.Query Shop Clerk :=
  Staff.table.all |> .whereIs .tokenHash (Crypto.sha256Hex token.reveal)

def bikeById (id: Nat): Sql.Query Shop Bike := Bikes.table.all |> .whereIs .id id

def hireById (id: Nat): Sql.Query Shop Hired := Hires.table.all |> .whereIs .id id

--| The open hires that have a day in common with these days.
def outOn (starts ends: Date): Sql.Query Shop Hired :=
  Hires.table.all |> .whereIs .standing Open |> .where .starts (Sql.atMost ends) |> .where .ends (Sql.atLeast starts)

--| Those of one bike.
def inTheWay (bike: Nat) (starts ends: Date): Sql.Query Shop Hired := outOn starts ends |> .whereIs .bike bike

--| Those of one bike, but for hire `id` itself.
def inTheWayOf (id bike: Nat) (starts ends: Date): Sql.Query Shop Hired :=
  inTheWay bike starts ends |> .where .id (Sql.is id).not

def freeOn (starts ends: Date): Sql.Ordered Shop Bike Bike :=
  Bikes.table.all |> .whereNone (outOn starts ends) Shop.bikeOf.fromTarget |> .orderBy .id

--| Every hire, the newest first.
def newest: Sql.Ordered Shop Hired Hired := Hires.table.all |> .ordered (Sql.descending .id)

def hire (bike: Nat) (customer phone: Text) (starts ends: Date): Sql.Add Shop :=
  Hires.table.add (id => { id, bike, customer, phone, starts, ends, standing = Open })

--| Gives a hire other days, unless the bike is back.
def move (id: Nat) (starts ends: Date): Sql.Write Shop :=
  Hires.table.setThat [Sql.to .starts starts, Sql.to .ends ends] (((Sql.is id).on .id).and ((Sql.is Open).on .standing))

def giveBack (id: Nat): Sql.Write Shop := Hires.table.set [Sql.to .standing Returned] .id (Sql.is id)

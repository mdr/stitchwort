-- `Std.Sql` joined to `Std.Postgres` by hand (SW-7979): the parcel
-- service of examples/accept/sql-parcels.sw, its tables and writes as they
-- are there, with its booking and a query sent to a real PostgreSQL and
-- the answers printed as the texts the server gave. Reading rows into
-- records, and an ability to do the sending, come later; `send` and
-- `perform` below are all the joining there is. run.sh runs it:
--
--   $ stitchwort run parcels.sw -- PORT
--
-- output.txt is what run.sh printed against PostgreSQL 18.7, this
-- program's part last.
import Std (Bool, Clock, Entropy, IO, List, Nat, Net, Option, Postgres, Result, Sql, Text, Throw)
import Std.Postgres.Ended (Saved, Declined, NotSaved, NobodyKnows)
import Std.Sql.Value (Null, Words, Whole, Flag)

type Parcel = {
  id: Nat,
  tracking: Text,
  owner: Text,
  grams: Nat,
  courier: Option Nat,
  delivered: Bool
}
type Courier = { id: Nat, name: Text }
type Event = { id: Nat, parcel: Nat, kind: Text }
type Depot = {
  parcels: List Parcel,
  couriers: List Courier,
  events: List Event
}

def Depot.carriedBy: Sql.Link Depot Parcel Courier := {
  table = "parcels",
  column = Sql.field (.courier),
  rows = .parcels,
  target = "couriers",
  key = Sql.field (.id),
  targetRows = .couriers
}

def Depot.eventOf: Sql.Link Depot Event Parcel := {
  table = "events",
  column = Sql.field (.parcel),
  rows = .events,
  target = "parcels",
  key = Sql.field (.id),
  targetRows = .parcels
}

def Couriers.table: Sql.Table Depot Courier := {
  name = "couriers",
  shape = Sql.Shape.of ((id: Nat) (name: Text) => { id, name }) |> .with (.id) |> .with (.name),
  whole = courier => byComputing,
  key = Sql.unique (.id),
  referredBy = [Depot.carriedBy.back],
  rows = .couriers,
  put = depot rows => { depot | couriers = rows },
  stored = depot rows => byComputing
}

def Parcels.table: Sql.Table Depot Parcel := {
  name = "parcels",
  shape = Sql.Shape.of ((id: Nat) (tracking owner: Text) (grams: Nat) (courier: Option Nat) (delivered: Bool) =>
    { id, tracking, owner, grams, courier, delivered })
    |> .with (.id)
    |> .with (.tracking)
    |> .with (.owner)
    |> .with (.grams)
    |> .with (.courier)
    |> .with (.delivered),
  whole = parcel => byComputing,
  key = Sql.unique (.id),
  unique = [Sql.unique (.tracking)],
  references = [Depot.carriedBy.out],
  referredBy = [Depot.eventOf.back],
  rows = .parcels,
  put = depot rows => { depot | parcels = rows },
  stored = depot rows => byComputing
}

def Events.table: Sql.Table Depot Event := {
  name = "events",
  shape = Sql.Shape.of ((id parcel: Nat) (kind: Text) => { id, parcel, kind })
    |> .with (.id)
    |> .with (.parcel)
    |> .with (.kind),
  whole = event => byComputing,
  key = Sql.unique (.id),
  references = [Depot.eventOf.out],
  rows = .events,
  put = depot rows => { depot | events = rows },
  stored = depot rows => byComputing
}

def parcelById (id: Nat): Sql.Query Depot Parcel := Parcels.table.all |> .whereIs (.id) id

def parcelsOf (owner: Text) (atLeast: Nat): Sql.Ordered Depot Parcel Parcel :=
  Parcels.table.all
    |> .whereIs (.owner) owner
    |> .where (.grams) (Sql.atLeast atLeast)
    |> .orderBy (.grams)
    |> .thenBy (Sql.ascending (.id))

def book (parcel: Parcel): Sql.Write Depot := Parcels.table.insert parcel

def deliver (id event: Nat): Sql.Write Depot :=
  Parcels.table.set [Sql.to (.delivered) True] ((Sql.is id).on (.id))
    |> .then (Events.table.insert { id = event, parcel = id, kind = "delivered" })

--| A statement as it goes on the wire: the text as it is, each value as
--| text, with its type left to the server.
def send (statement: Sql.Statement): Postgres.Query := {
  text = statement.text,
  values = statement.values.map (match
    | Null => None
    | Words text => Some text
    | Whole number => Some "${number}"
    | Flag flag => Some (if flag then "true" else "false"))
}

--| A write's steps, in order, inside a transaction: a step that asks for
--| its clash and gets no row back (or, for a read sent ahead of a write,
--| too many) refuses with it, which takes the steps before it back, as
--| [`Sql.Write`] requires of whoever runs it.
def performSteps: List Sql.Step → {Postgres.Asking, Throw Sql.Clash} ()
  | [] => ()
  | [step, ..rest] =>
    let answer := Postgres.Asking.ask (send step.statement)
    let refused := match step.noRow, step.atRows with
      | Some clash, _ if answer.rows.isEmpty => Some clash
      | _, Some (count, clash) if count ≤ answer.rows.length => Some clash
      | _, _ => None
    match refused with
      | Some clash => Throw.throw clash
      | None => performSteps rest

def perform (write: Sql.Write db) (): {Postgres.Asking, Throw Sql.Clash} () := match write.refused with
  | Some clash => Throw.throw clash
  | None => performSteps write.steps

def tables: List Postgres.Query :=
  ["drop table if exists events, parcels, couriers",
        "create table couriers (id bigint primary key, name text not null)",
        "create table parcels (id bigint primary key, tracking text not null unique, owner text not null, grams bigint not null, courier bigint references couriers (id), delivered boolean not null)",
        "create table events (id bigint primary key, parcel bigint not null references parcels (id), kind text not null)"].map
      Postgres.Query.plain

def parcel (id: Nat) (tracking owner: Text) (grams: Nat) (courier: Option Nat): Parcel :=
  { id, tracking, owner, grams, courier, delivered = False }

--| Performs `write` as one transaction and prints how it ended.
def save (label: Text) (connection: Postgres.Connection) (write: Sql.Write Depot):
    {Net, Clock, IO} Postgres.Connection :=
  let (ended, after) := connection.transaction (tries := 3) (perform write)
  let how := match ended with
    | Saved _ => "saved"
    | Declined clash => "refused, ${clash}"
    | NotSaved why => "not saved, ${why.describe}"
    | NobodyKnows why => "nobody knows, ${why.describe}"
  IO.print "${label}: ${how}"
  after

--| Sends a statement and prints it, its values and the rows that came back.
def show (label: Text) (connection: Postgres.Connection) (statement: Sql.Statement):
    {Net, Clock, IO} Postgres.Connection :=
  let (answer, after) := connection.ask (send statement)
  IO.print "${label}:"
  IO.print "  ${statement.text}"
  IO.print "  values ${(send statement).values.map (.getOr "null")}"
  match answer with
    | Ok found => found.rows.forEach (row => IO.print "  row ${row.map (.getOr "null")}")
    | Err failure => IO.print "  ${failure.describe}"
  after

def parcels (connection: Postgres.Connection): {Net, Clock, IO} () :=
  let (made, ready) := connection.run tables
  let how := match made with
    | Ok _ => "made"
    | Err failure => failure.describe
  IO.print "tables: ${how}"
  let swift := save "a courier" ready (Couriers.table.insert { id = 7, name = "Swift" })
  let first := save "book SW1 for ada" swift (book (parcel 1 "SW1" "ada" 1200 (Some 7)))
  let second := save "book SW2 for ada" first (book (parcel 2 "SW2" "ada" 20 None))
  let third := save "book SW3 for bob" second (book (parcel 3 "SW3" "bob" 500 (Some 7)))
  let taken := save "book SW1 again, as parcel 4" third (book (parcel 4 "SW1" "cy" 5 None))
  let missing := save "book SW4 with a courier that isn't there" taken (book (parcel 4 "SW4" "cy" 5 (Some 9)))
  let delivered := save "deliver parcel 2, with its event" missing (deliver (id := 2) (event := 1))
  let nobody := save "deliver parcel 9, which isn't there" delivered (deliver (id := 9) (event := 2))
  let owned := show "ada's parcels of 10 g and over, lightest first" nobody (parcelsOf "ada" 10).statement
  let one := show "parcel 3" owned (parcelById 3).statement
  let events := show "events" one Events.table.all.statement
  let _ := events.close
  ()

def main (): {IO} () := Entropy.system (() =>
  Net.real (() =>
    Clock.real (() =>
      match (IO.args ()).map .toNat with
        | [Some port] =>
          (match Postgres.connect { address = { host = "127.0.0.1", port }, user = "desk", database = "desk" } with
            | Err failure => IO.print "can't connect: ${failure.describe}"
            | Ok connection => parcels connection)
        | _ => IO.print "usage: stitchwort run parcels.sw -- PORT")))

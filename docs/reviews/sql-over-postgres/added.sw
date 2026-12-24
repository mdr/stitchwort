-- Adds, whose key the database makes, through `Sql.overPostgres` on a
-- real PostgreSQL (SW-8010): alone, inside a transaction, refused by a
-- constraint, with a later step refused by a constraint, and with a later
-- step refused before it is sent; then the tables are read. Each line says
-- what happened without the number made, which no database promises, and
-- the same lines are asked of `Sql.onModel`, both ways. added.sh runs it.

import Std (Bool, Clock, Entropy, Fail, IO, List, Nat, Net, Option, Postgres, Result, Sql, Text, Throw)
import Std.Sql.Way (Kept, Reversed)

type Parcel = { id: Nat, tracking: Text }
type Label = { code: Text, parcel: Nat }
type Depot = { parcels: List Parcel, labels: List Label }

def Parcels.id: Sql.Column Parcel Nat := { name = "id", get = .id, put = r x => { r | id = x } }
def Parcels.tracking: Sql.Column Parcel Text :=
  { name = "tracking", get = .tracking, put = r x => { r | tracking = x } }
def Labels.code: Sql.Column Label Text := { name = "code", get = .code, put = r x => { r | code = x } }
def Labels.parcel: Sql.Column Label Nat := { name = "parcel", get = .parcel, put = r x => { r | parcel = x } }

def Parcels.table: Sql.Table Depot Parcel := {
  name = "parcels",
  shape = Sql.Shape.of ((id: Nat) (tracking: Text) => { id, tracking }) |> .with Parcels.id |> .with Parcels.tracking,
  whole = parcel => byComputing,
  key = Parcels.id.unique,
  unique = [Parcels.tracking.unique],
  made = Some Parcels.id,
  rows = .parcels,
  put = depot rows => { depot | parcels = rows },
  stored = depot rows => byComputing
}

def Labels.table: Sql.Table Depot Label := {
  name = "labels",
  shape = Sql.Shape.of ((code: Text) (parcel: Nat) => { code, parcel }) |> .with Labels.code |> .with Labels.parcel,
  whole = label => byComputing,
  key = Labels.code.unique,
  rows = .labels,
  put = depot rows => { depot | labels = rows },
  stored = depot rows => byComputing
}

--| The tables as added.sh makes them.
def schema: Sql.Schema := {
  tables = [
    {
      name = "parcels",
      columns = [
        { name = "id", kind = Sql.Kind.IntegerKind, nullable = False, made = True },
        { name = "tracking", kind = Sql.Kind.TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [["tracking"]],
      references = []
    },
    {
      name = "labels",
      columns = [
        { name = "code", kind = Sql.Kind.TextKind, nullable = False },
        { name = "parcel", kind = Sql.Kind.IntegerKind, nullable = False }
      ],
      key = ["code"],
      unique = [],
      references = []
    }
  ]
}

def parcel (tracking: Text): Sql.Add Depot := Parcels.table.add (id => { id, tracking })

--| How an add ended, without the number.
def how: (saved: Result Nat Sql.Clash) → Text
  | Ok _ => "saved, and a number made"
  | Err clash => "refused: ${clash}"

--| A parcel and its label as two operations of one transaction.
def labelled (tracking code: Text): {Sql Depot, Fail, Throw Sql.Clash} Nat := Sql.transaction (() =>
  match (parcel tracking).save with
    | Err clash => Throw.throw clash
    | Ok id =>
      match (Labels.table.insert { code, parcel = id }).save with
        | Err clash => Throw.throw clash
        | Ok _ => id)

def trial (): {Sql Depot, Fail} List Text :=
  let alone := (parcel "SW1").save
  let inside := Throw.toResult (() => labelled "SW2" "L1")
  let taken := (parcel "SW1").save
  let later := (parcel "SW3" |> .then (id => Labels.table.insert { code = "L1", parcel = id })).save
  let unfit := (parcel "SW4" |> .then (id => Parcels.table.insert { id, tracking = "SW5" })).save
  let parcels := Parcels.table.all.fetch
  let labels := Labels.table.all.fetch
  let of := (label: Label) =>
    (parcels.filter (p => p.id == label.parcel)).map (p => "${label.code} is on ${p.tracking}")
  [
    "alone: ${how alone}",
    "inside a transaction, with a label that uses the number: ${how inside}",
    "the two numbers differ: ${!(alone == inside)}",
    "a tracking code already taken: ${how taken}",
    "a later step refused by the database (the label's code is taken): ${how later}",
    "a later step refused before it is sent (a number given for a made column): ${how unfit}",
    "parcels afterwards: ${(parcels.map (.tracking)).sort.joinWith ", "}",
    "labels afterwards: ${(labels.flatMap of).sort.joinWith ", "}"
  ]

def onModel (way: Sql.Way): Result (List Text) Text :=
  (Sql.onModel ({ parcels = [], labels = [] }: Depot) way (() => Fail.toResult trial)).snd

def run (settings: Postgres.Settings): {Net, Clock, Entropy, IO} () :=
  match Fail.toResult (() => Sql.overPostgres settings schema trial) with
    | Err why => IO.print "failed: ${why}"
    | Ok lines =>
      lines.forEach IO.print
      IO.print "the model says the same lines, rows kept in order: ${onModel Kept == Ok lines}"
      IO.print "the model says the same lines, rows reversed: ${onModel Reversed == Ok lines}"

def main (): {IO, Fail, Partial} () := match IO.args () with
  | [port] if port.toNat.isSome => Net.real (() =>
    Entropy.system (() =>
      Clock.real (() =>
        run { address = { host = "127.0.0.1", port = port.toNat.getOr 0 }, user = "desk", database = "desk" })))
  | _ => IO.print "usage: PORT"

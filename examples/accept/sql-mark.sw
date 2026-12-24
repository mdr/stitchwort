-- `@[sql]` on a record gives its columns, one for each field in order, so a
-- table of it needs no shape written out.
namespace SqlMark

import Std (Bool, Date, Instant, Json, List, Nat, Option, Result, SafeNat, Sql, Text, byComputing)
import Std.Sql.Kind (TextKind)

type Status = | Waiting | Paid

def Status.name: (status: Status) → Text
  | Waiting => "waiting"
  | Paid => "paid"

def Status.read: (text: Option Text) → Result Status Sql.Wrong
  | Some "waiting" => Ok Waiting
  | Some "paid" => Ok Paid
  | Some _ => Err Sql.Wrong.Unreadable
  | None => Err Sql.Wrong.IsNull

--| A type of the program's own is a column by its stored form.
instance Status.stored: Sql.Stored Status := {
  kind = TextKind,
  nullable = False,
  write = status => Sql.Value.Words status.name,
  read = Status.read,
  fits = status => True,
  back = cases
}

@[sql]
type Runner = {
  id: Nat,
  name: Text,
  club: Option Nat,
  entered: Date,
  finished: Option Instant,
  status: Status,
  withdrawn: Bool := False
}

--| Two marks on one record, each for its own purpose.
@[json, sql]
type Club = { @[json.digits] id: Nat, @[json.name "clubName"] name: Text }

type Race = { runners: List Runner, clubs: List Club }

def Runners.table: Sql.Table Race Runner := Sql.tableOf "runners" (.runners) (key := (.id)) |> .withMade (.id)

def Clubs.table: Sql.Table Race Club := Sql.tableOf "clubs" (.clubs) (key := (.id)) |> .withUnique (.name)

--| The same table with its columns written out.
def Runners.byHand: Sql.Table Race Runner :=
  Sql.table "runners"
    (.runners)
    (Sql.Shape.of (id name club entered finished status withdrawn =>
      { id, name, club, entered, finished, status, withdrawn })
      |> .with (.id)
      |> .with (.name)
      |> .with (.club)
      |> .with (.entered)
      |> .with (.finished)
      |> .with (.status)
      |> .with (.withdrawn))
    (key := (.id))
    |> .withMade (.id)

theorem Runners.sameByHand: Runners.table = Runners.byHand := byComputing

test "a column's name is the field's, whatever JSON calls it" :=
  Clubs.table.columns.map .name == ["id", "name"]
    ∧ Json.encodeText ({ id = 7, name = "Harriers" }: Club) == "{\"id\":7,\"clubName\":\"Harriers\"}"

test "an Option is a column that may be null" :=
  Runners.table.columns.filter .nullable |> .map .name == ["club", "finished"]

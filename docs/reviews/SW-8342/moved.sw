-- One row of a partitioned table, which this program and another connection
-- both move between two partitions and count on (partitioned.sh). No count
-- may be lost, whichever partition the row is in when they meet.
--
--   stitchwort run moved.sw -- PORT TURNS
import Std (Bool, Clock, Entropy, Fail, IO, List, Nat, Net, Option, Postgres, Result, Sql, Text, Throw)
import Std.Sql.Kind (IntegerKind)

@[sql]
type Seat = { id: Nat, hits: Nat }

type Hall = { seats: List Seat }

def schema: Sql.Schema := {
  tables = [
    {
      name = "seats",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False },
        { name = "hits", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = []
    }
  ]
}

def Seats.table: Sql.Table Hall Seat := Sql.table .seats (key := .id)

--| The write of one turn: a count on the row where it is, or a count and a
--| move to the other partition.
def hit (turn: Nat) (seat: Seat): Sql.Write Hall :=
  if turn % 2 == 0 then Seats.table.changeExisting { seat | hits = seat.hits + 1 }
  else Seats.table.setExisting [Sql.to .id (8 - seat.id), Sql.to .hits (seat.hits + 1)] .id (Sql.is seat.id)

def turned (turn: Nat): {Sql Hall, Fail} Text :=
  match Throw.toResult (() =>
    Sql.transaction
      ((() =>
        match Seats.table.all.first.fetch with
          | None => "no row"
          | Some seat =>
            match (hit turn seat).save with
              | Ok _ => "saved"
              | Err clash => "${clash}"): () → {Sql Hall, Fail, Throw Text} Text)) with
    | Ok answer => answer
    | Err why => why

def tally (answers: List Text): List Text :=
  answers.uniqueDecEq.map (answer => "  ${(answers.filter (other => other == answer)).length} turns: ${answer}")

def trial (turns: Nat): {Sql Hall} List Text :=
  tally
    ((List.range 0 turns).map (turn =>
      match Fail.toResult (() => turned turn) with
        | Ok answer => answer
        | Err why => "failed: ${why}"))

def main (): {IO, Fail} () := match (IO.args ()) with
  | [port, turns] =>
    let lines := Net.real (() =>
      Entropy.system (() =>
        Clock.real (() =>
          Sql.overPostgres
            { address = { host = "127.0.0.1", port = port.toNat.getOr 0 }, user = "desk", database = "moved" }
            schema
            (tries := 50)
            (tables := [Seats.table.described])
            (() => trial (turns.toNat.getOr 0)))))
    lines.sort.forEach IO.print
  | _ => Fail.fail "usage: PORT TURNS"

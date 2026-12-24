-- An insert whose key another connection keeps taking and giving back
-- (gap.sh). The row in the way may go between the insert that gave no row
-- and the question whether a row shares its key, and that must never be
-- told as a hidden rule.
--
--   stitchwort run gap.sw -- PORT COUNT alone|inside
--
-- `alone` saves each insert by itself; `inside` in a transaction that
-- reads the seats first and notes what it was told.
import Std (Clock, Entropy, Fail, IO, List, Nat, Net, Postgres, Result, Sql, Text, Throw)
import Std.Sql.Kind (IntegerKind)

type Seat = { id: Nat }

type Hall = { seats: List Seat, notes: List Seat }

def one (name: Text): Sql.Schema.Table := {
  name,
  columns = [{ name = "id", kind = IntegerKind, nullable = False }],
  key = ["id"],
  unique = [],
  references = []
}

def shape: Sql.Shape Seat Seat := Sql.Shape.of (id => { id }) |> .with (.id)

def Seats.table: Sql.Table Hall Seat := Sql.table "seats" (.seats) shape (whole := seat => byComputing) (key := (.id))

def Notes.table: Sql.Table Hall Seat := Sql.table "notes" (.notes) shape (whole := seat => byComputing) (key := (.id))

def told (saved: Result () Sql.Clash): Text := match saved with
  | Ok _ => "saved"
  | Err clash => "${clash}"

def alone (turn: Nat): {Sql Hall, Fail} Text := told (Seats.table.insert { id = 9 }).save

def inside (turn: Nat): {Sql Hall, Fail} Text :=
  match Throw.toResult (() =>
    Sql.transaction
      ((() =>
        let _ := (Seats.table.all.total Sql.count).fetch
        let answer := told (Seats.table.insert { id = 9 }).save
        let _ := (Notes.table.insert { id = turn }).save
        answer): () → {Sql Hall, Fail, Throw Text} Text)) with
    | Ok answer => answer
    | Err why => why

def tally (answers: List Text): List Text :=
  answers.uniqueDecEq.map (answer => "  ${(answers.filter (other => other == answer)).length} times: ${answer}")

def trial (count: Nat) (one: Nat → {Sql Hall, Fail} Text): {Sql Hall} List Text :=
  tally
    ((List.range 0 count).map (turn =>
      match Fail.toResult (() => one turn) with
        | Ok answer => answer
        | Err why => "failed: ${why}"))

def main (): {IO, Fail} () := match (IO.args ()) with
  | [port, count, how] =>
    let lines := Net.real (() =>
      Entropy.system (() =>
        Clock.real (() =>
          Sql.overPostgres
            { address = { host = "127.0.0.1", port = port.toNat.getOr 0 }, user = "desk", database = "desk" }
            { tables = [one "seats", one "notes"] }
            (tries := 50)
            (() => trial (count.toNat.getOr 0) (if how == "alone" then alone else inside)))))
    lines.sort.forEach IO.print
  | _ => Fail.fail "usage: PORT COUNT alone|inside"

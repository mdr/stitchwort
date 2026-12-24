-- A real serialization failure (40001) through `Sql.overPostgres`
-- (SW-8020, item 5). One transaction reads the seats and books one. A
-- handler written for this test stands between it and the database's
-- handler, and after the transaction's first read lets a rival, on a
-- connection of its own, read the seats and book one too. PostgreSQL then
-- takes the first transaction back, and `Sql.overPostgres` runs it again.
-- What happened is noted in a `State` handled outside the database's
-- handler, which a run again does not put back. conflict.sh runs it.

import Std (Bool, Clock, Entropy, Fail, IO, List, Nat, Net, Option, Postgres, Result, Sql, State, Text, Throw)
import Std.Sql.Answer (Cells)
import Std.Postgres.Ended (Saved, Declined, NotSaved, NobodyKnows)

def plain (text: Text): Sql.Statement := { text, values = [] }

theorem kept ∀ (state after: ()) (saved: Ok state = (Ok after: Result () Sql.Clash)): after = state :=
  match state, after with | (), () => byComputing

def writing (text: Text): Sql.Write () :=
  { steps = [{ statement = plain text }], apply = Ok, does = state => state, saves = kept }

def seats (): {Sql (), Fail} List Text := match Sql.ask (plain "select who from seats order by who") with
  | Cells _ rows => rows.map (row => (row.map (cell => cell.getOr "NULL")).joinWith ",")
  | Sql.Answer.Broken why => Fail.fail why
  | _ => Fail.fail "the model answered"

--| Books the next seat for ada, numbered by how many are taken.
def book (): {Sql (), Fail, Throw Text} Text :=
  let taken := seats ()
  let _ := (writing "insert into seats values ('ada${taken.length}')").save
  "ada saw ${taken.length} taken"

def rival (): {Postgres.Asking, Throw Text} Text :=
  let seen := (Postgres.Asking.ask { text = "select who from seats" }).rows.length
  let _ := Postgres.Asking.ask { text = "insert into seats values ('rival')" }
  "the rival saw ${seen} taken"

-- The rival draws its own random bytes: a program run by `Sql.overPostgres`
-- can't say `Entropy` in its row, which the handler's own row names.
def rivalBooks (settings: Postgres.Settings): {Net, Clock, IO} Text :=
  match Entropy.system (() => Postgres.connect settings) with
    | Err failure => "the rival can't connect: ${failure.describe}"
    | Ok connection =>
      let (ended, after) := connection.transaction (tries := 1) rival
      let _ := after.close
      match ended with
        | Saved said => "${said}, and committed"
        | Declined why => why
        | NotSaved why => "the rival was not saved: ${why.describe}"
        | NobodyKnows _ => "the rival: nobody knows"

--| Passes every operation on, noting each read, and after the first read
--| of all lets the rival book.
def withRival (settings: Postgres.Settings) (prog: () → {Sql (), Net, Clock, IO, State (List Text) | e} a):
    {Sql (), Net, Clock, IO, State (List Text) | e} a :=
  handle prog () with
    | return value => value
    | Sql.ask statement, resume =>
      let answer := Sql.ask statement
      let first := (State.get ()).isEmpty
      State.modify (notes => notes ++ ["a read by ada's transaction"])
      if first then
        let said := rivalBooks settings
        State.modify (notes => notes ++ [said])
      resume answer
    | Sql.write write, resume => resume (Sql.write write)
    | Sql.add add, resume => resume (Sql.add add)
    | Sql.mark mark, resume => resume (Sql.mark mark)

def schema: Sql.Schema := {
  tables = [
    {
      name = "seats",
      columns = [{ name = "who", kind = Sql.Kind.TextKind, nullable = True }],
      key = [],
      unique = [],
      references = []
    }
  ]
}

def run (settings: Postgres.Settings): {Net, Clock, Entropy, IO} () :=
  let (notes, ended) := State.run ([]: List Text) (() =>
    Fail.toResult (() =>
      Sql.overPostgres settings schema (() =>
        withRival settings (() =>
          let booked := match Throw.toResult (() => Sql.transaction book) with
            | Ok said => said
            | Err why => "refused: ${why}"
          "${booked}; the seats now: ${(seats ()).joinWith ", "}"))))
  notes.forEach IO.print
  match ended with
    | Ok said => IO.print said
    | Err why => IO.print "failed: ${why}"

def main (): {IO, Fail, Partial} () := match IO.args () with
  | [port] if port.toNat.isSome => Net.real (() =>
    Entropy.system (() =>
      Clock.real (() =>
        run { address = { host = "127.0.0.1", port = port.toNat.getOr 0 }, user = "desk", database = "desk" })))
  | _ => IO.print "usage: PORT"

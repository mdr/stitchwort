-- A rule in a table's declaration (`.withCheck`) on the model and on a real
-- PostgreSQL. checks.sh runs this:
--
--   stitchwort run checks.sw -- PORT DATABASE all        each write, on both
--   stitchwort run checks.sw -- PORT DATABASE between    a rival between the read and the write
--   stitchwort run checks.sw -- PORT DATABASE starts|ends ROWS    one side of a race
import Std (Clock, Entropy, Fail, IO, List, Nat, Net, Option, Postgres, Result, Sql, Text, Throw)
import Std.Sql.Kind (IntegerKind)

@[sql]
type Booking = { id: Nat, room: Nat, starts: Nat, ends: Nat }

type Hall = { bookings: List Booking }

def Bookings.table: Sql.Table Hall Booking :=
  Sql.table .bookings (key := .id)
    |> .withMade .id
    |> .withCheck "ends_after_start" (booking => booking.starts < booking.ends)

def number (name: Text): Sql.Schema.Column := { name, kind = IntegerKind, nullable = False }

def schema: Sql.Schema := {
  tables = [
    {
      name = "bookings",
      columns = [{ number "id" | made = True }, number "room", number "starts", number "ends"],
      key = ["id"],
      unique = [],
      references = [],
      checks = ["CHECK ((starts < ends))"]
    }
  ]
}

def told: Result a Sql.Clash → Text
  | Ok _ => "saved"
  | Err clash => "${clash}"

--| What a write came to, a failure of the database's too.
def tried (write: () → {Sql Hall, Fail} Result a Sql.Clash): {Sql Hall} Text := match Fail.toResult write with
  | Ok answer => told answer
  | Err why => "FAILED: ${why}"

def booked (room starts ends: Nat): {Sql Hall} Text :=
  tried (() => (Bookings.table.add (id => { id, room, starts, ends })).save)

def saved (write: Sql.Write Hall): {Sql Hall} Text := tried (() => write.save)

def moved (changes: List (Sql.Change Booking)) (id: Nat): {Sql Hall} Text :=
  saved (Bookings.table.set changes .id (Sql.is id))

--| The number of the `place`th booking, or 0. The model gives other numbers
--| than PostgreSQL, so none is written here.
def numbered (place: Nat): {Sql Hall, Fail} Nat :=
  let rows := (Bookings.table.all |> .orderBy .id).fetch
  (rows.get place).map .id |> .getOr 0

--| Each kind of write, one after another, and what the table then holds.
@[allow "split-transaction"] -- nobody else writes meanwhile
def writes (): {Sql Hall, Fail} List Text :=
  let adds := [
    "add 10 to 12: ${booked (room := 4) (starts := 10) (ends := 12)}",
    "add 20 to 30: ${booked (room := 4) (starts := 20) (ends := 30)}",
    "add 40 to 41, in another room: ${booked (room := 5) (starts := 40) (ends := 41)}",
    "add 20 to 20: ${booked (room := 4) (starts := 20) (ends := 20)}"
  ]
  let first := numbered 0
  let second := numbered 1
  let third := numbered 2
  adds
    ++ [
      "set the start of the first to 12: ${moved [Sql.to .starts 12] first}",
      "set the start of the first to 11: ${moved [Sql.to .starts 11] first}",
      "set the end of the second to 5: ${moved [Sql.to .ends 5] second}",
      "set both of the second, 3 to 5: ${moved [Sql.to .starts 3, Sql.to .ends 5] second}",
      "set the end of all in room 4 to 11: ${saved (Bookings.table.set [Sql.to .ends 11] .room (Sql.is 4))}",
      "set the end of all in room 4 to 13: ${saved (Bookings.table.set [Sql.to .ends 13] .room (Sql.is 4))}",
      "set the end of none to 0: ${saved (Bookings.table.set [Sql.to .ends 0] .room (Sql.is 9))}",
      "change the third to 7 to 6: ${saved (Bookings.table.change { id = third, room = 5, starts = 7, ends = 6 })}",
      "change the third to 6 to 9: ${saved (Bookings.table.change { id = third, room = 5, starts = 6, ends = 9 })}",
      "two writes, the second refused: ${saved (Bookings.table.set [Sql.to .room 3] .id (Sql.is first) |> .then (Bookings.table.set [Sql.to .starts 99] .id (Sql.is second)))}",
      "then, room, start and end: ${(Bookings.table.all |> .orderBy .id).fetch.map (row => (row.room, row.starts, row.ends))}"
    ]

--| Sets the start, having read the row. Between the two a rival moves the
--| end down, if it is still 30: the database's function `rival` does that on
--| a connection of its own, so it is saved at once and this transaction
--| doesn't see it.
def between (): {Sql Hall, Fail} Text :=
  match Throw.toResult (() =>
    Sql.transaction
      ((() =>
        let Some row := (Bookings.table.all |> .whereIs .id 1).first.fetch else Fail.fail "no booking"
        let _ := Sql.ask { text = "select rival()", values = [] }
        let answer := (Bookings.table.set [Sql.to .starts 20] .id (Sql.is 1)).save
        "read ${row.starts} to ${row.ends}, then set the start to 20: ${told answer}"): ()
        → {Sql Hall, Fail, Throw Text} Text)) with
    | Ok said => said
    | Err why => why

--| Goes through the rows, one write to each, and counts the answers.
def side (change: Sql.Change Booking) (rows: Nat): {Sql Hall} Text :=
  let answers := (1 ..= rows).map (id => moved [change] id)
  let refused := "CheckFails \"bookings\" \"ends_after_start\""
  let count := (answer: Text) => (answers.filter (== answer)).length
  let others := answers.filter (answer => answer != "saved" && answer != refused)
  "${count "saved"} saved, ${count refused} refused, ${others.length} otherwise"

def ran (settings: Postgres.Settings) (what: List Text): {Net, Clock, Entropy, Fail, IO} () :=
  Sql.overPostgres settings schema
    (tables := [Bookings.table.described])
    [db := Hall]
    (tries := 50)
    (notes := notes => notes.forEach (note => IO.print "  note: ${note}"))
    (() =>
      match what with
        | ["all"] =>
          let real := writes ()
          let (_, model) := Sql.onModel ({ bookings = [] }: Hall) Sql.Way.Kept (() => Fail.toResult writes)
          real.forEach (line => IO.print "  ${line}")
          let lines := match model with
            | Ok lines => lines
            | Err why => [why]
          if real == lines then IO.print "  the model says the same"
          else (lines.filter (line => line ∉ real)).forEach (line => IO.print "  the model says instead: ${line}")
        | ["between"] => IO.print "  ${between ()}"
        | ["starts", rows] => IO.print "  starts to 20: ${side (Sql.to .starts 20) (rows.toNat.getOr 0)}"
        | ["ends", rows] => IO.print "  ends to 10: ${side (Sql.to .ends 10) (rows.toNat.getOr 0)}"
        | _ => IO.print "usage: see checks.sh")

def main (): {IO} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      match IO.args () with
        | [port, database, ..what] =>
          let settings: Postgres.Settings :=
            { address = { host = "127.0.0.1", port = port.toNat.getOr 0 }, user = "desk", database }
          (match Fail.toResult (() => ran settings what) with
            | Ok _ => ()
            | Err why => IO.print "  did not start: ${why}")
        | _ => IO.print "usage: see checks.sh")))

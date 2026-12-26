import Sql.Clash (Taken, CantHold, CheckFails, NoSuchRow)
import Sql.Value (Whole)

@[sql]
type Sql.Table.Checked.Booking = {
  id: Nat,
  room: Nat,
  starts: Nat,
  ends: Option Nat
}

type Sql.Table.Checked.Hall = { bookings: List Sql.Table.Checked.Booking }

--| A booking ends after it starts, if its end is known, and no room is 13.
def Sql.Table.Checked.bookings: Sql.Table Sql.Table.Checked.Hall Sql.Table.Checked.Booking :=
  Sql.table .bookings (key := .id)
    |> .withCheck "ends_after_start" (booking => booking.ends.all (ends => booking.starts < ends))
    |> .withCheck "no_thirteen" (booking => booking.room != 13)

def Sql.Table.Checked.hall: Sql.Table.Checked.Hall := {
  bookings = [
    { id = 1, room = 4, starts = 10, ends = Some 12 },
    { id = 2, room = 4, starts = 20, ends = Some 30 },
    { id = 3, room = 5, starts = 40, ends = None }
  ]
}

test "Sql.Table.withCheck: a whole row that breaks a rule is refused before anything is sent, by the rule's name" :=
  let table := Sql.Table.Checked.bookings
  let hall := Sql.Table.Checked.hall
  let late := table.insert { id = 9, room = 4, starts = 20, ends = Some 20 }
  let both := table.insert { id = 9, room = 13, starts = 20, ends = Some 20 }
  late.apply hall == Err (CheckFails "bookings" "ends_after_start")
    ∧ late.refused == Some (CheckFails "bookings" "ends_after_start")
    ∧ late.steps.isEmpty
    ∧ late.judges.isEmpty
    -- Of two broken rules the first declared is named, and a rule comes before a taken key.
    ∧ both.apply hall == Err (CheckFails "bookings" "ends_after_start")
    ∧ (table.insert { id = 1, room = 13, starts = 1, ends = None }).apply hall
      == Err (CheckFails "bookings" "no_thirteen")
    ∧ (table.insert { id = 9, room = 4, starts = 20, ends = None }).apply hall |> .isOk
    ∧ (table.change { id = 2, room = 4, starts = 30, ends = Some 30 }).apply hall
      == Err (CheckFails "bookings" "ends_after_start")
    ∧ (table.change { id = 2, room = 4, starts = 29, ends = Some 30 }).apply hall |> .isOk

test "Sql.Table.withCheck: a set is judged on each row it changes, as the row will be" :=
  let table := Sql.Table.Checked.bookings
  let hall := Sql.Table.Checked.hall
  let set := (changes: List (Sql.Change Sql.Table.Checked.Booking)) (id: Nat) =>
    (table.set changes .id (Sql.is id)).apply hall
  let refused := Err (CheckFails "bookings" "ends_after_start")
  set [Sql.to .starts 12] 1 == refused
    ∧ (set [Sql.to .starts 11] 1).isOk
    ∧ (set [Sql.to .starts 12] 2).isOk
    ∧ (set [Sql.to .starts 12, Sql.to .ends (Some 13)] 1).isOk
    ∧ (set [Sql.to .starts 99] 3).isOk
    -- Many rows: one that would break it refuses them all, and a row that isn't changed isn't looked at.
    ∧ (table.set [Sql.to .starts 15] .room (Sql.is 4)).apply hall == refused
    ∧ (table.set [Sql.to .starts 15] .id (Sql.atLeast 2)).apply hall |> .isOk
    ∧ (table.set [Sql.to .starts 15] .room (Sql.is 77)).apply hall == Ok hall
    ∧ (table.setExisting [Sql.to .starts 15] .room (Sql.is 77)).apply hall == Err (NoSuchRow "bookings")
    ∧ (table.setExisting [Sql.to .starts 15] .id (Sql.is 1)).apply hall == refused
    -- A row from before that breaks the rule is judged when it is changed, and may be deleted.
    ∧ (table.set [Sql.to .room 5] .id (Sql.is 1)).apply { bookings = [{ id = 1, room = 4, starts = 9, ends = Some 3 }] }
      == refused
    ∧ (table.delete .id (Sql.is 1)).apply { bookings = [{ id = 1, room = 4, starts = 9, ends = Some 3 }] }
      == Ok { bookings = [] }

test "Sql.Table.withCheck: a set reads the rows it will change first, and judges what was sent back" :=
  let table := Sql.Table.Checked.bookings
  let moved := table.set [Sql.to .starts 15] .room (Sql.is 4)
  let heading := [("id", 20), ("room", 20), ("starts", 20), ("ends", 20)]
  let judged := (rows: List (List (Option Text))) => moved.judges.map (judge => judge.of heading rows)
  moved.steps.map (step => (step.statement, step.judged))
    == [
      (
        {
          text = "select \"id\", \"room\", \"starts\", \"ends\" from \"bookings\" where \"room\" = $1",
          values = [Whole 4]
        },
        True
      ),
      ({ text = "update \"bookings\" set \"starts\" = $1 where \"room\" = $2", values = [Whole 15, Whole 4] }, False)
    ]
    ∧ judged [["2", "4", "20", "30"].map Some] == [Ok None]
    ∧ judged [["2", "4", "20", "30"].map Some, ["1", "4", "10", "12"].map Some]
      == [Ok (Some (CheckFails "bookings" "ends_after_start"))]
    ∧ judged [[Some "3", Some "4", Some "40", None]] == [Ok None]
    ∧ (judged [[None, Some "4", Some "40", None]]).all .isErr
    -- Joined writes keep a judge for each such step, and a write refused before sending has neither.
    ∧ (moved.then (table.delete .id (Sql.is 1)) |> .then moved).judges.length == 2
    ∧ (moved.then (table.insert { id = 9, room = 13, starts = 1, ends = None })).judges.isEmpty
    ∧ (table.setExisting [Sql.to .starts 15] .room (Sql.is 4)).judges.length == 1
    ∧ (table.set [Sql.to .starts 9223372036854775808] .id (Sql.is 1)).judges.isEmpty

test "Sql.Table.withCheck: a table with no rule sends and judges what it did before" :=
  let write := Sql.Example.table.set [Sql.to Sql.Example.b None] Sql.Example.a (Sql.is 1)
  write.steps.length == 1 ∧ write.judges.isEmpty

test "Sql.Table.withCheck: an add is judged before it is sent, but for a rule that reads the number" :=
  let table := Sql.Table.Checked.bookings |> .withMade .id
  let hall := Sql.Table.Checked.hall
  let bad := table.add (id => { id, room = 13, starts = 1, ends = None })
  -- Hall 4 is the number the model gives next.
  let numbered := table.withCheck "id_not_room" (booking => booking.id != booking.room)
  let placed := (room: Nat) => numbered.add (id => { id, room, starts = 1, ends = None })
  let next := (table.add (id => { id, room = 1, starts = 1, ends = None })).above hall
  bad.refused == Some (CheckFails "bookings" "no_thirteen")
    ∧ bad.steps.isEmpty
    ∧ bad.run 0 hall == Err (CheckFails "bookings" "no_thirteen")
    ∧ (placed next).refused == None
    ∧ (placed next).unfit next == Some (CheckFails "bookings" "id_not_room")
    ∧ (placed next).run 0 hall == Err (CheckFails "bookings" "id_not_room")
    ∧ (placed next).run 1 hall |> .isOk
    ∧ (table.withCheck "id_positive" (booking => 0 < booking.id)).add (id => { id, room = 1, starts = 1, ends = None })
      |> .run 0 hall
      |> .isOk

test "Sql.Table.withCheck: a rule that says it reads the number is judged only once the number is known" :=
  let hall := Sql.Table.Checked.hall
  let within := (booking: Sql.Table.Checked.Booking) => 7 ≤ booking.id && booking.id ≤ 8
  let add := (table: Sql.Table Sql.Table.Checked.Hall Sql.Table.Checked.Booking) (room: Nat) =>
    table.add (id => { id, room, starts = 1, ends = None })
  let table := Sql.Table.Checked.bookings |> .withMade .id
  let said := table.withCheck "within" within (readsNumber := True)
  let clash := Err (CheckFails "bookings" "within")
  -- The model's numbers in this hall start at 7.
  (add said 1).refused == None
    ∧ !(add said 1).steps.isEmpty
    ∧ [0, 1].all (gap => (add said 1).run gap hall |> .isOk)
    ∧ (add said 1).unfit 9 == Some (CheckFails "bookings" "within")
    ∧ (add said 1).run 2 hall == clash
    -- The table's other rules are still asked before anything is sent.
    ∧ (add said 13).refused == Some (CheckFails "bookings" "no_thirteen")
    -- Left unsaid, every add is refused: it holds at neither end.
    ∧ (add (table.withCheck "within" within) 1).run 0 hall == clash

--| What an author leans on: of a saved row, of every row, and of every row
--| after a write.
theorem Sql.Table.Checked.example ∀ (hall after: Sql.Table.Checked.Hall) (new booking: Sql.Table.Checked.Booking)
    (starts: Nat) (checked: Sql.Table.Checked.bookings.Checked hall)
    (inHall: booking ∈ hall.bookings):
    ((Sql.Table.Checked.bookings.insert new).apply hall = Ok after → (new.room != 13) = True)
      ∧ (booking.room != 13) = True
      ∧ ((Sql.Table.Checked.bookings.set [Sql.to .starts starts] .id (Sql.is 1)).apply hall = Ok after
        → Sql.Table.Checked.bookings.Checked after) :=
  Both
    (saved => Sql.Table.Checked.bookings.insertKeepsCheck "no_thirteen" new saved)
    (Both (Sql.Table.Checked.bookings.rowKeeps "no_thirteen" checked inHall) (saved =>
      Sql.Table.setChecked checked saved))

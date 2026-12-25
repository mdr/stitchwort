-- Chapter 14: a rule about one row, which the migration writes as a `check`.
-- Chapter 15: that every booking there is keeps it.
import Std (Fail, Http, List, Nat, Result, Sql, Throw, auto)
import Std.Http (ApiError, Response, Status)
import Std.Sql.Clash (CheckFails)
import Std.Sql.Way (Kept)

type Hall = { bookings: List Booking }

-- begin check
--| A booking of a room, from one hour of the day to another.
@[sql]
type Booking = { id: Nat, room: Nat, starts: Nat, ends: Nat }

--| In the migration: `constraint ends_after_start check (starts < ends)`.
def Bookings.table: Sql.Table Hall Booking :=
  Sql.table .bookings (key := .id)
    |> .withMade .id
    |> .withCheck "ends_after_start" (booking => booking.starts < booking.ends)
-- end check

-- begin check-handler
def book (room starts ends: Nat): Sql.Add Hall := Bookings.table.add (id => { id, room, starts, ends })
def startAt (id starts: Nat): Sql.Write Hall := Bookings.table.set [Sql.to .starts starts] .id (Sql.is id)

--| 204 for a write that was saved, and 422 for times that can't be.
def answered: Result a Sql.Clash → {Throw ApiError} Response
  | Ok _ => Http.noContent
  | Err (CheckFails _ _) => Http.refuse Status.unprocessable "bad_times" "a booking ends after it starts"
  | Err _ => Http.refuse Status.conflict "not_saved" "the booking could not be saved"

def booked (room starts ends: Nat): {Sql Hall, Fail, Throw ApiError} Response := answered (book room starts ends).save
def moved (id starts: Nat): {Sql Hall, Fail, Throw ApiError} Response := answered (startAt id starts).save
-- end check-handler

-- begin check-test
def hall: Hall := { bookings = [{ id = 1, room = 4, starts = 10, ends = 12 }] }

test "a booking that ends before it starts is refused, a new one or an old one moved" :=
  (book (room := 4) (starts := 15) (ends := 15)).run 0 hall == Err (CheckFails "bookings" "ends_after_start")
    ∧ (startAt (id := 1) (starts := 12)).apply hall == Err (CheckFails "bookings" "ends_after_start")
    ∧ (startAt (id := 1) (starts := 11)).apply hall |> .isOk
-- end check-test

def status (handler: () → {Sql Hall, Fail, Throw ApiError} Response): Nat :=
  (Sql.onModel hall Kept (() => (Http.answer (_ => handler ()) (Http.Test.get "/")).status.code)).snd

test "the caller is told with a 422" :=
  [15, 16].map (ends => status (() => booked (room := 4) (starts := 15) (ends := ends))) == [422, 204]
    ∧ [12, 11].map (starts => status (() => moved (id := 1) (starts := starts))) == [422, 204]

-- begin check-laws
--| Every saved write of the bookings keeps what their table declares.
theorem bookingsKeep: Bookings.table.Keeps Bookings.table.Enforced := _ _ _ _ => auto

theorem movedSound ∀ (hall after: Hall) (id starts: Nat) (before: Bookings.table.Enforced hall)
    (done: (startAt id starts).apply hall = Ok after):
    Bookings.table.Enforced after :=
  bookingsKeep.set _ .id (Sql.is id) before done

--| What the table's rule says of one booking.
theorem inOrder ∀ (hall: Hall) (booking: Booking) (sound: Bookings.table.Enforced hall)
    (there: booking ∈ hall.bookings):
    (booking.starts < booking.ends) = True :=
  Bookings.table.rowKeeps "ends_after_start" sound.checked there
-- end check-laws

theorem bookedKeeps ∀ (hall: Hall) (way: Sql.Way) (room starts ends: Nat) (before: Bookings.table.Enforced hall):
    Sql.keeps Bookings.table.Enforced hall way (Sql.outcome (() => booked room starts ends)) :=
  match ran: (book room starts ends).onModel way hall with
    | Ok (id, after) => bookingsKeep.add before (Sql.Add.onModelSaved _ way hall after id ran)
    | Err clash => cases clash then before

theorem movedKeeps ∀ (hall: Hall) (way: Sql.Way) (id starts: Nat) (before: Bookings.table.Enforced hall):
    Sql.keeps Bookings.table.Enforced hall way (Sql.outcome (() => moved id starts)) :=
  match ran: (startAt id starts).apply hall with
    | Ok after => movedSound hall after id starts before ran
    | Err clash => cases clash then before

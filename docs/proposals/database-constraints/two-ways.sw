-- The two ways of docs/proposals/database-constraints.md on the model, for a
-- room's bookings: `Unmodelled` (A) and a rule written beside the
-- constraint (B). A trial, not the library: the clashes, the rules and the
-- two inserts are defined here, over the library's own `Sql.Table.insert`.
import Std (Bool, List, Nat, Option, Result, Sql, Text)

type Booking = { id: Nat, starts: Nat, ends: Nat }

--| The library's clashes and the two new ones.
type Clash =
  | Plain (clash: Sql.Clash)
  | Excluded (table: Text)
  | CheckFails (table: Text) (check: Text)

-- ── A: the choice is data in the model ──

--| Which tables of rows each named constraint refuses, as the database
--| would have them.
type Unmodelled (row: Type) = { refuses: Text → List row → Bool }

type RoomA = { bookings: List Booking, unmodelled: Unmodelled Booking }

def BookingsA.table: Sql.Table RoomA Booking :=
  Sql.table "bookings"
    (.bookings)
    (Sql.Shape.of (id starts ends => { id, starts, ends }) |> .with (.id) |> .with (.starts) |> .with (.ends))
    (key := (.id))

def insertA (new: Booking) (room: RoomA): Result RoomA Clash := match (BookingsA.table.insert new).apply room with
  | Err clash => Err (Plain clash)
  | Ok after =>
    if room.unmodelled.refuses "ends_after_start" after.bookings then Err (CheckFails "bookings" "ends_after_start")
    else if room.unmodelled.refuses "no_overlap" after.bookings then Err (Excluded "bookings")
    else Ok after

-- ── B: the rule is written beside the constraint ──

type RoomB = { bookings: List Booking }

def BookingsB.table: Sql.Table RoomB Booking :=
  Sql.table "bookings"
    (.bookings)
    (Sql.Shape.of (id starts ends => { id, starts, ends }) |> .with (.id) |> .with (.starts) |> .with (.ends))
    (key := (.id))

--| A database's rule on a table, and what it says, in the author's words.
type Rule (row: Type) =
  | Checks (name: Text) (holds: row → Bool)
  | Excludes (name: Text) (meet: row → row → Bool)

def overlap (one other: Booking): Bool := one.starts < other.ends && other.starts < one.ends

def BookingsB.rules: List (Rule Booking) :=
  [Checks "ends_after_start" (booking => booking.starts < booking.ends), Excludes "no_overlap" overlap]

--| The clash of the first rule that refuses `new` beside `rows`.
def Rule.clash (table: Text) (rows: List row) (new: row): (rules: List (Rule row)) → Option Clash
  | [] => None
  | [Checks name holds, ..rest] => if holds new then Rule.clash table rows new rest else Some (CheckFails table name)
  | [Excludes _ meet, ..rest] => if rows.any (meet new) then Some (Excluded table) else Rule.clash table rows new rest

def insertB (new: Booking) (room: RoomB): Result RoomB Clash := match (BookingsB.table.insert new).apply room with
  | Err clash => Err (Plain clash)
  | Ok after =>
    match Rule.clash "bookings" room.bookings new BookingsB.rules with
      | Some clash => Err clash
      | None => Ok after

-- ── The same handler over either ──

def status: (saved: Result room Clash) → Nat
  | Ok _ => 201
  | Err (CheckFails _ _) => 422
  | Err _ => 409

def late: Booking := { id = 1, starts = 10, ends = 20 }

def over: Booking := { id = 2, starts = 15, ends = 25 }

test "A: the test picks what the database refuses" :=
  let room := (refused: List Text) =>
    ({ bookings = [late], unmodelled = { refuses = name rows => name ∈ refused } }: RoomA)
  status (insertA over (room ["no_overlap"])) == 409 ∧ status (insertA over (room [])) == 201

test "B: the rows decide" :=
  status (insertB over { bookings = [late] }) == 409
    ∧ status (insertB { over | starts = 20 } { bookings = [late] }) == 201
    ∧ status (insertB { over | starts = 30 } { bookings = [late] }) == 422

--| What B can say of a saved booking and A can't: it meets no other.
theorem savedMeetsNone ∀ (new: Booking) (room after: RoomB)
    (saved: insertB new room = Ok after):
    room.bookings.any (overlap new) = False :=
  match plain: (BookingsB.table.insert new).apply room with
    | Ok middle =>
      match orderly: (new.starts < new.ends: Bool) with
        | True =>
          match meets: room.bookings.any (overlap new) with
            | False => byComputing

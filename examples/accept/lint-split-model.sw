-- expect-warning: L-SPLIT-TRANSACTION
-- A test that plays a handler on the model reads and writes no database, so
-- `L-SPLIT-TRANSACTION` is reported once, at the handler, and not again at each
-- function that plays it.
import Std (Bool, Fail, List, Nat, Sql, Text)
import Std.Sql.Turn (Arrives)
import Std.Sql.Way (Kept)

@[sql]
type Booking = { room: Nat, guest: Text }

type Inn = { bookings: List Booking }

def Bookings.table: Sql.Table Inn Booking := Sql.table .bookings (key := .guest)

def taken (room: Nat): {Sql Inn, Fail} Bool := (Bookings.table.all |> .whereIs (.room) room).any.fetch

--| Reported: two guests may both find the room free.
def book (guest: Text) (): {Sql Inn, Fail} Bool :=
  if taken 1 then False else (Bookings.table.insert { room = 1, guest }).save.isOk

def answer (guest: Text) (): {Sql Inn} Result Bool Text := Fail.toResult (book guest)

def empty: Inn := { bookings = [] }

-- Not reported.

--| Both guests at once: what the first pieces found is handed to the rest.
def atOnce: Nat :=
  let start := Sql.mixed answer empty [Arrives "Ada" Kept, Arrives "Alan" Kept]
  (start.ends answer 12).length

--| One guest after the other, the second only if the first got the room.
def inTurn: Bool :=
  let (after, first) := Sql.onModel empty Kept (answer "Ada")
  if first = Ok True then (Sql.onModel after Kept (answer "Alan")).snd = Ok True else False

--| The same, where the model's runner may fail.
def inTurnOrFail (): {Fail} Bool :=
  let (after, first) := Sql.onModel empty Kept (() => book "Ada" ())
  if first then (Sql.onModel after Kept (() => book "Alan" ())).snd else False

test "both get the room if they come at once" := atOnce > 0

test "one gets the room if they come in turn" := ¬inTurn

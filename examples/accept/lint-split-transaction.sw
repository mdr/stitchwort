-- expect-warning: L-SPLIT-TRANSACTION
-- `L-SPLIT-TRANSACTION`: a write that rests on something read before it, with
-- no transaction round the two. The definitions in the first part are
-- reported, those in the second are not. The guide's chapter 14, "Two requests at once".
import Std (Bool, Fail, List, Nat, Sql, Text, Throw)

@[sql]
type Room = { id: Nat, free: Bool }

@[sql]
type Booking = { room: Nat, guest: Text }

type Inn = { rooms: List Room, bookings: List Booking }

def Rooms.table: Sql.Table Inn Room := Sql.table .rooms (key := .id)

def Bookings.table: Sql.Table Inn Booking := Sql.table .bookings (key := .room)

def roomById (id: Nat): Sql.Query Inn Room := Rooms.table.all |> .whereIs (.id) id
def book (room: Nat) (guest: Text): Sql.Write Inn := Bookings.table.insert { room, guest }

-- Reported.

--| The write is in a branch the read chose.
def branch (room: Nat) (guest: Text): {Sql Inn, Fail, Throw Text} () :=
  if (Bookings.table.all |> .whereIs (.room) room).any.fetch then Throw.throw "taken"
  else
    match (book room guest).save with
      | Ok _ => ()
      | Err _ => Throw.throw "taken"

def mustBeFree (room: Nat): {Sql Inn, Fail, Throw Text} () := match (roomById room).first.fetch with
  | Some { free = True, .. } => ()
  | _ => Throw.throw "taken"

def saved (room: Nat) (guest: Text): {Sql Inn, Fail} Bool := (book room guest).save.isOk

--| The write comes after a helper that may have stopped.
def afterCheck (room: Nat) (guest: Text): {Sql Inn, Fail, Throw Text} Bool :=
  mustBeFree room
  saved room guest

--| The write is given what was read.
def firstRoom (guest: Text): {Sql Inn, Fail} List Bool := Rooms.table.all.fetch.map (room => saved room.id guest)

def withRoom (id: Nat) (use: Room → {Sql Inn, Fail, Throw Text} a): {Sql Inn, Fail, Throw Text} a :=
  match (roomById id).first.fetch with
    | Some room => use room
    | None => Throw.throw "no such room"

--| The write is in a function run on what was read.
def handedOn (id: Nat) (guest: Text): {Sql Inn, Fail, Throw Text} Bool := withRoom id (room => saved room.id guest)

--| The read is in a transaction, and the write after it.
def writeAfter (room: Nat) (guest: Text): {Sql Inn, Fail, Throw Text} Bool :=
  let found := Sql.transaction (() => (roomById room).first.fetch)
  match found with
    | Some _ => saved room guest
    | None => False

def lookThenUse (id: Nat) (use: Room → {Sql Inn, Fail, Throw Text} a): {Sql Inn, Fail, Throw Text} a :=
  match (roomById id).first.fetch with
    | Some room => Sql.transaction (() => use room)
    | None => Throw.throw "no such room"

--| The function is run in a transaction, but on what was read before it.
def handedOnLate (id: Nat) (guest: Text): {Sql Inn, Fail, Throw Text} Bool :=
  lookThenUse id (room => saved room.id guest)

-- Not reported.

--| One transaction.
def together (room: Nat) (guest: Text): {Sql Inn, Fail, Throw Text} Bool := Sql.transaction (() =>
  mustBeFree room
  saved room guest)

def holdingRoom (id: Nat) (use: Room → {Sql Inn, Fail, Throw Text} a): {Sql Inn, Fail, Throw Text} a :=
  Sql.transaction (() => withRoom id use)

--| The write is in a function run on what was read, in the transaction that read it.
def handedInside (id: Nat) (guest: Text): {Sql Inn, Fail, Throw Text} Bool :=
  holdingRoom id (room => saved room.id guest)

--| A helper used only inside a transaction.
def inside (room: Nat) (guest: Text): {Sql Inn, Fail, Throw Text} Bool :=
  mustBeFree room
  saved room guest

def outside (room: Nat) (guest: Text): {Sql Inn, Fail, Throw Text} Bool := Sql.transaction (() => inside room guest)

--| One write.
def oneWrite (room: Nat) (guest: Text): {Sql Inn, Fail} Bool := saved room guest

--| Two reads.
def twoReads (room: Nat): {Sql Inn, Fail} (Bool, Bool) :=
  ((roomById room).any.fetch, (Bookings.table.all |> .whereIs (.room) room).any.fetch)

--| The write does the same whatever was read.
def apart (room: Nat) (guest: Text): {Sql Inn, Fail} (List Room, Bool) :=
  let rooms := Rooms.table.all.fetch
  let done := saved room guest
  (rooms, done)

--| It reads again in the transaction that writes.
def looksAgain (room: Nat) (guest: Text): {Sql Inn, Fail, Throw Text} Bool :=
  if (roomById room).any.fetch then together room guest else False

def ended (work: () → {Sql Inn, Fail, Throw Text} Bool): {Sql Inn} Bool :=
  match Fail.toResult (() => Throw.toResult work) with
    | Ok (Ok done) => done
    | _ => False

--| Two transactions, one after the other, each reading for itself.
def oneByOne (guest: Text): {Sql Inn} List Bool := [ended (() => together 1 guest), ended (() => together 2 guest)]

--| The second is done whatever became of the first, whose failures are caught.
def caught (guest: Text): {Sql Inn} List Bool := [
  ended (() =>
    mustBeFree 1
    True),
  ended (() => saved 2 guest)
]

--| Meant, and said so: a guest may be written down twice.
@[allow "split-transaction"]
def meant (room: Nat) (guest: Text): {Sql Inn, Fail, Throw Text} Bool :=
  mustBeFree room
  saved room guest

@[allow "split-transaction"]
def needless (room: Nat) (guest: Text): {Sql Inn, Fail} Bool := saved room guest

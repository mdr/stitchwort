-- A loop given its function by name has the function's abilities, and in a
-- program that performs more it is moved there as a whole. The laws about loops
-- are about a loop of the program's own row, and fit it all the same (SW-8873):
-- by themselves, after `cases`, in one another, for each kind of loop, and
-- through a function in between.
import Std (Clock, Fail, Http, List, Nat, Option, SafeNat, Sql, Text, Throw, byComputing)
import Std.Http (ApiError, Client, Response)

@[sql]
type Room = { id: Nat, seats: Nat }

type Office = { rooms: List Room }

def Rooms.table: Sql.Table Office Room := Sql.table .rooms (key := .id)

@[json]
type RoomView = { seats: SafeNat }

def Room.view (room: Room): {Fail} RoomView := { seats = (SafeNat.ofNat room.seats).orFail "too many seats" }

def Room.large (room: Room): {Fail} Option Nat :=
  if room.id == 0 then Fail.fail "no id"
  else if 10 < room.seats then Some room.seats
  else None

def Room.doors (room: Room): {Fail} List Nat := if room.id == 0 then Fail.fail "no id" else [room.id, room.id + 1]

def addSeats (total: Nat) (room: Room): {Fail} Nat :=
  if room.seats < 1000 then total + room.seats else Fail.fail "too many seats"

-- The two forms, of a section and of a name.
def viewed (rooms: List Room): {Sql Office, Fail, Throw ApiError} List RoomView := rooms.map .view

theorem viewedReads ∀ (rooms: List Room): Sql.OnlyReads (() => viewed rooms) := rule => Sql.Steps.map (room => cases)

def listed: {Sql Office, Fail, Throw ApiError} Response := Http.ok (Rooms.table.all.fetch.map .view)

theorem listedReads: Sql.OnlyReads (() => listed) := rule =>
  cases then Sql.Steps.mapThen (room => cases) (views => cases)

def viewedByName (rooms: List Room): {Sql Office, Fail, Throw ApiError} List RoomView := rooms.map Room.view

theorem viewedByNameReads ∀ (rooms: List Room): Sql.OnlyReads (() => viewedByName rooms) := rule =>
  Sql.Steps.map (room => cases)

-- The other loops.
def large (rooms: List Room): {Sql Office, Fail, Throw ApiError} List Nat := rooms.filterMap .large

theorem largeReads ∀ (rooms: List Room): Sql.OnlyReads (() => large rooms) := rule =>
  Sql.Steps.filterMap (room => cases)

def doors (rooms: List Room): {Sql Office, Fail, Throw ApiError} List Nat := rooms.flatMap .doors

theorem doorsRead ∀ (rooms: List Room): Sql.OnlyReads (() => doors rooms) := rule => Sql.Steps.flatMap (room => cases)

def seats (rooms: List Room): {Sql Office, Fail, Throw ApiError} Nat := rooms.foldLeft 0 addSeats

theorem seatsRead ∀ (rooms: List Room): Sql.OnlyReads (() => seats rooms) := rule =>
  Sql.Steps.foldLeft (total room => cases)

-- A loop in what a loop does.
def inEach (offices: List Office): {Sql Office, Fail, Throw ApiError} List (List RoomView) :=
  offices.map (office => office.rooms.map .view)

theorem inEachReads ∀ (offices: List Office): Sql.OnlyReads (() => inEach offices) := rule =>
  Sql.Steps.map (office => Sql.Steps.map (room => cases))

-- Moved twice: to the row of `checked`, and to that of the program.
def checked (rooms: List Room): {Fail, Throw ApiError} List RoomView := rooms.map .view

def viewedTwice (rooms: List Room): {Sql Office, Fail, Throw ApiError} List RoomView := checked rooms

theorem viewedTwiceReads ∀ (rooms: List Room): Sql.OnlyReads (() => viewedTwice rooms) := rule =>
  Sql.Steps.map (room => cases)

-- A loop that writes, in a worker, which performs more still.
def store (room: Room): {Sql Office, Fail} () := match (Rooms.table.insertOrChange room).save with
  | Ok _ => ()
  | Err _ => Fail.fail "not saved"

theorem storeSteps ∀ [rule: Office → Prop]
    (keeps: ∀ (room: Room) => (Rooms.table.insertOrChange room).Keeps rule) (room: Room):
    Sql.WorkerSteps rule (() => store room) :=
  Sql.WorkerSteps.onlySql (now kept => (keeps room).step kept (saved := byComputing) (refused := _ => .impossible))

def storeAll (rooms: List Room): {Client, Clock, Sql Office, Fail} () := rooms.forEach store

theorem storeAllSteps ∀ [rule: Office → Prop]
    (keeps: ∀ (room: Room) => (Rooms.table.insertOrChange room).Keeps rule) (rooms: List Room):
    Sql.WorkerSteps rule (() => storeAll rooms) :=
  Sql.WorkerSteps.forEach (room => storeSteps keeps room)

def noteStored (rooms: List Room): {Sql Office, Fail} () := rooms.forEach store

-- The statement's row is larger than the function's.
theorem insideSteps ∀ [rule: Office → Prop]
    (keeps: ∀ (room: Room) => (Rooms.table.insertOrChange room).Keeps rule) (rooms: List Room):
    Sql.WorkerSteps rule (() => noteStored rooms) :=
  Sql.WorkerSteps.forEach (room => storeSteps keeps room)

-- A definition by its section is still the loop it was, moved as a whole.
def viewedSmall (rooms: List Room): {Fail} List RoomView := rooms.map .view

def viewedWhole (rooms: List Room): {Sql Office, Fail, Throw ApiError} List RoomView := viewedSmall rooms

theorem sameLoop: viewed = viewedWhole := byComputing

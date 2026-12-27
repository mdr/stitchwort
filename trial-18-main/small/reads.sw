-- A handler that only reads, and whose answer is made row by row with a
-- function that may fail (a number too large for JSON).
import Std (Fail, Http, List, Nat, Option, SafeNat, Sql, Throw)
import Std.Http (ApiError, Response)

@[sql]
type Room = { id: Nat, seats: Nat }

type Office = { rooms: List Room }

def Rooms.table: Sql.Table Office Room := Sql.table .rooms (key := .id)

@[json]
type RoomView = { seats: SafeNat }

def Room.view (room: Room): {Fail} RoomView :=
  { seats = (SafeNat.ofNat room.seats).orFail "too many seats" }

def listed: {Sql Office, Fail, Throw ApiError} Response := Http.ok (Rooms.table.all.fetch.map .view)

theorem listedReads: Sql.OnlyReads (() => listed) := rule => cases

theorem listedBefore ∀ (rule: Office → Prop) (office: Office) (way: Sql.Way) (before: rule office):
    Sql.keeps rule office way (Sql.outcome (() => listed)) := before

theorem viewReads ∀ (rows: List Room): Sql.OnlyReads [db := Office] [r := ApiError] (() => Http.ok (rows.map .view)) :=
  rule => Sql.Steps.mapThen (room => cases) (views => cases)

theorem listedByHand: Sql.OnlyReads (() => listed) := rule => (now way kept => viewReads _ rule)

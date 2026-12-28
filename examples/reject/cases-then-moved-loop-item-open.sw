-- expect-error: E-CASES-BUDGET
-- As `cases-then-law-item-open.sw`, of a loop that is given its function by name
-- and so is moved whole to the program's abilities. The law fits it only in a
-- second check of the proof (SW-8873), which then runs out of steps. The error
-- still says what one element needs, and that it is of `Room.save` (SW-8902).
import Std (Fail, Http, List, Nat, Sql, Text, Throw)
import Std.Http (ApiError, Response)

@[sql]
type Room = { id: Nat, name: Text }

type Office = { rooms: List Room }

def Rooms.table: Sql.Table Office Room := Sql.table .rooms (key := .id)

def Room.save (room: Room): {Sql Office, Fail} Text := match (Rooms.table.insertOrChange room).save with
  | Ok _ => room.name
  | Err _ => Fail.fail "not saved"

@[allow "split-transaction"] -- what is written doesn't matter here
def saved: {Sql Office, Fail, Throw ApiError} Response := Http.ok (Rooms.table.all.fetch.map .save)

theorem savedReads: Sql.OnlyReads (() => saved) := rule => cases then Sql.Steps.mapThen (room => cases) (names => cases)

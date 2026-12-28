-- expect-error: E-CASES
-- After `cases`, the law of a loop fits, and what isn't proved is what the loop
-- does for one element: `Room.save` writes, so it doesn't only read. The error
-- is about that, and not about the cases that were split on after it, where the
-- law no longer fits and has nothing but unknowns to ask for (SW-8902).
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
def saved: {Sql Office, Fail, Throw ApiError} Response := Http.ok (Rooms.table.all.fetch.map (room => room.save))

theorem savedReads: Sql.OnlyReads (() => saved) := rule => cases then Sql.Steps.mapThen (room => cases) (names => cases)

-- expect-error: E-TYPE-MISMATCH
-- The law of a loop, where the program's loop is over a function given by its
-- name and so is moved to the program's abilities. The law fits no such loop, and
-- the `cases` given to it is about a function that nothing says yet. The error is
-- at the law and names the move (SW-8886). `written`, with the lambda that it says
-- to write, checks.
import Std (Fail, List, Nat, Sql, Text, Throw)

@[sql]
type Room = { id: Nat, name: Text }

type Office = { rooms: List Room }

def Room.view (room: Room): {Fail} Text := if room.id == 0 then Fail.fail "no id" else room.name

def viewedEach (rooms: List Room): {Sql Office, Fail, Throw Text} List Text := rooms.map (room => room.view)

theorem written ∀ (rooms: List Room): Sql.OnlyReads (() => viewedEach rooms) := rule => Sql.Steps.map (room => cases)

def viewed (rooms: List Room): {Sql Office, Fail, Throw Text} List Text := rooms.map .view

theorem byCases ∀ (rooms: List Room): Sql.OnlyReads (() => viewed rooms) := rule => Sql.Steps.map (room => cases)

-- `.seen` is the function `Room.seen` itself, so in a row with more in it
-- `rows.map .seen` is a loop of `Room.seen`'s row, moved as a whole, and
-- `rows.map (room => room.seen)` is a loop of the row around, which the laws
-- about loops fit. They aren't the same program to a proof, so there is no
-- hint to write the one as the other; nor for a composition (SW-8873).
import Std (Fail, List, Nat, Sql, Text, Throw)

@[sql]
type Room = { id: Nat, seats: Nat }

type Office = { rooms: List Room }

def Room.seen (room: Room): {Fail} Nat := if room.seats < 1000 then room.seats else Fail.fail "too many seats"

def double (n: Nat): Nat := n * 2

def listed (rooms: List Room): {Sql Office, Fail, Throw Text} List Nat := rooms.map (room => room.seen)

def doubled (rooms: List Room): {Sql Office, Fail, Throw Text} List Nat := rooms.map (room => double (Room.seen room))

def inAnyRow (rooms: List Room) (each: () → {e} ()): {Fail | e} List Nat :=
  each()
  rooms.map (room => room.seen)

theorem listedReads ∀ (rooms: List Room): Sql.OnlyReads (() => listed rooms) := rule => Sql.Steps.map (room => cases)

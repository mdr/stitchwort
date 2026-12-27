-- expect-warning: L-METHOD-SECTION
-- expect-warning: L-COMPOSE
-- In a row that has no more in it than the functions perform, the section and
-- the composition are the lambda (lint-section-larger-row.sw has the others).
import Std (Fail, List, Nat)

type Room = { seats: Nat }

def Room.seen (room: Room): {Fail} Nat := if room.seats < 1000 then room.seats else Fail.fail "too many seats"

def double (n: Nat): Nat := n * 2

def listed (rooms: List Room): {Fail} List Nat := rooms.map (room => room.seen)

def doubled (rooms: List Room): {Fail} List Nat := rooms.map (room => double (Room.seen room))

-- A function that performs nothing doesn't decide the row.
def seats (rooms: List Room): {Fail} List Nat :=
  if rooms.length < 10 then rooms.map (room => room.seats) else Fail.fail "too many rooms"

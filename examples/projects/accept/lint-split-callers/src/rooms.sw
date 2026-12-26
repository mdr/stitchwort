--| The handlers. Nothing here says how they are run.
namespace Rooms

import Std (Bool, Fail, List, Nat, Sql, Text, Throw)

@[sql]
type Booking = { room: Nat, guest: Text }

type Inn = { bookings: List Booking }

def Bookings.table: Sql.Table Inn Booking := Sql.table .bookings (key := .room)

def taken (room: Nat): {Sql Inn, Fail} Bool := (Bookings.table.all |> .whereIs .room room).any.fetch

--| Writes because of what it read: whoever runs it has the transaction.
def booked (room: Nat) (guest: Text) (): {Sql Inn, Fail, Throw Text} Bool :=
  if taken room then Throw.throw "taken" else (Bookings.table.insert { room, guest }).save.isOk

--| Runs `booked`, and leaves the transaction to its own caller.
def bookedTwice (room: Nat) (guest: Text) (): {Sql Inn, Fail, Throw Text} Bool :=
  let first := booked room guest ()
  let second := booked (room + 1) guest ()
  first && second

--| Meant, so its callers hear nothing.
@[allow "split-transaction"] -- the key refuses a second booking of a room
def bookedOrRefused (room: Nat) (guest: Text) (): {Sql Inn, Fail, Throw Text} Bool :=
  if taken room then Throw.throw "taken" else (Bookings.table.insert { room, guest }).save.isOk

def helper (room: Nat) (guest: Text): {Sql Inn, Fail, Throw Text} Bool :=
  if taken room then Throw.throw "taken" else (Bookings.table.insert { room, guest }).save.isOk

--| `helper` is right here, and not wherever else it is run.
def helped (room: Nat) (guest: Text) (): {Sql Inn, Fail, Throw Text} Bool := Sql.transaction (() => helper room guest)

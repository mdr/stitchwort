-- expect-error: E-TYPE-MISMATCH
-- Two values to group by, given to `groupBy`, which takes one: the message
-- says that one is expected, and leaves out how the library's record for it
-- is written. And a bare field where a value of the row is expected: the
-- message says which call makes one of it.
import Std (Fail, Instant, List, Nat, Sql, Text)

@[sql]
type Booking = { id: Nat, room: Text, starts: Instant }

type Model = { bookings: List Booking }

def bookings: Sql.Table Model Booking := Sql.table .bookings (key := .id)

def twoKeys: Text := (bookings.all |> .groupBy (Sql.the .room, Sql.dayOf .starts) Sql.count).key

def bareField: Text := (bookings.all |> .groupBy .room Sql.count).key

-- A bare field in several keys: it is found once the keys are looked for.
def bareSecond: {Sql Model, Fail} Nat := (bookings.all |> .groupByAll (Sql.the .room, .id) Sql.count |> .fetch).length

def bareMiddle: {Sql Model, Fail} Nat :=
  (bookings.all |> .groupByAll (Sql.the .room, .id, Sql.dayOf .starts) Sql.count |> .fetch).length

-- The library's record that the tuple's parts do make: its fields are said.
def same (p: Prop) (f: p → p): p ↔ p := (f, f)

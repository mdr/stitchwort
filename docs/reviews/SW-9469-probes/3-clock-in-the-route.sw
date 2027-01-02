--| The guide's line for a handler that asks the time first, in a service that calls another:
--| `Sql.keepsAtWithCalls (Sql.keepsWithClock kept)`. It fits where the handler has a name, and not written out.
import Std (Clock, Date, Fail, Http, Instant, List, Nat, Result, Sql, Text, Throw)
import Std.Http (Client)

@[sql]
type Hold = { id: Nat, day: Date }

type Theatre = { holds: List Hold }

def Holds.table: Sql.Table Theatre Hold := Sql.table .holds (key := .id) |> .withMade .id

def heldOn (day: Date): {Sql Theatre, Fail, Throw Text} Nat := Sql.transaction (() =>
  match (Holds.table.add (id => { id, day })).save with
    | Ok id => id
    | Err _ => Throw.throw "not held")

def heldToday (): {Clock, Sql Theatre, Fail, Throw Text} Nat := heldOn (Clock.now ()).date

theorem named ∀ (rule: Theatre → Prop) (theatre: Theatre) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (kept: Sql.keeps rule theatre way (Sql.outcome (() => heldOn now.date))):
    Sql.keeps rule theatre way (Sql.outcomeCalling now answers (() => heldToday ())) :=
  Sql.keepsAtWithCalls (Sql.keepsWithClock kept)

theorem writtenOut ∀ (rule: Theatre → Prop) (theatre: Theatre) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (kept: Sql.keeps rule theatre way (Sql.outcome (() => heldOn now.date))):
    Sql.keeps rule theatre way (Sql.outcomeCalling now answers (() => heldOn (Clock.now ()).date)) :=
  Sql.keepsAtWithCalls (Sql.keepsWithClock kept)

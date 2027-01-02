--| A promise about a handler's answer can't be carried into a service that also calls another one.
import Std (Date, Fail, Http, Instant, List, Nat, Result, Sql, Text, Throw)
import Std.Http (Client)

@[sql]
type Hold = { id: Nat, day: Date }

type Theatre = { holds: List Hold }

def Holds.table: Sql.Table Theatre Hold := Sql.table .holds (key := .id) |> .withMade .id

def held (day: Date): {Sql Theatre, Fail, Throw Text} Nat := Sql.transaction (() =>
  match (Holds.table.add (id => { id, day })).save with
    | Ok id => id
    | Err _ => Throw.throw "not held")

--| With a clock there is a law.
theorem withClock ∀ (rule: Theatre → Prop) (gives: Theatre → Result (Result Nat Text) Text → Prop) (theatre: Theatre)
    (way: Sql.Way) (now: Instant)
    (day: Date) (kept: Sql.keepsAnswering rule gives theatre way (Sql.outcome (() => held day))):
    Sql.keepsAnswering rule gives theatre way (Sql.outcomeAt now (() => held day)) :=
  Sql.keepsAnsweringWithClock kept

--| With calls there is none: `Sql.keepsWithCalls` is for `Sql.keeps` only.
theorem withCalls ∀ (rule: Theatre → Prop) (gives: Theatre → Result (Result Nat Text) Text → Prop) (theatre: Theatre)
    (way: Sql.Way) (now: Instant) (answers: Client.Answers)
    (day: Date) (kept: Sql.keepsAnswering rule gives theatre way (Sql.outcome (() => held day))):
    Sql.keepsAnswering rule gives theatre way (Sql.outcomeCalling now answers (() => held day)) :=
  ?

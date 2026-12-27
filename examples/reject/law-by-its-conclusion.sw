-- expect-error: E-TYPE-MISMATCH
-- `booked` calls a service and its type names no `Clock`. Both arguments fit
-- `Sql.keepsThenCalling`, and what it proves is about a handler that may read
-- the clock: the note names the law that fits with the same arguments
-- (SW-8794). `written` has what it says.
import Std (Fail, Http, Instant, List, Nat, Sql, Text, Throw)
import Std.Http (Client)

@[sql]
type Job = { id: Nat, bike: Text }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def counted: {Sql Shop, Fail, Throw Text} Nat := Sql.transaction (() => Jobs.table.all.fetch.length)

def told (count: Nat): {Client, Sql Shop, Fail, Throw Text} Nat := count

def booked: {Client, Sql Shop, Fail, Throw Text} Nat := told counted

theorem wrong ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (kept: Sql.keepsGiving rule (_ => () = ()) shop way (Sql.outcome (() => counted)))
    (after: ∀ (count: Nat) => () = () → Sql.StepsCalling rule (() => told count)):
    Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => booked)) :=
  Sql.keepsThenCalling [next := told] kept after

theorem written ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (kept: Sql.keepsGiving rule (_ => () = ()) shop way (Sql.outcome (() => counted)))
    (after: ∀ (count: Nat) => () = () → Sql.StepsCalling rule (() => told count)):
    Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => booked)) :=
  Sql.keepsThenCallingNoClock [next := told] kept after

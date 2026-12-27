-- expect-error: E-TYPE-MISMATCH
-- A proof about `Sql.outcomeAt`, in a service that calls, whose theorems are about
-- `Sql.outcomeCalling`: the note names the law that carries it over, for a proof
-- by a law and for one that has a name (SW-8790). `written` has what it says.
import Std (Clock, Fail, Http, Instant, List, Nat, Sql, Text, Throw)

@[sql]
type Job = { id: Nat, bike: Text }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def bookedAt (now: Instant): {Sql Shop, Fail, Throw Text} Nat := Sql.transaction (() => Jobs.table.all.fetch.length)

def booked: {Clock, Sql Shop, Fail, Throw Text} Nat := bookedAt (Clock.now ())

theorem byLaw ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant)
    (answers: Http.Client.Answers) (kept: Sql.keeps rule shop way (Sql.outcome (() => bookedAt now))):
    Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => booked)) :=
  Sql.keepsWithClock kept

theorem byAName ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant)
    (answers: Http.Client.Answers) (kept: Sql.keeps rule shop way (Sql.outcomeAt now (() => booked))):
    Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => booked)) :=
  kept

theorem written ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant)
    (answers: Http.Client.Answers) (kept: Sql.keeps rule shop way (Sql.outcome (() => bookedAt now))):
    Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => booked)) :=
  Sql.keepsAtWithCalls (Sql.keepsWithClock kept)

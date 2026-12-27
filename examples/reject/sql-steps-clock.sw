-- expect-error: E-TYPE-MISMATCH
-- `Sql.Steps` of a handler that reads the clock is accepted, and the laws are
-- about handlers that don't: where a proof of one meets a law, a note names
-- `Sql.StepsWithClock` (SW-8836). `written` has what it says.
import Std (Clock, Fail, Instant, List, Nat, Sql, Text, Throw)

@[sql]
type Job = { id: Nat, name: Text }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def counted: {Clock, Sql Shop, Fail, Throw Text} Text := "${Jobs.table.all.fetch.length} at ${Clock.now ()}"

theorem byMethod ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant) (before: rule shop)
    (steps: Sql.Steps rule (() => counted)):
    Sql.keeps rule shop way (Sql.outcomeAt now (() => counted)) :=
  steps.keeps before

theorem byLaw ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant) (before: rule shop)
    (steps: Sql.Steps rule (() => counted)):
    Sql.keeps rule shop way (Sql.outcomeAt now (() => counted)) :=
  Sql.Steps.keeps steps before

theorem written ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant) (before: rule shop)
    (steps: Sql.StepsWithClock rule (() => counted)):
    Sql.keeps rule shop way (Sql.outcomeAt now (() => counted)) :=
  steps.keeps before

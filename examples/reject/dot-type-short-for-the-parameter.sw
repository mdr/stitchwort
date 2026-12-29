-- expect-error: E-DOT-NO-RECEIVER
-- `Sql.Steps rule prog` is short for a call of `Sql.Stepping.Steps`, and that is
-- how the law's argument is written. The message says so, not that the law takes
-- none, and has the call that works, with the name used here (SW-8855).
import Std (Fail, List, Nat, Sql, Text, Throw)

@[sql]
type Job = { id: Nat, bike: Text }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def counted: {Sql Shop, Fail, Throw Text} Nat := Sql.transaction (() => Jobs.table.all.fetch.length)

theorem dotted ∀ (rule: Shop → Prop) (kept: Sql.Steps rule (() => counted)): Sql.StepsWithClock rule (() => counted) :=
  kept.withClock

theorem bracketed ∀ (rule: Shop → Prop)
    (kept: Unit → Sql.Steps rule (() => counted)):
    Sql.StepsWithClock rule (() => counted) :=
  (kept ()).withClock

theorem called ∀ (rule: Shop → Prop) (kept: Sql.Steps rule (() => counted)): Sql.StepsWithClock rule (() => counted) :=
  Sql.Steps.withClock kept

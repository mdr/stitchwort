-- expect-error: E-TYPE-MISMATCH
-- As law-that-carries-over.sw, for a law that isn't the first of its family by
-- name: each law is tried within steps of its own, the nearest first, so those
-- that don't fit can't keep the one that does from being named (SW-8842).
-- `written` has what the note says.
import Std (Fail, Http, Instant, List, Nat, Sql, Text, Throw)
import Std.Http (Client)

@[sql]
type Job = { id: Nat, bike: Text }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def booked: {Sql Shop, Fail, Throw Text} Nat := Sql.transaction (() => Jobs.table.all.fetch.length)

theorem byAName ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (kept: Sql.keeps rule shop way (Sql.outcome (() => booked))):
    Sql.keeps rule shop way (Sql.outcomeCallingNoClock now answers (() => booked)) :=
  kept

theorem written ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (kept: Sql.keeps rule shop way (Sql.outcome (() => booked))):
    Sql.keeps rule shop way (Sql.outcomeCallingNoClock now answers (() => booked)) :=
  Sql.keepsWithCallsNoClock kept

-- expect-error: E-TYPE-MISMATCH
-- A proof in one branch, about another program than the proof in the other
-- branch. Where no type is expected, that one gives the type, and no note says
-- how to carry this proof over to it. Where it is stated, one does (SW-8794).
import Std (Bool, Clock, Fail, Http, Instant, List, Nat, Sql, Text, Throw)

@[sql]
type Job = { id: Nat, bike: Text }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def bookedAt (now: Instant): {Sql Shop, Fail, Throw Text} Nat := Sql.transaction (() => Jobs.table.all.fetch.length)

def booked: {Clock, Sql Shop, Fail, Throw Text} Nat := bookedAt (Clock.now ())

theorem written ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant)
    (answers: Http.Client.Answers) (kept: Sql.keeps rule shop way (Sql.outcomeAt now (() => booked))):
    Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => booked)) :=
  Sql.keepsAtWithCalls kept

theorem byMatch ∀ (b: Bool) (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant)
    (answers: Http.Client.Answers) (kept: Sql.keeps rule shop way (Sql.outcomeAt now (() => booked)))
    (calling: Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => booked))):
    b = b :=
  b
    |> match
      | True => kept
      | False => calling

theorem byIf ∀ (b: Bool) (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant) (answers: Http.Client.Answers)
    (kept: Sql.keeps rule shop way (Sql.outcomeAt now (() => booked)))
    (calling: Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => booked))):
    b = b :=
  (if b then calling else kept) |> (same => same)

theorem stated ∀ (b: Bool) (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant) (answers: Http.Client.Answers)
    (kept: Sql.keeps rule shop way (Sql.outcomeAt now (() => booked)))
    (calling: Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => booked))):
    Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => booked)) :=
  match b with
    | True => kept
    | False => calling

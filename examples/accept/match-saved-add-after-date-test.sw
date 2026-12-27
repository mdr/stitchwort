-- A handler that tests a date and then adds a row to a table with a check on two
-- of its dates. The `match` on the test computes the goal, which then has the
-- check of the new row as `{ id = 1, starts, ends }.starts …`, where the add on
-- its own computes to `starts …`: `match ran:` didn't find it, every arm had the
-- goal unchanged, and this proof was refused. (SW-8789)
import Std (Bool, Date, Fail, List, Nat, Sql, Text, Throw)

@[sql]
type Job = { id: Nat, starts: Date, ends: Date }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job :=
  Sql.table .jobs (key := .id) |> .withMade .id |> .withCheck "in_order" (job => job.starts ≤ job.ends)

def add (starts ends: Date): Sql.Add Shop := Jobs.table.add (id => { id, starts, ends })

def booked (today starts ends: Date): {Sql Shop, Fail, Throw Text} Nat :=
  if starts < today then Throw.throw "over"
  Sql.transaction (() =>
    match (add starts ends).save with
      | Ok id => id
      | Err _ => Throw.throw "no")

def Fine (shop: Shop): Prop := ∀ (a ∈ shop.jobs) => a.id = a.id

theorem onePart ∀ (shop: Shop) (way: Sql.Way) (today starts ends: Date)
    (before: Fine shop):
    Sql.keeps Fine shop way (Sql.outcome (() => booked today starts ends)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match starts < today with
      | True => before
      | False =>
        match ran: (add starts ends).onModel way.asked shop with
          | Err _ => before
          | Ok (id, after) => (a there => byComputing)

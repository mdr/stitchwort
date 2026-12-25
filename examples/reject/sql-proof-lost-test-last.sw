-- expect-error: E-TYPE-MISMATCH
-- As sql-proof-lost-test.sw, but the proof stops at the lost read, so none of
-- its own `match`es says what the write is: the error names it as the handler's
-- program has it, not by the hidden `match` that it computes to.
import Std (Fail, List, Nat, Option, Sql, Throw, Text)

@[sql]
type Job = { id: Nat, done: Bool, after: Nat }
type Shop = { jobs: List Job }
def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)
def byId (id: Nat): Sql.Query Shop Job := Jobs.table.all |> .whereIs .id id
def finish (id: Nat): Sql.Write Shop := Jobs.table.set [Sql.to .done True] .id (Sql.is id)

def finished (id: Nat): {Sql Shop, Fail, Throw Text} () := Sql.transaction (() =>
  let Some _ := (byId id).first.fetch else Throw.throw "no such job"
  match (finish id).save with
    | Ok _ => ()
    | Err _ => Throw.throw "not saved")

type Sound (shop: Shop): Prop = { keyed: Jobs.table.Keyed shop }

theorem finishedKeeps ∀ (shop: Shop) (way: Sql.Way) (id: Nat)
    (before: Sound shop):
    Sql.keeps (shop => Sound shop) shop way (Sql.outcome (() => finished id)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match (byId id).first.means way shop with
          | None => before
          | Some job =>
            match (byId job.after).first.means way.asked shop with
              | None => before
              | Some _ => before

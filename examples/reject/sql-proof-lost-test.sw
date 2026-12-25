-- expect-error: E-TYPE-MISMATCH
-- A handler that has lost its second read, which the proof still splits on:
-- that `match` decides nothing in the goal, and the error in its arm says so,
-- with the write that the handler is at.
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
              | Some _ =>
                match saved: (finish id).apply shop with
                  | Err _ => before
                  | Ok after => { keyed = Sql.Table.setKeyed [changes := [Sql.to .done True]] .id (Sql.is id) saved }

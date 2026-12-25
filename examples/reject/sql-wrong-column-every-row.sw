-- expect-error: E-TYPE-MISMATCH
-- A query that compares the wrong column, in a theorem about every row it
-- finds: the message shows a small database for which it is false, as it
-- does for a theorem about the first row (SW-8424).
import Std (List, Nat, Sql, Bool)

@[sql]
type Job = { id: Nat, done: Bool, after: Nat }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def after (id: Nat): Sql.Query Shop Job := Jobs.table.all |> .whereIs .id id

theorem allFound ∀ (shop: Shop) (way: Sql.Way) (id: Nat) (job: Job)
    (found: job ∈ (after id).reading.means way shop):
    job ∈ shop.jobs ∧ job.after = id :=
  let among := (after id).allowedFrom shop _ ((after id).fetchAllowed way shop) job found
  let (there, isIt) := Jobs.table.all.whereSound ((Sql.is id).on .after) shop job among
  (there, Sql.isSound .after id job isIt)

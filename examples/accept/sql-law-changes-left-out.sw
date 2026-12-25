-- A law about a write with the changes left out, for a `set` whose changes
-- are all known: `setRefusal` computes in the program's write, and stops at
-- the unknown changes in the law's (SW-8337).
import Std (Bool, List, Nat, Sql, Text)

@[sql]
type Job = { id: Nat, bike: Text, owner: Text, done: Bool }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id) |> .withMade .id

def markDone (id: Nat): Sql.Write Shop := Jobs.table.set [Sql.to .done True] .id (Sql.is id)

theorem keyed ∀ (shop after: Shop) (id: Nat) (done: (markDone id).apply shop = Ok after): Jobs.table.Keyed after :=
  Sql.Table.setKeyed .id (Sql.is id) done

theorem inPlace ∀ (shop after: Shop) (id: Nat)
    (done: (Jobs.table.set [Sql.to .done True] .id (Sql.is id)).apply shop = Ok after):
    Jobs.table.Keyed after :=
  Sql.Table.setKeyed .id (Sql.is id) done

theorem sound ∀ (shop after: Shop) (id: Nat)
    (done: (markDone id).apply shop = Ok after):
    Jobs.table.sound after = True :=
  (Jobs.table.setSaved shop after _ _ done).right

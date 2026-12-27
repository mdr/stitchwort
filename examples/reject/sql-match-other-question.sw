-- expect-error: E-TYPE-MISMATCH
-- The handler asks whether anything small is on the shelf, and its proof
-- matches on whether anything *else* is, which `moves` is about. So the
-- `match` finds its expression in `moves`, and the handler's question stays
-- undecided in both arms. The error is at the last line; what the handler
-- asks is said at the `match` (SW-8872).
import Std (Bool, Fail, Http, List, Nat, Result, Sql, Throw)
import Std.Http (ApiError, Response, Status)

@[sql]
type Item = { id: Nat, size: Nat, shelf: Nat }

type Store = { items: List Item }

def Items.table: Sql.Table Store Item := Sql.table .items (key := .id) |> .withMade .id

def smallOn (shelf size: Nat): Sql.Query Store Item :=
  Items.table.all |> .whereIs .shelf shelf |> .where .size (Sql.lessThan size)

def othersOn (id shelf size: Nat): Sql.Query Store Item := (smallOn shelf size).whereThat ((Sql.is id).on .id).not

def put (id shelf: Nat): Sql.Write Store := Items.table.setExisting [Sql.to .shelf shelf] .id (Sql.is id)

def move (id shelf: Nat): {Sql Store, Fail, Throw ApiError} Response := Sql.transaction (() =>
  if (smallOn shelf 5).any.fetch then Http.refuse Status.conflict "taken" "taken"
  match (put id shelf).save with
    | Ok _ => Http.noContent
    | Err _ => Http.refuse Status.conflict "not_saved" "not saved")

theorem moveKeeps ∀ (rule: Store → Prop) (store: Store) (way: Sql.Way) (id shelf: Nat) (before: rule store)
    (moves: ∀ (after: Store) => (othersOn id shelf 5).any.value store = False
      → (put id shelf).apply store = Ok after
      → rule after):
    Sql.keeps rule store way (Sql.outcome (() => move id shelf)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match none: (othersOn id shelf 5).any.value store with
      | True => before
      | False =>
        match saved: (put id shelf).apply store with
          | Err _ => before
          | Ok after => moves after none saved

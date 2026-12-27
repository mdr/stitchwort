-- The handler asks one query and its proof matches on another. How long until
-- the check says so? `one`: with a single test before the write; `three`: three.
import Std (Bool, Fail, Http, List, Nat, Option, Result, Sql, Throw)
import Std.Http (ApiError, Response, Status)

@[sql]
type Item = { id: Nat, size: Nat, shelf: Nat }

type Store = { items: List Item }

def Items.table: Sql.Table Store Item := Sql.table .items (key := .id) |> .withMade .id

def on (shelf size: Nat): Sql.Query Store Item := Items.table.all |> .whereIs .shelf shelf |> .where .size (Sql.lessThan size)
def others (id shelf size: Nat): Sql.Query Store Item := (on shelf size).whereThat ((Sql.is id).on .id).not

def put (id shelf: Nat): Sql.Write Store := Items.table.setExisting [Sql.to .shelf shelf] .id (Sql.is id)

def one (id shelf: Nat): {Sql Store, Fail, Throw ApiError} Response := Sql.transaction (() =>
  if (on shelf 5).any.fetch then Http.refuse Status.conflict "taken" "taken"
  match (put id shelf).save with
    | Ok _ => Http.noContent
    | Err _ => Http.refuse Status.conflict "not_saved" "not saved")

def three (id shelf: Nat): {Sql Store, Fail, Throw ApiError} Response := Sql.transaction (() =>
  match (Items.table.all |> .whereIs .id id).first.fetch with
    | None => Http.refuse Status.notFound "none" "none"
    | Some item =>
      if !(Items.table.all |> .whereIs .id shelf).any.fetch then Http.refuse Status.notFound "no_shelf" "none"
      if (on shelf item.size).any.fetch then Http.refuse Status.conflict "taken" "taken"
      if (Items.table.all |> .whereIs .shelf shelf).total Sql.count |> .fetch ≥ 3 then
        Http.refuse Status.conflict "full" "full"
      match (put id shelf).save with
        | Ok _ => Http.noContent
        | Err _ => Http.refuse Status.conflict "not_saved" "not saved")

theorem threeKeeps ∀ (rule: Store → Prop) (store: Store) (way: Sql.Way) (id shelf: Nat) (before: rule store)
    (moves: ∀ (after: Store) (item: Item) => (others id shelf item.size).any.value store = False →
      (put id shelf).apply store = Ok after → rule after):
    Sql.keeps rule store way (Sql.outcome (() => three id shelf)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match found: (Items.table.all |> .whereIs .id id).first.means way store with
      | None => before
      | Some item =>
        match there: (Items.table.all |> .whereIs .id shelf).any.value store with
          | False => before
          | True =>
           match none: (others id shelf item.size).any.value store with
             | True => before
             | False =>
               match few: ((Items.table.all |> .whereIs .shelf shelf).total Sql.count).value store ≥ 3 with
                 | True => before
                 | False =>
                   match saved: (put id shelf).apply store with
                     | Err _ => before
                     | Ok after => moves after item none saved

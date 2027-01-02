-- What a write can't be refused with when the table's keys are distinct:
-- so that a handler which gives up rows and ignores the answer needs no
-- branch for a clash that can't be. Sql/Keyed.sw says what a write leaves.
namespace Sql
import Sql.Clash (Taken)

--| Rows that don't share the key still don't when some are left out.
theorem Sql.Unique.keptFilter ∀ (unique: Sql.Unique row) (rows: List row) (keep: row → Bool)
    (kept: unique.kept rows = True):
    unique.kept (rows.filter keep) = True :=
  match rows with
    | [] => byComputing
    | [head, ..rest] =>
      match noClash: rest.any (unique.clash head), keptRest: unique.kept rest with
        | False, True =>
          let later := unique.keptFilter rest keep keptRest
          match keep head with
            | False => later
            | True =>
              let apart: (rest.filter keep).any (unique.clash head) = False :=
                (List.anyReadsFalse (rest.filter keep) (unique.clash head)).backward (other inKept =>
                  (List.anyReadsFalse rest (unique.clash head)).forward noClash other
                    (List.memFilterElim rest keep inKept).left)
              rewrite apart, later

--| Rows that don't share the key still don't when each is changed and
--| keeps its values in the key's columns.
theorem Sql.Unique.keptMap ∀ (unique: Sql.Unique row) (f: row → row) (rows: List row)
    (kept: unique.kept rows = True)
    (same: ∀ (r: row) => unique.values (f r) = unique.values r):
    unique.kept (rows.map f) = True :=
  match after: unique.kept (rows.map f) with
    | True => byComputing
    | False =>
      match unique.brokenBy f rows kept after with
        | ((first, second), together, hit) =>
          let apart := unique.keptApart rows kept first second together
          (Bool.falseNotTrue (Eq.trans apart.flipped (rewrite <- same first, <- same second then hit))).impossible

--| In a table whose keys are distinct, the rows share no one of them.
theorem Sql.Table.keyedOn ∀ [table: Sql.Table db row] [state: db] (keyed: table.Keyed state) (unique: Sql.Unique row)
    (member: unique ∈ table.uniques):
    unique.kept (table.rows state) = True :=
  List.allMember (.kept (table.rows state)) table.uniques keyed unique member

--| New rows that share none of the table's keys are saved, in a table that
--| refers to none and that none refers to.
theorem Sql.Table.settleSaves ∀ (table: Sql.Table db row) (state: db) (new: List row)
    (kept: ∀ (unique ∈ table.uniques) => unique.kept new = True)
    (refers: table.references = [])
    (referred: table.referredBy = []):
    table.settle state new = Ok (table.put state new) :=
  match taken: table.uniques.find (unique => !(unique.kept new)) with
    | None => rewrite refers, referred
    | Some unique =>
      let found := List.findSome table.uniques (unique => !(unique.kept new)) unique taken
      (Bool.falseNotTrue
        (Eq.trans (Bool.notTrue (unique.kept new) found.left).flipped (kept unique found.right))).impossible

--| A `delete` is never refused as `Taken` while the table is
--| [`Sql.Table.Keyed`]: fewer rows share no more keys.
theorem Sql.Table.deleteThatNotTaken ∀ [table: Sql.Table db row] [state: db] (condition: Sql.Condition row)
    (name: Text) (keyed: table.Keyed state):
    (table.deleteThat condition).apply state ≠ Err (Taken name) :=
  refused =>
    match table.settleTaken state _ name refused with
      | (unique, member, broken) =>
        Bool.falseNotTrue (Eq.trans broken.flipped (unique.keptFilter _ _ (Sql.Table.keyedOn keyed unique member)))

--| [`Sql.Table.deleteThatNotTaken`] of a delete by one field.
theorem Sql.Table.deleteNotTaken ∀ [table: Sql.Table db row] [state: db] (of: FieldOf row a) (check: Sql.Test a)
    (name: Text) (keyed: table.Keyed state):
    (table.delete of check).apply state ≠ Err (Taken name) :=
  Sql.Table.deleteThatNotTaken (check.on of) name keyed

--| Nor is a delete that must find a row, which is refused as `NoSuchRow`
--| when there is none.
theorem Sql.Table.deleteExistingNotTaken ∀ [table: Sql.Table db row] [state: db] (of: FieldOf row a) (check: Sql.Test a)
    (name: Text) (keyed: table.Keyed state):
    (table.deleteExisting of check).apply state ≠ Err (Taken name) :=
  match (table.rows state).any (check.on of).holds with
    | True => Sql.Table.deleteThatNotTaken (check.on of) name keyed
    | False => cases

--| A `set` is never refused as `Taken` while the table is
--| [`Sql.Table.Keyed`], if it leaves every row's values in the key and in
--| the unique columns as they were. `apart` says so.
theorem Sql.Table.setThatNotTaken ∀ [table: Sql.Table db row] [state: db] (changes: List (Sql.Change row))
    (condition: Sql.Condition row) (name: Text) (keyed: table.Keyed state)
    (apart: ∀ (r: row) => ∀ (unique ∈ table.uniques) => unique.values (Sql.Change.all changes r) = unique.values r):
    (table.setThat changes condition).apply state ≠ Err (Taken name) :=
  match made: changes.find (change => table.isMade change.name) with
    | Some change => cases
    | None =>
      match unfit: Sql.Change.firstUnheld changes with
        | Some change => cases
        | None =>
          match rule: table.checks.find (check =>
            (table.rows state).any (r => condition.holds r && !(check.holds (Sql.Change.all changes r)))) with
            | Some check => cases
            | None => refused =>
              match table.settleTaken state _ name refused with
                | (unique, member, broken) =>
                  let same: ∀ (r: row) => unique.values (if condition.holds r then Sql.Change.all changes r else r)
                    = unique.values r :=
                    r =>
                      match condition.holds r with
                        | True => apart r unique member
                        | False => byComputing
                  Bool.falseNotTrue
                    (Eq.trans broken.flipped (unique.keptMap _ _ (Sql.Table.keyedOn keyed unique member) same))

--| A `change` is never refused as `Taken` while the table is
--| [`Sql.Table.Keyed`], if it has no unique column but its key: the row
--| replaced is the only one with the new row's key.
theorem Sql.Table.changeNotTaken ∀ [table: Sql.Table db row] [state: db] (new: row)
    (name: Text) (keyed: table.Keyed state)
    (only: table.unique = []):
    (table.change new).apply state ≠ Err (Taken name) :=
  refused =>
    match table.changeTakenFound state new name keyed refused with
      | (r, blocks, there) =>
        let passes := (List.memFilterElim (table.rows state) _ blocks).right
        let split := Sql.Condition.andHolds (Sql.Unique.anyShares table.unique new) (table.key.shares new).notTrue r
        Bool.falseNotTrue (rewrite only at split then Eq.trans split.flipped (rewrite only at passes then passes))

--| In a table that refers to none and that none refers to, a delete is
--| always saved while the table is [`Sql.Table.Keyed`], so a handler may
--| ignore its answer. `refers` and `referred` are `byComputing` for a table
--| written out.
theorem Sql.Table.deleteSaves ∀ [table: Sql.Table db row] [state: db] (of: FieldOf row a)
    (check: Sql.Test a) (keyed: table.Keyed state)
    (refers: table.references = [])
    (referred: table.referredBy = []):
    (table.delete of check).apply state = Ok ((table.delete of check).does state) :=
  table.settleSaves state _
    (unique member => unique.keptFilter _ _ (Sql.Table.keyedOn keyed unique member))
    refers
    referred

--| A row of [`Sql.Table.NotTaken.seats`].
type Sql.Table.NotTaken.Seat = { id: Nat, label: Text, until: Option Nat }

--| A table for the example below: a key, a unique column and a plain one.
def Sql.Table.NotTaken.seats: Sql.Table (List Sql.Table.NotTaken.Seat) Sql.Table.NotTaken.Seat := {
  name = "seats",
  shape = Sql.Shape.of ((id: Nat) (label: Text) (until: Option Nat) => { id, label, until })
    |> .with (.id)
    |> .with (.label)
    |> .with (.until),
  key = Sql.unique (.id),
  unique = [Sql.unique (.label)],
  rows = rows => rows,
  put = state new => new,
  stored = state new => byComputing
}

--| How the conditions are met for a table written out: a set of a column
--| in no key isn't `Taken`, and a delete is saved.
theorem Sql.Table.NotTaken.example ∀ (state: List Sql.Table.NotTaken.Seat)
    (id: Nat) (keyed: Sql.Table.NotTaken.seats.Keyed state):
    (Sql.Table.NotTaken.seats.setThat [Sql.to (.until) None] ((Sql.is id).on (.id))).apply state ≠ Err (Taken "seats")
      ∧ (Sql.Table.NotTaken.seats.delete (.id) (Sql.is id)).apply state
        = Ok ((Sql.Table.NotTaken.seats.delete (.id) (Sql.is id)).does state) :=
  Both
    (Sql.Table.setThatNotTaken _ _ _ keyed (r =>
      unique member =>
        match member with
          | Inl isKey => rewrite <- isKey
          | Inr (Inl isLabel) => rewrite <- isLabel
          | Inr (Inr none) => none.impossible))
    (Sql.Table.deleteSaves (.id) (Sql.is id) keyed byComputing byComputing)

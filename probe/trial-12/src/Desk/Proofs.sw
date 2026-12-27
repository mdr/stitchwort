namespace Desk.Proofs

import Desk.Service (store)
import Desk.Store (Desk, Refunds, Row, put)
import Std (Bool, DecEq, Exists, Eq, List, Option, Result, Sql, Text, byDecision)
import Std.Http (ApiError)

--| One item put in front, and what `others` says goes, taken out.
def step (others: a → a → Bool) (xs: List a) (x: a): List a := [x, ..xs.filter (others x)]

def puts (others: a → a → Bool): (new: List a) → (old: List a) → List a
  | [], old => old
  | [x, ..rest], old => puts others rest (step others old x)

def outside (others: a → a → Bool) (new: List a) (r: a): Bool := new.all (x => others x r)

theorem putsAre ∀ (others: a → a → Bool) (new old: List a):
    puts others new old = puts others new [] ++ old.filter (outside others new) :=
  match new with
    | [] => (List.filterAll _ old (x there => byComputing)).flipped
    | [x, ..rest] =>
      let keep := outside others rest
      let split: (step others old x).filter keep = [x].filter keep ++ old.filter (outside others [x, ..rest]) :=
        rewrite <- List.filterFilter (others x) keep old then List.filterAppend [x] (old.filter (others x)) keep
      rewrite putsAre others rest (step others old x), putsAre others rest (step others [] x), split then
        (List.appendAssoc _ _ _).flipped

theorem putsFrom ∀ (others: a → a → Bool) (new old: List a): ∀ (r ∈ puts others new old) => r ∈ new ∨ r ∈ old :=
  match new with
    | [] => r there => Inr there
    | [x, ..rest] => r there =>
      match putsFrom others rest (step others old x) r there with
        | Inl later => Inl (Inr later)
        | Inr (Inl same) => Inl (Inl same)
        | Inr (Inr was) => Inr (List.memFilter old (others x) was).left

theorem putsTwice ∀ (others: a → a → Bool) (self: ∀ (x: a) => others x x = False) (new old: List a):
    puts others new (puts others new old) = puts others new old :=
  let keep := outside others new
  let gone: (puts others new []).filter keep = [] := List.filterNone keep _ (r there =>
    match putsFrom others new [] r there with
      | Inl isNew =>
        match kept: keep r with
          | True => (Bool.falseNotTrue (Eq.trans (self r).flipped (List.allMember _ new kept r isNew))).impossible
          | False => byComputing
      | Inr none => none.impossible)
  let again: (old.filter keep).filter keep = old.filter keep := List.filterFilterWithin keep keep old (x yes => yes)
  rewrite putsAre others new (puts others new old), putsAre others new old, List.filterAppend _ _ keep, gone, again

--| Whether a row is another refund than `row`.
def Row.others (row r: Row): Bool := !(((Sql.is row.id).on (.id)).holds r)

theorem Row.notOther ∀ (row: Row): row.others row = False := rewrite Sql.isFinds (.id) row byComputing

--| The desk after storing rows: each put, up to the first that the database can't hold.
def leftBy (desk: Desk): (rows: List Row) → Desk
  | [] => desk
  | [row, ..rest] =>
    match (put row).apply desk with
      | Ok next => leftBy next rest
      | Err _ => desk

--| The rows before the first that the database can't hold.
def fitting: List Row → List Row
  | [] => []
  | [row, ..rest] =>
    match (put row).refused with
      | None => [row, ..fitting rest]
      | Some _ => []

--| What a sync stores leaves, whatever the database chooses.
def stored (desk: Desk) (way: Sql.Way) (rows: List Row): Desk :=
  (Sql.onModel desk way (Sql.outcome [r := ApiError] (() => store rows))).fst

theorem storedIs ∀ (rows: List Row) (desk: Desk) (way: Sql.Way): stored desk way rows = leftBy desk rows :=
  match rows with
    | [] => byComputing
    | [row, ..rest] =>
      match saved: (put row).apply desk with
        | Err _ => byComputing
        | Ok next => storedIs rest next way

theorem Row.apart ∀ (row r: Row) (other: row.others r = True): Refunds.table.key.clash row r = False :=
  match same: row.id == r.id with
    | True =>
      let found := Sql.isFinds (.id) r (DecEq.sound same).flipped
      (Bool.falseNotTrue (rewrite found at other then other)).impossible
    | False => byComputing

--| Two writes in one are saved when each is.
theorem thenSaves ∀ (first second: Sql.Write db) (state middle after: db)
    (free: first.refused = None) (alsoFree: second.refused = None)
    (one: first.apply state = Ok middle) (other: second.apply middle = Ok after):
    (first.then second).apply state = Ok after :=
  rewrite free, alsoFree, one then other

--| A row that fits is saved in front of the others, and the table's ids are still apart.
theorem putSaves ∀ (row: Row) (desk: Desk) (keyed: Refunds.table.Keyed desk) (fits: (put row).refused = None):
    (put row).apply desk = Ok { desk | refunds = step Row.others desk.refunds row }
      ∧ Refunds.table.Keyed { desk | refunds = step Row.others desk.refunds row } :=
  let wipe := Refunds.table.delete .id (Sql.is row.id)
  let middle: Desk := { desk | refunds = desk.refunds.filter row.others }
  let wiped: wipe.apply desk = Ok middle := Sql.Table.deleteSaves .id (Sql.is row.id) keyed byComputing byComputing
  let writable: Refunds.table.insertRefusal row = None := fits
  let free: middle.refunds.any (Refunds.table.key.clash row) = False :=
    (List.anyReadsFalse _ _).backward (r there => row.apart r (List.memFilter _ _ there).right)
  let added: (Refunds.table.insert row).apply middle = Ok { desk | refunds = step Row.others desk.refunds row } :=
    Refunds.table.insertSucceeds middle row
      (Sql.Table.deleteKeyed wiped)
      writable
      (unique there => match there with
        | Inl isKey => rewrite <- isKey then free
        | Inr none => none.impossible)
      (reference none => none.impossible)
      (referrer none => none.impossible)
  (thenSaves wipe (Refunds.table.insert row) desk middle _ byComputing writable wiped added, Sql.Table.insertKeyed added)

theorem noneOrSome ∀ (found: Option a): found = None ∨ ∃ (x: a) => found = Some x := match found with
  | None => Inl byComputing
  | Some x => Inr (Witness x byComputing)

theorem withIs ∀ (rows: List Row) (desk: Desk) (keyed: Refunds.table.Keyed desk):
    leftBy desk rows = { desk | refunds = puts Row.others (fitting rows) desk.refunds }
      ∧ Refunds.table.Keyed (leftBy desk rows) :=
  match rows with
    | [] => (byComputing, keyed)
    | [row, ..rest] =>
      match noneOrSome (put row).refused with
        | Inl fits =>
          let (saved, next) := putSaves row desk keyed fits
          rewrite fitting.eq2.none row rest fits, leftBy.eq2.ok desk row rest _ saved then withIs rest _ next
        | Inr (Witness clash refused) =>
          rewrite fitting.eq2.some row rest clash refused, refused then (byComputing, keyed)

--| A second sync of the same refunds leaves both tables just as the first left them. The first may have stopped
--| half-way, at a row that the database can't hold. `desk` is any whose table has no id twice, which its primary key
--| sees to, and `way` and `later` are whatever the database chooses.
--|
--| A stored row goes in front, and any with its id goes out (`step`). So what a list of rows leaves is the last of each
--| id, and then the old rows with no id of the list's (`putsAre`): the same, with those already there (`putsTwice`).
theorem secondSyncChangesNothing ∀ (rows: List Row) (desk: Desk) (way later: Sql.Way)
    (keyed: Refunds.table.Keyed desk):
    stored (stored desk way rows) later rows = stored desk way rows :=
  let (once, still) := withIs rows desk keyed
  let (twice, _) := withIs rows (leftBy desk rows) still
  rewrite storedIs rows desk way, storedIs rows (leftBy desk rows) later, twice, once,
    putsTwice Row.others Row.notOther (fitting rows) desk.refunds

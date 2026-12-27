import Sql.Clash (Taken, CantHold, NoSuchRow)

-- The theorems about writes that must find a row (Sql/Existing.sw), and
-- their tests. What such a write does when it is saved is what the plain
-- write does, so the laws of `set`, `change` and `delete` serve for it.

--| A write that must find a row, saved: the plain write was saved, with
--| the same outcome, and there was a row.
theorem Sql.Table.findingSaved ∀ (table: Sql.Table db row) (finds: row → Bool) (write: Sql.Write db) (state after: db)
    (saved: (table.finding finds write).apply state = Ok after):
    write.apply state = Ok after ∧ (table.rows state).any finds = True :=
  match fit: write.refused with
    | None =>
      match found: (table.rows state).any finds with
        | True => Both saved byComputing

--| With no row to find and nothing refused before sending, the answer is
--| `NoSuchRow`.
theorem Sql.Table.findingNone ∀ (table: Sql.Table db row) (finds: row → Bool) (write: Sql.Write db) (state: db)
    (none: (table.rows state).any finds = False)
    (fit: write.refused = None):
    (table.finding finds write).apply state = Err (NoSuchRow table.name) :=
  rewrite fit, none

--| A write that must find a row is honest, whatever the plain one is.
theorem Sql.Table.findingHonest ∀ (table: Sql.Table db row) (finds: row → Bool) (write: Sql.Write db):
    (table.finding finds write).Honest :=
  state clash known => match fit: write.refused with | Some other => Eq.cong Err (Option.someInjective known)

--| No constraint of a table is reported as `NoSuchRow`.
theorem Sql.Table.settleNotNone ∀ (table: Sql.Table db row) (state: db) (new: List row) (name: Text):
    table.settle state new ≠ Err (NoSuchRow name) :=
  match taken: table.uniques.find (unique => !(unique.kept new)) with
    | Some _ => cases
    | None =>
      match missing: table.references.find (reference => !(new.all (reference.present (table.put state new)))) with
        | Some _ => cases
        | None =>
          match used: table.referredBy.find (referrer => !(referrer.intact (table.put state new))) with
            | Some _ => cases
            | None => cases

--| No value is refused with `NoSuchRow` before a write is sent.
theorem Sql.Table.unfitNotNone ∀ (table: Sql.Table db row) (new: row) (name: Text):
    table.unfit new ≠ Some (NoSuchRow name) :=
  match held: table.unheld new with
    | Some _ => cases
    | None => cases

--| No rule of a table's is refused with `NoSuchRow`.
theorem Sql.Table.failingNotNone ∀ (table: Sql.Table db row) (fails: Sql.Check row → Bool) (name: Text):
    table.failing fails ≠ Some (NoSuchRow name) :=
  match held: table.checks.find fails with
    | Some _ => cases
    | None => cases

--| No whole row is refused with `NoSuchRow` before a write is sent.
theorem Sql.Table.unwritableNotNone ∀ (table: Sql.Table db row) (new: row) (name: Text):
    table.unwritable new ≠ Some (NoSuchRow name) :=
  match rule: table.broken new with
    | Some clash => refused => table.failingNotNone _ name (Eq.trans rule refused)
    | None => table.unfitNotNone new name

--| A plain `set` is never refused with `NoSuchRow`, before it is sent or
--| after.
theorem Sql.Table.setNotNone ∀ (table: Sql.Table db row) (state: db) (changes: List (Sql.Change row))
    (condition: Sql.Condition row) (name: Text):
    table.setRefusal changes ≠ Some (NoSuchRow name)
      ∧ (table.setThat changes condition).apply state ≠ Err (NoSuchRow name) :=
  match made: changes.find (change => table.isMade change.name) with
    | Some _ => (cases, cases)
    | None =>
      match unfit: Sql.Change.firstUnheld changes with
        | Some _ => (cases, cases)
        | None => (
          cases,
          match rule: table.checks.find (check =>
            (table.rows state).any (r => condition.holds r && !(check.holds (Sql.Change.all changes r)))) with
            | Some _ => cases
            | None => table.settleNotNone state _ name
        )

--| A plain `change` is never refused with `NoSuchRow`, before it is sent
--| or after.
theorem Sql.Table.changeNotNone ∀ (table: Sql.Table db row) (state: db) (new: row) (name: Text):
    table.changeRefusal new ≠ Some (NoSuchRow name) ∧ (table.change new).apply state ≠ Err (NoSuchRow name) :=
  let known: table.changeRefusal new ≠ Some (NoSuchRow name) := match made: table.made with
    | None => table.unwritableNotNone new name
    | Some column =>
      match inKey: table.key.columns.contains column.name with
        | True => table.unwritableNotNone new name
        | False => cases
  (
    known,
    match fit: table.changeRefusal new with
      | Some _ => refused => known (Eq.cong Some (Result.errInjective refused))
      | None => table.settleNotNone state _ name
  )

--| A write that must find a row answers `NoSuchRow` only when there is
--| none, if the plain write never answers it.
theorem Sql.Table.findingRefused ∀ (table: Sql.Table db row) (finds: row → Bool) (write: Sql.Write db)
    (state: db) (name: Text)
    (known: write.refused ≠ Some (NoSuchRow name))
    (plain: write.apply state ≠ Err (NoSuchRow name))
    (refused: (table.finding finds write).apply state = Err (NoSuchRow name)):
    (table.rows state).any finds = False :=
  match fit: write.refused with
    | Some other => Void.impossible (known (Eq.cong Some (Result.errInjective refused)))
    | None =>
      match found: (table.rows state).any finds with
        | False => byComputing
        | True => Void.impossible (plain refused)

--| A `deleteExisting` that was saved is a [`Sql.Table.deleteThat`] that
--| was saved, so that every law of a delete ([`Sql.Table.deleteRow`],
--| [`Sql.Table.deleteIntact`]) serves for it; and there was a row to
--| remove.
theorem Sql.Table.deleteExistingSaved ∀ (table: Sql.Table db row) (state after: db) (condition: Sql.Condition row)
    (saved: (table.deleteExistingThat condition).apply state = Ok after):
    (table.deleteThat condition).apply state = Ok after ∧ (table.rows state).any condition.holds = True :=
  table.findingSaved condition.holds (table.deleteThat condition) state after saved

--| A `deleteExisting` answers `NoSuchRow` only when the condition is true
--| of no row: a 404 made from it is never wrong.
theorem Sql.Table.deleteExistingRefused ∀ (table: Sql.Table db row) (state: db)
    (condition: Sql.Condition row) (name: Text)
    (refused: (table.deleteExistingThat condition).apply state = Err (NoSuchRow name)):
    (table.rows state).any condition.holds = False :=
  match found: (table.rows state).any condition.holds with
    | False => byComputing
    | True => Void.impossible (table.settleNotNone state _ name refused)

--| And whenever the condition is true of no row, `NoSuchRow` is what it
--| answers: no 404 is left out.
theorem Sql.Table.deleteExistingNone ∀ (table: Sql.Table db row) (state: db) (condition: Sql.Condition row)
    (none: (table.rows state).any condition.holds = False):
    (table.deleteExistingThat condition).apply state = Err (NoSuchRow table.name) :=
  table.findingNone condition.holds (table.deleteThat condition) state none byComputing

--| A `setExisting` that was saved is a [`Sql.Table.setThat`] that was
--| saved, so that every law of a `set` serves for it; and there was a row
--| to change.
theorem Sql.Table.setExistingSaved ∀ (table: Sql.Table db row) (state after: db)
    (changes: List (Sql.Change row)) (condition: Sql.Condition row)
    (saved: (table.setExistingThat changes condition).apply state = Ok after):
    (table.setThat changes condition).apply state = Ok after ∧ (table.rows state).any condition.holds = True :=
  table.findingSaved condition.holds (table.setThat changes condition) state after saved

--| [`Sql.Table.setStays`] of a `setExisting`: a row that was there is there after
--| it, changed or not.
theorem Sql.Table.setExistingStays ∀ [state after: db] [changes: List (Sql.Change row)] [of: FieldOf row a]
    [check: Sql.Test a] [r: row] (table: Sql.Table db row)
    (saved: (table.setExisting changes of check).apply state = Ok after)
    (there: r ∈ table.rows state):
    (if (check.on of).holds r then Sql.Change.all changes r else r) ∈ table.rows after :=
  table.setStays (table.setExistingSaved state after changes (check.on of) saved).left there

--| [`Sql.Table.setSome`] of a `setExisting`: a rule of the kind "at least one
--| row …" is kept by changes that undo it for none.
theorem Sql.Table.setExistingSome ∀ [state after: db] [changes: List (Sql.Change row)] [of: FieldOf row a]
    [check: Sql.Test a] [holds: row → Prop] (table: Sql.Table db row)
    (saved: (table.setExisting changes of check).apply state = Ok after)
    (some: ∃ (r ∈ table.rows state) => holds r)
    (keeps: ∀ (r ∈ table.rows state) => holds r → holds (Sql.Change.all changes r)):
    ∃ (r ∈ table.rows after) => holds r :=
  table.setSome (table.setExistingSaved state after changes (check.on of) saved).left some keeps

--| A `setExisting` answers `NoSuchRow` only when the condition is true of
--| no row.
theorem Sql.Table.setExistingRefused ∀ (table: Sql.Table db row) (state: db) (changes: List (Sql.Change row))
    (condition: Sql.Condition row) (name: Text)
    (refused: (table.setExistingThat changes condition).apply state = Err (NoSuchRow name)):
    (table.rows state).any condition.holds = False :=
  let never := table.setNotNone state changes condition name
  table.findingRefused condition.holds (table.setThat changes condition) state name never.left never.right refused

--| And whenever the condition is true of no row, `NoSuchRow` is what it
--| answers, for changes a database can hold (`fit`). Others are refused
--| for that, whatever the rows.
theorem Sql.Table.setExistingNone ∀ (table: Sql.Table db row) (state: db)
    (changes: List (Sql.Change row)) (condition: Sql.Condition row)
    (none: (table.rows state).any condition.holds = False)
    (fit: table.setRefusal changes = None):
    (table.setExistingThat changes condition).apply state = Err (NoSuchRow table.name) :=
  table.findingNone condition.holds (table.setThat changes condition) state none fit

--| A `changeExisting` that was saved is a [`Sql.Table.change`] that was
--| saved, so that every law of a `change` serves for it; and some row had
--| the new row's key.
theorem Sql.Table.changeExistingSaved ∀ (table: Sql.Table db row) (state after: db) (new: row)
    (saved: (table.changeExisting new).apply state = Ok after):
    (table.change new).apply state = Ok after ∧ (table.rows state).any (r => table.key.clash r new) = True :=
  table.findingSaved (r => table.key.clash r new) (table.change new) state after saved

--| A `changeExisting` answers `NoSuchRow` only when no row has the new
--| row's key.
theorem Sql.Table.changeExistingRefused ∀ (table: Sql.Table db row) (state: db) (new: row) (name: Text)
    (refused: (table.changeExisting new).apply state = Err (NoSuchRow name)):
    (table.rows state).any (r => table.key.clash r new) = False :=
  let never := table.changeNotNone state new name
  table.findingRefused (r => table.key.clash r new) (table.change new) state name never.left never.right refused

--| And whenever no row has the new row's key, `NoSuchRow` is what it
--| answers, for a row a database can hold (`fit`).
theorem Sql.Table.changeExistingNone ∀ (table: Sql.Table db row) (state: db) (new: row)
    (none: (table.rows state).any (r => table.key.clash r new) = False)
    (fit: table.changeRefusal new = None):
    (table.changeExisting new).apply state = Err (NoSuchRow table.name) :=
  table.findingNone (r => table.key.clash r new) (table.change new) state none fit

test "Sql: a write that must find a row is refused when there is none, where the plain one is saved" :=
  let rows := [{ a = 1, b = Some 4 }, { a = 2, b = None }]
  let table := Sql.Example.table
  (table.deleteExisting Sql.Example.a (Sql.is 1)).apply rows == Ok [{ a = 2, b = None }]
    ∧ (table.deleteExisting Sql.Example.a (Sql.is 9)).apply rows == Err (NoSuchRow "pairs")
    ∧ (table.delete Sql.Example.a (Sql.is 9)).apply rows == Ok rows
    ∧ (table.setExisting [Sql.to Sql.Example.b None] Sql.Example.a (Sql.is 1)).apply rows
      == Ok [{ a = 1, b = None }, { a = 2, b = None }]
    ∧ (table.setExisting [Sql.to Sql.Example.b None] Sql.Example.a (Sql.is 9)).apply rows == Err (NoSuchRow "pairs")
    ∧ (table.changeExisting { a = 2, b = Some 5 }).apply rows == Ok [{ a = 1, b = Some 4 }, { a = 2, b = Some 5 }]
    ∧ (table.changeExisting { a = 9, b = None }).apply rows == Err (NoSuchRow "pairs")

test "Sql: a row that holds the new value already is found, and an unknown condition finds none" :=
  let rows := [{ a = 1, b = None }]
  let table := Sql.Example.table
  (table.setExisting [Sql.to Sql.Example.b None] Sql.Example.a (Sql.is 1)).apply rows == Ok rows
    ∧ (table.deleteExisting Sql.Example.b (Sql.is (Some 4)).not).apply rows == Err (NoSuchRow "pairs")

test "Sql: a write that must find a row sends the plain one's statements, and the last is refused when it changes none" :=
  let plain := Sql.Example.table.set [Sql.to Sql.Example.b (Some 5)] Sql.Example.a (Sql.is 1)
  let existing := Sql.Example.table.setExisting [Sql.to Sql.Example.b (Some 5)] Sql.Example.a (Sql.is 1)
  existing.steps.map .statement == plain.steps.map .statement
    ∧ existing.steps.map .noChange == [None, None, Some (NoSuchRow "pairs")]
    ∧ existing.steps.map .atRows == plain.steps.map .atRows

test "Sql: a refusal for no row takes back the writes before it, and one known before sending comes first" :=
  let table := Sql.Example.table
  let insert := table.insert { a = 3, b = None }
  (insert.then (table.deleteExisting Sql.Example.a (Sql.is 9))).leaves [{ a = 1, b = None }] == [{ a = 1, b = None }]
    ∧ ((table.deleteExisting Sql.Example.a (Sql.is 9)).then insert).apply [{ a = 1, b = None }]
      == Err (NoSuchRow "pairs")
    ∧ ((table.deleteExisting Sql.Example.a (Sql.is 3)).then insert).apply [{ a = 3, b = Some 1 }]
      == Ok [{ a = 3, b = None }]
    ∧ (table.setExisting [Sql.to Sql.Example.b (Some 9223372036854775808)] Sql.Example.a (Sql.is 9)).apply []
      == Err (CantHold "pairs" "b" Sql.Unheld.OutsideBigint)
    ∧ (table.setExisting [Sql.to Sql.Example.b (Some 9223372036854775808)] Sql.Example.a (Sql.is 9)).steps.isEmpty
    ∧ (table.setExisting [Sql.to Sql.Example.b (Some 4)] Sql.Example.a (Sql.is 1)).apply [
      { a = 1, b = None },
      { a = 2, b = Some 4 }
    ]
      == Err (Taken "pairs")

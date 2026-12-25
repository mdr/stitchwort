-- A table's rules about one row (`.withCheck`) as facts: a row that a write
-- saved keeps them, and every row of the table does if every row did before.
namespace Sql

--| Every row of the table keeps every rule the table declares with
--| [`Sql.Table.withCheck`]. Written in a rule on the model, beside what the
--| rule is about,
--|
--|     type Promise (hall: Hall): Prop = { ordered: Bookings.table.Checked hall, … }
--|
--| it says of each booking what the declaration does, and
--| [`Sql.Table.rowKeeps`] reads it off. It costs a word at each write, as
--| [`Sql.Table.Keyed`] does: `Sql.Table.setChecked .id (Sql.is id)
--| before.ordered done`.
--|
--| Unlike a key, a rule is judged only on the rows a write adds or changes. So
--| each law here takes the fact for the rows before (`checked`), and what is
--| left to whoever uses a theorem is that the rows there at the first request
--| keep the rule, and that no other program writes one that breaks it. The
--| database's own check sees to both, if it says no less than the rule.
def Sql.Table.Checked (table: Sql.Table db row) (state: db): Prop :=
  ∀ (r ∈ table.rows state) => table.checks.all (.holds r) = True

--| That the row keeps the table's rule of that name. For a table written out it
--| computes to the rule itself: `Bookings.table.KeepsCheck "ends_after_start"
--| booking` is `(booking.starts < booking.ends) = True`. Of a name the table
--| doesn't declare it says nothing.
def Sql.Table.KeepsCheck (table: Sql.Table db row) (name: Text) (r: row): Prop :=
  match table.checks.find (.name == name) with
    | Some check => check.holds r = True
    | None => True

--| A row that keeps every rule keeps the one of that name.
theorem Sql.Table.keepsNamed ∀ (table: Sql.Table db row) (name: Text) (r: row)
    (all: table.checks.all (.holds r) = True):
    table.KeepsCheck name r :=
  match named: table.checks.find (.name == name) with
    | None => byComputing
    | Some check =>
      List.allMember (.holds r) table.checks all check (List.findSome table.checks (.name == name) check named).right

--| Each row of a [`Sql.Table.Checked`] table keeps the rule of that name:
--|
--|     let ordered: (booking.starts < booking.ends) = True :=
--|       Bookings.table.rowKeeps "ends_after_start" before.ordered inBookings
theorem Sql.Table.rowKeeps ∀ [state: db] [r: row] (table: Sql.Table db row) (name: Text) (checked: table.Checked state)
    (inRows: r ∈ table.rows state):
    table.KeepsCheck name r :=
  table.keepsNamed name r (checked r inRows)

--| A row that breaks none of the rules keeps them all.
theorem Sql.Table.brokenNone ∀ (table: Sql.Table db row) (r: row)
    (none: table.broken r = None):
    table.checks.all (.holds r) = True :=
  match found: table.checks.find (check => !(check.holds r)) with
    | None => (List.allReads table.checks (.holds r)).backward (check member =>
      Bool.notFalse (check.holds r) (List.findNoneFails table.checks (check => !(check.holds r)) found check member))

--| A row an `insert` saved keeps every rule of the table's.
theorem Sql.Table.insertKeepsAll ∀ [table: Sql.Table db row] [state after: db] (new: row)
    (saved: (table.insert new).apply state = Ok after):
    table.checks.all (.holds new) = True :=
  match made: table.made with
    | None =>
      match kept: table.broken new with
        | None => table.brokenNone new kept

--| A row an `insert` saved keeps the rule of that name, whatever the rows
--| before: `Bookings.table.insertKeepsCheck "ends_after_start" booking saved`.
theorem Sql.Table.insertKeepsCheck ∀ [state after: db] (table: Sql.Table db row) (name: Text) (new: row)
    (saved: (table.insert new).apply state = Ok after):
    table.KeepsCheck name new :=
  table.keepsNamed name new (Sql.Table.insertKeepsAll new saved)

--| A row an `add` saved keeps every rule, with the number it was given.
theorem Sql.Made.insertKeepsAll ∀ (made: Sql.Made db row) (make: Nat → row) (state after: db)
    (key: Nat) (saved: (made.insert make).Allows state (Ok (key, after))):
    made.table.checks.all (.holds (made.row make key)) = True :=
  let did: made.inserted make key state = Ok after := saved.right
  match refused: made.refusal make (made.row make key) with
    | None =>
      match kept: made.table.broken (made.row make key) with
        | None => made.table.brokenNone (made.row make key) kept
        | Some clash =>
          match settled: made.table.settle state [made.row make key, ..made.table.rows state] with
            | Ok _ => cases

--| The rows a saved `set` changed keep every rule, as they are after it.
theorem Sql.Table.setKeepsAll ∀ [table: Sql.Table db row] [state after: db]
    [changes: List (Sql.Change row)] (condition: Sql.Condition row)
    (saved: (table.setThat changes condition).apply state = Ok after) (r: row)
    (inRows: r ∈ table.rows state)
    (changed: condition.holds r = True):
    table.checks.all (.holds (Sql.Change.all changes r)) = True :=
  match fit: table.setRefusal changes with
    | None =>
      match found: table.checks.find (check =>
        (table.rows state).any (r => condition.holds r && !(check.holds (Sql.Change.all changes r)))) with
        | None => (List.allReads table.checks (.holds (Sql.Change.all changes r))).backward (check member =>
          let none :=
            (List.anyReadsFalse (table.rows state) (r =>
              condition.holds r && !(check.holds (Sql.Change.all changes r)))).forward
              (List.findNoneFails table.checks _ found check member)
              r
              inRows
          Bool.notFalse (check.holds (Sql.Change.all changes r)) (rewrite changed at none then none))

--| A row a `change` saved keeps every rule of the table's.
theorem Sql.Table.changeKeepsAll ∀ [table: Sql.Table db row] [state after: db] (new: row)
    (saved: (table.change new).apply state = Ok after):
    table.checks.all (.holds new) = True :=
  match made: table.made with
    | None =>
      (match kept: table.broken new with
        | None => table.brokenNone new kept)
    | Some column =>
      match inKey: table.key.columns.contains column.name with
        | True =>
          match kept: table.broken new with
            | None => table.brokenNone new kept

--| A row a `change` saved keeps the rule of that name.
theorem Sql.Table.changeKeepsCheck ∀ [state after: db] (table: Sql.Table db row) (name: Text) (new: row)
    (saved: (table.change new).apply state = Ok after):
    table.KeepsCheck name new :=
  table.keepsNamed name new (Sql.Table.changeKeepsAll new saved)

--| After a saved `insert` every row keeps the rules, if every row did before.
theorem Sql.Table.insertChecked ∀ [table: Sql.Table db row] [state after: db] (new: row) (checked: table.Checked state)
    (saved: (table.insert new).apply state = Ok after):
    table.Checked after :=
  let rows: table.rows after = [new, ..table.rows state] :=
    rewrite (table.insertSaved state after new saved).left then table.stored state _
  r member =>
    rewrite rows at member then
      match member with
        | Inl isNew => rewrite <- isNew then Sql.Table.insertKeepsAll new saved
        | Inr old => checked r old

--| After a saved `add` every row keeps the rules, if every row did before,
--| whatever number the database made.
theorem Sql.Table.addChecked ∀ [table: Sql.Table db row] [state after: db] [make: Nat → row] [key: Nat]
    (checked: table.Checked state) (saved: (table.add make).Allows state (Ok (key, after))):
    table.Checked after :=
  match made: table.made with
    | Some column =>
      let mine: Sql.Made db row := { table, column }
      r member =>
        rewrite mine.insertRows make state after key saved at member then
          match member with
            | Inl isNew => rewrite <- isNew then mine.insertKeepsAll make state after key saved
            | Inr old => checked r old
    | None => cases

--| After a saved `setThat` every row keeps the rules, if every row did before.
theorem Sql.Table.setThatChecked ∀ [table: Sql.Table db row] [state after: db] [changes: List (Sql.Change row)]
    (condition: Sql.Condition row) (checked: table.Checked state)
    (saved: (table.setThat changes condition).apply state = Ok after):
    table.Checked after :=
  let change := (r: row) => if condition.holds r then Sql.Change.all changes r else r
  let rows: table.rows after = (table.rows state).map change :=
    rewrite (table.setSaved state after changes condition saved).left then table.stored state _
  r member =>
    match List.memMapElim change r (table.rows state) (rewrite <- rows then member) with
      | Witness old (Both inRows was) =>
        rewrite <- was then
          (match passes: condition.holds old with
            | True => Sql.Table.setKeepsAll condition saved old inRows passes
            | False => checked old inRows)

--| After a saved `set` every row keeps the rules, if every row did before.
theorem Sql.Table.setChecked ∀ [table: Sql.Table db row] [state after: db] [changes: List (Sql.Change row)]
    (of: FieldOf row a) (check: Sql.Test a) (checked: table.Checked state)
    (saved: (table.set changes of check).apply state = Ok after):
    table.Checked after :=
  Sql.Table.setThatChecked (check.on of) checked saved

--| After a saved `change` every row keeps the rules, if every row did before.
theorem Sql.Table.changeChecked ∀ [table: Sql.Table db row] [state after: db] (new: row) (checked: table.Checked state)
    (saved: (table.change new).apply state = Ok after):
    table.Checked after :=
  let swap := (r: row) => if table.key.clash r new then new else r
  let rows: table.rows after = (table.rows state).map swap :=
    rewrite (table.changeSaved state after new saved).left then table.stored state _
  r member =>
    match List.memMapElim swap r (table.rows state) (rewrite <- rows then member) with
      | Witness old (Both inRows was) =>
        rewrite <- was then
          (match hit: table.key.clash old new with
            | True => Sql.Table.changeKeepsAll new saved
            | False => checked old inRows)

--| After a saved `deleteThat` every row keeps the rules, if every row did
--| before.
theorem Sql.Table.deleteThatChecked ∀ [table: Sql.Table db row] [state after: db]
    (condition: Sql.Condition row) (checked: table.Checked state)
    (saved: (table.deleteThat condition).apply state = Ok after):
    table.Checked after :=
  r member => checked r ((table.deleteRow state after condition saved r).forward member).left

--| After a saved `delete` every row keeps the rules, if every row did before.
theorem Sql.Table.deleteChecked ∀ [table: Sql.Table db row] [state after: db] (of: FieldOf row a)
    (check: Sql.Test a) (checked: table.Checked state)
    (saved: (table.delete of check).apply state = Ok after):
    table.Checked after :=
  Sql.Table.deleteThatChecked (check.on of) checked saved

--| After a saved `setExisting` every row keeps the rules, if every row did
--| before.
theorem Sql.Table.setExistingChecked ∀ [table: Sql.Table db row] [state after: db] [changes: List (Sql.Change row)]
    (of: FieldOf row a) (check: Sql.Test a) (checked: table.Checked state)
    (saved: (table.setExisting changes of check).apply state = Ok after):
    table.Checked after :=
  Sql.Table.setThatChecked
    (check.on of)
    checked
    (table.findingSaved (check.on of).holds (table.setThat changes (check.on of)) state after saved).left

--| After a saved `changeExisting` every row keeps the rules, if every row did
--| before.
theorem Sql.Table.changeExistingChecked ∀ [table: Sql.Table db row] [state after: db]
    (new: row) (checked: table.Checked state)
    (saved: (table.changeExisting new).apply state = Ok after):
    table.Checked after :=
  Sql.Table.changeChecked new checked (table.findingSaved _ (table.change new) state after saved).left

--| After a saved `deleteExisting` every row keeps the rules, if every row did
--| before.
theorem Sql.Table.deleteExistingChecked ∀ [table: Sql.Table db row] [state after: db] (of: FieldOf row a)
    (check: Sql.Test a) (checked: table.Checked state)
    (saved: (table.deleteExisting of check).apply state = Ok after):
    table.Checked after :=
  Sql.Table.deleteThatChecked
    (check.on of)
    checked
    (table.findingSaved (check.on of).holds (table.deleteThat (check.on of)) state after saved).left

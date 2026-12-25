-- A table's keys as a fact of a rule: a database never holds two rows with
-- one key, and the model's writes don't either.
namespace Sql

--| No two rows of the table share its key, or a value of one of its unique
--| columns: what the database promises of the table by itself. Written in a
--| rule on the model, beside what the rule is about,
--|
--|     type Promise (building: Building): Prop = {
--|       keyed: Bookings.table.Keyed building,
--|       apart: …
--|     }
--|
--| it lets the rule's proofs say that two bookings with one number are one
--| booking ([`Sql.Table.sameRow`]), and it costs a word at each write:
--| `Sql.Table.setKeyed (.id) (Sql.is id) done` for a write of the table that is
--| a `set` of the rows with that number, and the fact as it was for a write of
--| another table, which leaves these rows alone. Of two writes in one
--| ([`Sql.Write.then`]), [`Sql.Write.thenSaved`] says what each did.
--|
--| It is true after every write of the library's that is saved, whatever was
--| true before: `add`, `insert`, `set`, `change`, `delete` and the `Existing`
--| ones judge the rows they would leave and refuse with `Taken` when two
--| share a key. So it holds whatever number the database makes for a row: on
--| the model any that no row has ([`Sql.Way`]), and PostgreSQL refuses an add
--| that comes to a number some row has. What is left to whoever uses a theorem
--| with it is the state before the first request. A real database's is so when
--| the table has the key and the unique constraints the model says, which
--| `Sql.verify` looks at. A write put together by hand, not with these,
--| promises nothing here.
def Sql.Table.Keyed (table: Sql.Table db row) (state: db): Prop := table.sound state = True

--| Of rows that don't share the key, two that do are one row.
theorem Sql.Unique.sameRow ∀ (unique: Sql.Unique row) (rows: List row)
    (kept: unique.kept rows = True) (a b: row)
    (inA: a ∈ rows)
    (inB: b ∈ rows)
    (clash: unique.clash a b = True):
    a = b :=
  match rows with
    | [head, ..rest] =>
      match noClash: rest.any (unique.clash head), keptRest: unique.kept rest with
        | False, True =>
          let apart: ∀ (other ∈ rest) => unique.clash head other = False :=
            (List.anyReadsFalse rest (unique.clash head)).forward noClash
          match inA, inB with
            | Inl isA, Inl isB => rewrite <- isA, <- isB
            | Inl isA, Inr laterB => Void.impossible (Bool.falseNotTrue (rewrite <- apart b laterB, isA then clash))
            | Inr laterA, Inl isB =>
              Void.impossible (Bool.falseNotTrue (rewrite <- apart a laterA, isB then unique.clashFlip a b clash))
            | Inr laterA, Inr laterB => unique.sameRow rest keptRest a b laterA laterB clash

--| Two rows of the table with one value in its key's column are the same row.
--| `isKey` and `present`, that the column is the table's key and holds no
--| null, are `byComputing` for a table written out.
theorem Sql.Table.sameRow ∀ [auto stored: Sql.Stored k] [state: db] [a b: row] (table: Sql.Table db row)
    (of: FieldOf row k) (keyed: table.Keyed state)
    (inA: a ∈ table.rows state)
    (inB: b ∈ table.rows state)
    (same: of.get a = of.get b)
    (isKey: table.key = Sql.unique of)
    (present: ((Sql.unique of).values a).any .isNull = False):
    a = b :=
  let kept: (Sql.unique of).kept (table.rows state) = True := match key: table.key.kept (table.rows state) with
    | True => rewrite <- isKey then key
  let sameValues: (Sql.unique of).values a = (Sql.unique of).values b := Eq.cong (x => [stored.write x]) same
  (Sql.unique of).sameRow (table.rows state) kept a b inA inB ((Sql.unique of).clashOfSame a b present sameValues)

--| Two rows of the table with the same values in two columns that are unique
--| together ([`Sql.Table.withUniqueAll`]) are the same row:
--|
--|     Stocks.table.sameRowAll (.item, .room) keyed inA inB sameItem sameRoom (Inl byComputing) byComputing
--|
--| `isUnique`, that the table has the constraint, is `Inl byComputing` for its
--| first one and `Inr (Inl byComputing)` for its second. `present`, that `a` has
--| no null in the two, is `byComputing` for columns that are never null.
theorem Sql.Table.sameRowAll ∀ [auto first: Sql.Stored k] [auto second: Sql.Stored l] [state: db] [a b: row]
    (table: Sql.Table db row) (of: (FieldOf row k, FieldOf row l)) (keyed: table.Keyed state)
    (inA: a ∈ table.rows state)
    (inB: b ∈ table.rows state)
    (sameFirst: of.fst.get a = of.fst.get b)
    (sameSecond: of.snd.get a = of.snd.get b)
    (isUnique: Sql.uniqueAll of ∈ table.unique)
    (present: ((Sql.uniqueAll of).values a).any .isNull = False):
    a = b :=
  let kept: (Sql.uniqueAll of).kept (table.rows state) = True :=
    List.allMember (.kept (table.rows state)) table.uniques keyed (Sql.uniqueAll of) (Inr isUnique)
  let sameValues: (Sql.uniqueAll of).values a = (Sql.uniqueAll of).values b := rewrite sameFirst, sameSecond
  (Sql.uniqueAll of).sameRow (table.rows state) kept a b inA inB ((Sql.uniqueAll of).clashOfSame a b present sameValues)

--| After a saved `add` the table is [`Sql.Table.Keyed`], whatever number the
--| database made.
theorem Sql.Table.addKeyed ∀ [table: Sql.Table db row] [state after: db] [make: Nat → row]
    [key: Nat] (saved: (table.add make).Allows state (Ok (key, after))):
    table.Keyed after :=
  match made: table.made with
    | Some column => ({ table, column }: Sql.Made db row).insertSaved make state after key saved |> .right |> .right
    | None => cases

--| After a saved `insert` the table is [`Sql.Table.Keyed`].
theorem Sql.Table.insertKeyed ∀ [table: Sql.Table db row] [state after: db] (new: row)
    (saved: (table.insert new).apply state = Ok after):
    table.Keyed after :=
  (table.insertSaved state after new saved).right

--| After a saved `set` the table is [`Sql.Table.Keyed`].
theorem Sql.Table.setKeyed ∀ [table: Sql.Table db row] [state after: db] [changes: List (Sql.Change row)]
    (of: FieldOf row a) (check: Sql.Test a)
    (saved: (table.set changes of check).apply state = Ok after):
    table.Keyed after :=
  (table.setSaved state after changes (check.on of) saved).right

--| After a saved `change` the table is [`Sql.Table.Keyed`].
theorem Sql.Table.changeKeyed ∀ [table: Sql.Table db row] [state after: db] (new: row)
    (saved: (table.change new).apply state = Ok after):
    table.Keyed after :=
  (table.changeSaved state after new saved).right

--| After a saved `delete` the table is [`Sql.Table.Keyed`].
theorem Sql.Table.deleteKeyed ∀ [table: Sql.Table db row] [state after: db] (of: FieldOf row a) (check: Sql.Test a)
    (saved: (table.delete of check).apply state = Ok after):
    table.Keyed after :=
  (table.deleteSaved state after (check.on of) saved).right

--| After a saved `setExisting` the table is [`Sql.Table.Keyed`].
theorem Sql.Table.setExistingKeyed ∀ [table: Sql.Table db row] [state after: db] [changes: List (Sql.Change row)]
    (of: FieldOf row a) (check: Sql.Test a)
    (saved: (table.setExisting changes of check).apply state = Ok after):
    table.Keyed after :=
  (table.setSaved state after changes
    (check.on of)
    (table.findingSaved (check.on of).holds (table.setThat changes (check.on of)) state after saved).left).right

--| After a saved `changeExisting` the table is [`Sql.Table.Keyed`].
theorem Sql.Table.changeExistingKeyed ∀ [table: Sql.Table db row] [state after: db] (new: row)
    (saved: (table.changeExisting new).apply state = Ok after):
    table.Keyed after :=
  (table.changeSaved state after new (table.findingSaved _ (table.change new) state after saved).left).right

--| After a saved `deleteExisting` the table is [`Sql.Table.Keyed`].
theorem Sql.Table.deleteExistingKeyed ∀ [table: Sql.Table db row] [state after: db]
    (of: FieldOf row a) (check: Sql.Test a)
    (saved: (table.deleteExisting of check).apply state = Ok after):
    table.Keyed after :=
  (table.deleteSaved state after
    (check.on of)
    (table.findingSaved (check.on of).holds (table.deleteThat (check.on of)) state after saved).left).right

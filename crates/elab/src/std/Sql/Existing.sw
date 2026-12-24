import Sql.Clash (NoSuchRow)

-- Writes that must find a row. A plain `set`, `change` or `delete` that
-- matches no row is saved, as in SQL, having changed nothing; these are
-- refused then, with `NoSuchRow`. The theorems are in Sql/ExistingLaws.sw.
-- SW-8139; docs/proposals/sql-library.md, "A write that must find a row".

--| `write`, an update or a delete of `table`'s rows that `finds` is true
--| of, refused with `NoSuchRow` when there is none. The statements sent
--| are `write`'s own, the last of them read for the count of rows it
--| changed ([`Sql.Step`]'s `noChange`). A refusal of `write`'s that is
--| known before anything is sent comes first.
--|
--| It is what [`Sql.Table.deleteExisting`] and its likes are made of, and
--| what their laws are about. `write` must change every row `finds` is
--| true of and no other: nothing checks that here.
def Sql.Table.finding (table: Sql.Table db row) (finds: row → Bool) (write: Sql.Write db): Sql.Write db := {
  steps = match write.steps.reverse with
    | [] => []
    | [last, ..earlier] => earlier.reverse ++ [{ last | noChange = Some (NoSuchRow table.name) }],
  apply = state =>
    match write.refused with
      | Some clash => Err clash
      | None => if (table.rows state).any finds then write.apply state else Err (NoSuchRow table.name),
  does = write.does,
  saves = state after =>
    match write.refused with
      | Some _ => cases
      | None =>
        match (table.rows state).any finds with
          | True => write.saves state after
          | False => cases,
  refused = write.refused
}

--| [`Sql.Table.deleteThat`], refused with `NoSuchRow` when the condition
--| is true of no row.
def Sql.Table.deleteExistingThat (table: Sql.Table db row) (condition: Sql.Condition row): Sql.Write db :=
  table.finding condition.holds (table.deleteThat condition)

--| [`Sql.Table.setThat`], refused with `NoSuchRow` when the condition is
--| true of no row.
def Sql.Table.setExistingThat (table: Sql.Table db row) (changes: List (Sql.Change row)) (condition: Sql.Condition row):
    Sql.Write db :=
  table.finding condition.holds (table.setThat changes condition)

--| Remove the rows whose field passes the test, of which there must be
--| one or more: with none the write is refused with `NoSuchRow`, where
--| [`Sql.Table.delete`] is saved having done nothing. So a handler can
--| answer 404 without reading first:
--|
--|   import Std (Fail, Result, Sql)
--|   import Std.Sql.Clash (NoSuchRow)
--|
--|   type Runner = { id: Nat, name: Text }
--|   type Race = { runners: List Runner }
--|
--|   def Runners.table: Sql.Table Race Runner :=
--|     Sql.table "runners"
--|       (.runners)
--|       (Sql.Shape.of ((id: Nat) (name: Text) => { id, name }) |> .with (.id) |> .with (.name))
--|       (whole := runner => byComputing)
--|       (key := (.id))
--|
--|   def removed (id: Nat): {Sql Race, Fail} Nat :=
--|     match (Runners.table.deleteExisting (.id) (Sql.is id)).save with
--|       | Ok _ => 204
--|       | Err (NoSuchRow _) => 404
--|       | Err _ => 409
--|
--| In a write of several steps ([`Sql.Write.then`]) the refusal is the
--| whole write's: the steps before it are taken back and those after it
--| are not sent.
def Sql.Table.deleteExisting (table: Sql.Table db row) (of: FieldOf row a) (check: Sql.Test a): Sql.Write db :=
  table.deleteExistingThat (check.on of)

--| Change the rows whose field passes the test, of which there must be
--| one or more: with none the write is refused with `NoSuchRow`, where
--| [`Sql.Table.set`] is saved having done nothing. A row counts when the
--| test is true of it, also when it held the new values already.
-- PostgreSQL counts so too: "the number of rows updated, including matched
-- rows whose values did not change" (postgresql.org/docs/current/sql-update.html,
-- "Outputs").
def Sql.Table.setExisting (table: Sql.Table db row) (changes: List (Sql.Change row))
    (of: FieldOf row a) (check: Sql.Test a):
    Sql.Write db :=
  table.setExistingThat changes (check.on of)

--| Replace the row that has `new`'s key by `new`, or refuse with
--| `NoSuchRow` when no row has that key, where [`Sql.Table.change`] is
--| saved having done nothing.
def Sql.Table.changeExisting (table: Sql.Table db row) (new: row): Sql.Write db :=
  table.finding (r => table.key.clash r new) (table.change new)

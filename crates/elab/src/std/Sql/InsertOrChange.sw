import Sql.Clash (Taken)
import Sql.Piece (Raw, Hole)

-- The write that adds a row or, when a row has its key, takes that one's
-- place. The theorems are in Sql/InsertOrChangeLaws.sw. SW-8716;
-- docs/proposals/sql-library.md, "A row put in, new or not".

--| Whether `r` is another row than the one `new` would take the place of:
--| whether it doesn't have `new`'s key.
def Sql.Table.isOther (table: Sql.Table db row) (new r: row): Bool := !(table.key.clash r new)

--| Rows with `new` put among them: it, and every row that doesn't have its
--| key, as it was.
def Sql.Table.putIn (table: Sql.Table db row) (rows: List row) (new: row): List row :=
  [new, ..rows.filter (table.isOther new)]

--| Add the row, or put it in the place of the one that has its key (an
--| *upsert*): what a sync with somebody else's list writes for each item, whether it met the
--| item before or not.
--|
--|   import Std (List, Sql, Text)
--|
--|   @[sql]
--|   type Refund = { id: Text, status: Text }
--|
--|   type Desk = { refunds: List Refund }
--|
--|   def Refunds.table: Sql.Table Desk Refund := Sql.table .refunds (key := .id)
--|
--|   test "one row for each id, the last one written" :=
--|     let write := (status: Text) => Refunds.table.insertOrChange { id = "re_1", status }
--|     (write "pending").then (write "paid") |> .apply { refunds = [] }
--|       == Ok { refunds = [{ id = "re_1", status = "paid" }] }
--|
--| It is one statement, `insert … on conflict (key) do update`, so it needs
--| no transaction and no read before it to be right, and rows of other tables
--| may refer to the row all the while: it is never away, as it would be
--| between a `delete` and an `insert`.
--|
--| **Which key.** The table's own ([`Sql.table`]'s `key`), of one column or
--| more. A clash on another unique column, with a row that has another key, is
--| `Taken` as for an insert, and that row is left alone. In a table with such
--| columns the clash is asked for first, as [`Sql.Table.change`] does. A row
--| whose key holds a null has the key of none and is always added.
--|
--| **Refused before sending** (`refused`) as an `insert` is: a value the
--| database can't hold (`CantHold`), a rule of the table's (`CheckFails`), and
--| any row of a table that has a column the database numbers (`IsMade`), for a
--| row already has its number when it is written here. Use `add` for a new one
--| and `change` for an old one.
--|
--| **Every column of the row is written**, so a default of the database's is
--| never used for one. A column that the database has and the row doesn't
--| keeps its value when the row was there, and gets its default when it is
--| new.
--|
--| **It doesn't say whether the row was there.** Read it first, in the same
--| [`Sql.transaction`], where that matters.
def Sql.Table.insertOrChange (table: Sql.Table db row) (new: row): Sql.Write db := {
  steps = match table.insertRefusal new with
    | Some _ => []
    | None =>
      let key := table.key.columns
      let others := table.columns.filter (field => field.name ∉ key)
      let place :=
        if others.isEmpty then "nothing"
        else
          "update set ${(others.map (field => "${Sql.name field.name} = excluded.${Sql.name field.name}")).joinWith ", "}"
      [
        if !table.unique.isEmpty => { statement = (table.blocking new).statement, atRows = Some (1, Taken table.name) },
        ..table.pointing (table.valuesOf new) None,
        ..table.pointedAt False ((table.valuesOf new).filter (value => value.fst ∉ key)) (table.key.shares new).pieces,
        Sql.Step.of
          ([
            Raw
              "insert into ${Sql.name table.name} (${(table.columns.map (field => Sql.name field.name)).joinWith ", "}) values ("
          ]
            ++ Sql.Piece.join (table.columns.map (field => [Hole (field.write new)])) ", "
            ++ [Raw ") on conflict (${(key.map Sql.name).joinWith ", "}) do ${place}"])
      ],
  apply = state =>
    match table.insertRefusal new with
      | Some clash => Err clash
      | None => table.settle state (table.putIn (table.rows state) new),
  does = state => table.put state (table.putIn (table.rows state) new),
  saves = state after =>
    match fit: table.insertRefusal new with
      | Some _ => cases
      | None => saved => table.settleIs state after _ saved,
  refused = table.insertRefusal new
}

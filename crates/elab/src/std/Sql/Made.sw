import Sql.Piece (Raw, Hole)
import Sql.Clash (Taken)

--| A table with a column whose numbers the database makes: in
--| PostgreSQL, `bigint generated always as identity`. A row is added
--| with [`Sql.Made.insert`], which gives everything but that number and
--| answers it.
--|
--| A plain `table.insert` of such a table is not for use: PostgreSQL
--| refuses a number given for a `generated always` column.
type Sql.Made (db: Type) (row: Type) = {
  table: Sql.Table db row,
  column: Sql.Column row Nat
}

--| The table, with `column` declared as made by the database:
--| `Parcels.table.makes Parcels.id`.
def Sql.Table.makes (table: Sql.Table db row) (column: Sql.Column row Nat): Sql.Made db row := { table, column }

--| Whether no row has the number in the made column.
def Sql.Made.fresh (made: Sql.Made db row) (state: db) (key: Nat): Bool :=
  !((made.table.rows state).any (r => made.column.get r == key))

--| A number above every row's, so one no row has. It is the model's
--| choice when run, and nobody's promise.
def Sql.Made.above (made: Sql.Made db row) (state: db): Nat := (made.table.rows state).sumBy made.column.get + 1

--| An insert whose row gets a number the database makes, and perhaps
--| more writes that use the number, saved together or not at all.
--|
--| Its meaning is not one new state but every outcome a database may
--| give ([`Sql.Add.Allows`]): the number is one no row has (`fresh`), and
--| nothing more is promised of it. PostgreSQL's numbers have gaps (a
--| refused or rolled-back insert uses one up) and needn't rise in the
--| order transactions commit. `apply` is the write once the number is
--| known.
--|
--| `refused` is a refusal known before anything is sent (a value a
--| database can't hold), and then there are no steps. `steps` is the
--| insert, which returns the number, or no row when it
--| clashed; `read` reads the row it returns; `rest` is what is sent
--| after it, given the number. `unfit` is a refusal known once the
--| number is, before `rest` is sent (a later write with a value a
--| database can't hold): whoever runs the add asks it when the number
--| has been read, and on a clash sends no more and rolls back, so the
--| insert is not saved either. `above` is a number above every row's,
--| with `aboveFresh` its law, for the model to choose from when run.
type Sql.Add (db: Type) = {
  refused: Option Sql.Clash,
  steps: List Sql.Step,
  read: List Sql.Cell → Result Nat Sql.Unread,
  rest: Nat → List Sql.Step,
  fresh: db → Nat → Bool,
  apply: Nat → db → Result db Sql.Clash,
  above: db → Nat,
  aboveFresh: ∀ (state: db) (gap: Nat) => fresh state (above state + gap) = True,
  unfit: Nat → Option Sql.Clash := _ => None
}

--| What a database may answer an [`Sql.Add`] in `state`: saved, with a
--| number no row had and the state the write leaves with it; or refused,
--| for a cause the write has with some number no row had.
def Sql.Add.Allows (add: Sql.Add db) (state: db): (outcome: Result (Nat, db) Sql.Clash) → Prop
  | Ok saved => add.fresh state saved.fst = True ∧ add.apply saved.fst state = Ok saved.snd
  | Err clash => ∃ (key: Nat) => add.fresh state key = True ∧ add.apply key state = Err clash

--| One allowed outcome, for tests and for a model that is run: the
--| number is `gap` more than one above every row's. Run a test with two
--| gaps: one that passes with only one of them leans on a number no
--| database promises.
def Sql.Add.run (add: Sql.Add db) (gap: Nat) (state: db): Result (Nat, db) Sql.Clash :=
  (add.apply (add.above state + gap) state).map (after => (add.above state + gap, after))

--| The add, then a write that uses the new number, in one transaction:
--| `Parcels.made.insert draft |> .then (parcel => Statuses.table.insert
--| { parcel, kind = "booked" })`.
def Sql.Add.then (add: Sql.Add db) (next: Nat → Sql.Write db): Sql.Add db := { add |
  rest = key => add.rest key ++ (next key).steps,
  apply = key state => (add.apply key state).flatMap (next key).apply,
  unfit = key =>
    match add.unfit key with
      | Some clash => Some clash
      | None => (next key).refused
}

--| The row as it is saved: `make`'s, with the made number in its column.
--| `make` is given a number only so that a whole row can be written;
--| nothing else of the row may lean on it, and nothing else does: the
--| other columns are those of `make 0`.
def Sql.Made.row (made: Sql.Made db row) (make: Nat → row) (key: Nat): row := made.column.put (make 0) key

--| The columns an insert gives: all but the made one.
def Sql.Made.given (made: Sql.Made db row): List (Sql.Field row) :=
  made.table.columns.filter (.name != made.column.name)

--| Add a row whose number the database makes: `make` gives everything
--| else, as a row for any number (`id => { id, tracking, owner }`). What
--| is sent is `insert` of the other columns, `on conflict do nothing
--| returning` the made column: a row back is the new number, and no row
--| means `Taken` (another unique column's value is in use), with the
--| table as it was.
def Sql.Made.insert (made: Sql.Made db row) (make: Nat → row): Sql.Add db := {
  refused = made.table.unfit (make 0),
  steps = match made.table.unfit (make 0) with
    | Some _ => []
    | None => [
      {
        statement = Sql.Statement.of
          ([
            Raw
              "insert into ${Sql.name made.table.name} (${(made.given.map (field => Sql.name field.name)).joinWith ", "}) values ("
          ]
            ++ Sql.Piece.join (made.given.map (field => [Hole (field.write (make 0))])) ", "
            ++ [Raw ") on conflict do nothing returning ${Sql.name made.column.name}"]),
        noRow = Some (Taken made.table.name)
      }
    ],
  read = Sql.Stored.only made.table.name made.column.name,
  rest = key => [],
  fresh = made.fresh,
  apply = key => (made.table.insert (made.row make key)).apply,
  above = made.above,
  aboveFresh = state gap =>
    let key := made.above state + gap
    Eq.cong Bool.not
      ((List.anyReadsFalse (made.table.rows state) (r => made.column.get r == key)).backward (r member =>
        let below := List.memLeSumBy made.column.get (made.table.rows state) r member
        match same: made.column.get r == key with
          | False => byComputing
          | True =>
            let is: made.column.get r = (made.table.rows state).sumBy made.column.get + 1 + gap := DecEq.sound same
            Void.impossible (arithmetic)))
}

test "Sql: an add sends every column but the made one, and returns it" :=
  let add := (Sql.Example.table.makes Sql.Example.a).insert (a => (a, Some 5))
  add.steps.map (.statement)
    == [
      {
        text = "insert into \"pairs\" (\"b\") values ($1) on conflict do nothing returning \"a\"",
        values = [Sql.Value.Whole 5]
      }
    ]

test "Sql: run on the model, an add's number is one no row has, whichever gap" :=
  let add := (Sql.Example.table.makes Sql.Example.a).insert (a => (a, Some 5))
  add.run 0 [(1, None), (3, None)] == Ok (5, [(5, Some 5), (1, None), (3, None)])
    ∧ add.run 1 [(1, None), (3, None)] == Ok (6, [(6, Some 5), (1, None), (3, None)])

test "Sql: an add then a write that uses the number; refused together" :=
  let made := Sql.Example.table.makes Sql.Example.a
  let both := made.insert (a => (a, None)) |> .then (a => Sql.Example.table.insert (a + 1, Some a))
  let clash := made.insert (a => (a, None)) |> .then (a => Sql.Example.table.insert (1, Some a))
  both.run 0 [(1, None)] == Ok (2, [(3, Some 2), (2, None), (1, None)])
    ∧ clash.run 0 [(1, None)] == Err (Taken "pairs")
    ∧ (both.rest 2).length == 1

test "Sql: an add whose later write can't be held says so once the number is known" :=
  let made := Sql.Example.table.makes Sql.Example.a
  let add := made.insert (a => (a, None)) |> .then (a => Sql.Example.table.insert (a + 1, Some 9223372036854775808))
  add.refused == None
    ∧ add.unfit 2 == Some (Sql.Clash.CantHold "pairs" "b")
    ∧ (add.rest 2).isEmpty
    ∧ add.run 0 [(1, None)] == Err (Sql.Clash.CantHold "pairs" "b")
    ∧ (made.insert (a => (a, None))).unfit 2 == None

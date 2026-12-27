import Sql.Piece (Raw, Hole)
import Sql.Clash (Taken, NotMade)
import Sql.Wrong (NoColumn)

--| A table with the column whose numbers the database makes: in
--| PostgreSQL, `bigint generated always as identity`. A row is added
--| with [`Sql.Made.insert`], which gives everything but that number and
--| answers it.
--|
--| The table says so itself (`made = Some (Sql.column (.id))`), and a plain
--| `table.insert` of it is refused before sending: PostgreSQL
--| refuses a number given for a `generated always` column. An author
--| writes `table.add`; this pairing is what the laws are about.
type Sql.Made (db: Type) (row: Type) = {
  table: Sql.Table db row,
  column: Sql.Column row Nat
}

--| The table with its made column, which the table must declare too:
--| `Parcels.table.makes (.id)`.
def Sql.Table.makes (table: Sql.Table db row) (of: FieldOf row Nat): Sql.Made db row :=
  { table, column = Sql.column of }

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
--| `before` is sent first (the writes joined on in front,
--| [`Sql.Write.thenAdd`]). `refused` is a refusal known before anything is sent (a value a
--| database can't hold), and then there are no steps. `steps` is the
--| insert, which returns the number, or no row when it
--| clashed; `read` reads the row it returns; `rest` is what is sent
--| after it, given the number. `unfit` is a refusal known once the
--| number is, before `rest` is sent (a later write with a value a
--| database can't hold): whoever runs the add asks it when the number
--| has been read, and on a clash sends no more and rolls back, so the
--| insert is not saved either. `above` is a number above every row's,
--| with `aboveFresh` its law, for the model to choose from when run.
--| `does` is the model a saved add leaves, given the number, with
--| `saves` its law ([`Sql.Add.savedIs`]).
--|
--| `judges` and `restJudges` are what the program makes of the `judged` steps
--| of `before` and `steps`, and of `rest`, as a [`Sql.Write`]'s `judges` are.
--|
--| As for a [`Sql.Write`], nothing checks that `apply` and `fresh` say
--| what the steps do: of an add made by hand that is the author's word.
@[audit.byWord]
type Sql.Add (db: Type) = {
  refused: Option Sql.Clash,
  before: List Sql.Step := [],
  steps: List Sql.Step,
  read: List Sql.Cell → Result Nat Sql.Unread,
  rest: Nat → List Sql.Step,
  fresh: db → Nat → Bool,
  apply: Nat → db → Result db Sql.Clash,
  above: db → Nat,
  aboveFresh: ∀ (state: db) (gap: Nat) => fresh state (above state + gap) = True,
  does: Nat → db → db,
  saves: ∀ (key: Nat) (state after: db) => apply key state = Ok after → after = does key state,
  unfit: Nat → Option Sql.Clash := _ => None,
  judges: List Sql.Judge := [],
  restJudges: Nat → List Sql.Judge := _ => []
}

--| What a database may answer an [`Sql.Add`] in `state`: saved, with a
--| number no row had and the state the write leaves with it; or refused,
--| for a cause the write has with some number no row had.
--|
--| One thing PostgreSQL does is not among these. It counts, and doesn't
--| look at the rows: if somebody put a row in with a number written by hand
--| (`overriding system value`), an add that comes to that number is refused
--| as `Taken`.
def Sql.Add.Allows (add: Sql.Add db) (state: db): (outcome: Result (Nat, db) Sql.Clash) → Prop
  | Ok saved => add.fresh state saved.fst = True ∧ add.apply saved.fst state = Ok saved.snd
  | Err clash => ∃ (key: Nat) => add.fresh state key = True ∧ add.apply key state = Err clash

--| What the add comes to in `state` if the number made is `key`.
def Sql.Add.numbered (add: Sql.Add db) (key: Nat) (state: db): Result (Nat, db) Sql.Clash :=
  (add.apply key state).map (after => (key, after))

--| One allowed outcome, for tests: the number is `gap` more than one above
--| every row's. Run a test with two gaps: one that passes with only one of
--| them leans on a number no database promises.
def Sql.Add.run (add: Sql.Add db) (gap: Nat) (state: db): Result (Nat, db) Sql.Clash :=
  add.numbered (add.above state + gap) state

--| The add, then a write that uses the new number, in one transaction:
--| `Parcels.made.insert draft |> .then (parcel => Statuses.table.insert
--| { parcel, kind = "booked" })`.
def Sql.Add.then (add: Sql.Add db) (next: Nat → Sql.Write db): Sql.Add db := { add |
  rest = key => add.rest key ++ (next key).steps,
  apply = key state => (add.apply key state).flatMap (next key).apply,
  does = key state => (next key).does (add.does key state),
  saves = key state after saved =>
    match did: add.apply key state with
      | Ok middle => rewrite <- add.saves key state middle did then (next key).saves middle after saved,
  unfit = key =>
    match add.unfit key with
      | Some clash => Some clash
      | None => (next key).refused,
  restJudges = key => add.restJudges key ++ (next key).judges
}

--| Whether no row has the number once the write is done; true of every
--| number when the write is refused, since nothing is then added.
def Sql.Write.freshAfter (write: Sql.Write db) (add: Sql.Add db) (state: db) (key: Nat): Bool :=
  match write.apply state with
    | Ok middle => add.fresh middle key
    | Err _ => True

--| A number above every row's once the write is done.
def Sql.Write.aboveAfter (write: Sql.Write db) (add: Sql.Add db) (state: db): Nat := match write.apply state with
  | Ok middle => add.above middle
  | Err _ => 0

--| A write, then an add, in one transaction: the write's steps are sent
--| before the add's, and the new number is one no row has once the
--| write is done. `Statuses.table.deleteThat old |> .thenAdd
--| (Parcels.table.add make)`. When either is refused before sending, so are
--| both and nothing is sent, and the model answers that clash too, whatever
--| the write would have met in the database, as with [`Sql.Write.then`].
def Sql.Write.thenAdd (write: Sql.Write db) (add: Sql.Add db): Sql.Add db :=
  let refused := match write.refused with
    | Some clash => Some clash
    | None => add.refused
  { add |
    refused,
    before = if refused.isSome then [] else write.steps ++ add.before,
    judges = if refused.isSome then [] else write.judges ++ add.judges,
    fresh = write.freshAfter add,
    apply = key state =>
      match refused with
        | Some clash => Err clash
        | None => (write.apply state).flatMap (add.apply key),
    does = key state => add.does key (write.does state),
    saves = key state after saved =>
      match one: write.refused with
        | None =>
          match other: add.refused with
            | None =>
              match did: write.apply state with
                | Ok middle => rewrite <- write.saves state middle did then add.saves key middle after saved,
    above = write.aboveAfter add,
    aboveFresh = state gap =>
      match did: write.apply state with
        | Ok middle => add.aboveFresh middle gap
        | Err _ => byComputing
  }

--| The row as it is saved: `make`'s, with the made number in its column.
--| `make` is given a number only so that a whole row can be written;
--| nothing else of the row may lean on it, and nothing else does: the
--| other columns are those of `make 0`.
def Sql.Made.row (made: Sql.Made db row) (make: Nat → row) (key: Nat): row := made.column.put (make 0) key

--| The columns an insert gives: all but the made one.
def Sql.Made.given (made: Sql.Made db row): List (Sql.Field row) :=
  made.table.columns.filter (.name != made.column.name)

--| The first rule of the table's that the new row breaks both with 1 as its
--| number and with the greatest a `bigint` holds, as the refusal. A rule that
--| doesn't read the number answers the same for both, so this is its answer; one
--| that does (`id > 0`, `parent != id`) is judged when the number is known. One
--| that may hold between the two and at neither says that it reads the number
--| (`readsNumber`), and is not asked here.
def Sql.Made.broken (made: Sql.Made db row) (make: Nat → row): Option Sql.Clash := made.table.failing (check =>
  !check.readsNumber && !(check.holds (made.row make 1)) && !(check.holds (made.row make 9223372036854775807)))

--| Why an add is refused before sending: the table doesn't declare the
--| column as made (`NotMade`), so the database would not number the row;
--| or the row breaks a rule of the table's whichever number it is given
--| ([`Sql.Made.broken`]); or `new`, the row with some number, holds a value a
--| database can't.
def Sql.Made.refusal (made: Sql.Made db row) (make: Nat → row) (new: row): Option Sql.Clash :=
  if made.table.isMade made.column.name then
    match made.broken make with
      | Some clash => Some clash
      | None => made.table.unfit new
  else Some (NotMade made.table.name)

--| What an add does to the model once the number is `key`: the new row
--| among the table's, or the refusal. A rule of the table's that the row
--| breaks with this number and not with every one is found only when the row
--| is in, so another clash is said before it.
def Sql.Made.inserted (made: Sql.Made db row) (make: Nat → row) (key: Nat) (state: db): Result db Sql.Clash :=
  match made.refusal make (made.row make key) with
    | Some clash => Err clash
    | None =>
      match made.table.broken (made.row make key) with
        | None => made.table.settle state [made.row make key, ..made.table.rows state]
        | Some clash =>
          match made.table.settle state [made.row make key, ..made.table.rows state] with
            | Err other => Err other
            | Ok _ => Err clash

--| An add that was saved left the model with the new row among the
--| table's, and nothing else changed.
theorem Sql.Made.insertedIs ∀ (made: Sql.Made db row) (make: Nat → row) (key: Nat) (state after: db)
    (saved: made.inserted make key state = Ok after):
    after = made.table.put state [made.row make key, ..made.table.rows state] :=
  match declared: made.table.isMade made.column.name with
    | True =>
      match ever: made.broken make with
        | None =>
          match fit: made.table.unheld (made.row make key) with
            | None =>
              match kept: made.table.broken (made.row make key) with
                | None => made.table.settleIs state after _ saved
                | Some clash =>
                  match settled: made.table.settle state [made.row make key, ..made.table.rows state] with
                    | Ok _ => cases

--| Add a row whose number the database makes: `make` gives everything
--| else, as a row for any number (`id => { id, tracking, owner }`). What
--| is sent is `insert` of the other columns, `on conflict do nothing
--| returning` the made column: a row back is the new number, and no row
--| means `Taken` (another unique column's value is in use), with the
--| table as it was. In a table that holds references, `Taken` and then
--| `Missing` are asked first ([`Sql.Table.insertGuards`]), so `steps`
--| ends with the insert.
def Sql.Made.insert (made: Sql.Made db row) (make: Nat → row): Sql.Add db := {
  refused = made.refusal make (make 0),
  steps = match made.refusal make (make 0) with
    | Some _ => []
    | None =>
      -- The made column has no value yet, so it is no part of what is asked before the insert.
      made.table.insertGuards made.table.unique
        (make 0)
        ((made.table.valuesOf (make 0)).filter (.fst != made.column.name))
        ++ [
          {
            statement = Sql.Statement.of
              ([
                Raw
                  "insert into ${Sql.name made.table.name} (${(made.given.map (field => Sql.name field.name)).joinWith ", "}) values ("
              ]
                ++ Sql.Piece.join (made.given.map (field => [Hole (field.write (make 0))])) ", "
                ++ [Raw ") on conflict do nothing returning ${Sql.name made.column.name}"]),
            noRow = Some (Taken made.table.name),
            unsure = Some (made.table.sharing (make 0) (Some made.column.name))
          }
        ],
  read = Sql.Stored.only made.table.name made.column.name,
  rest = key => [],
  unfit = key => made.table.broken (made.row make key),
  fresh = made.fresh,
  apply = made.inserted make,
  does = key state => made.table.put state [made.row make key, ..made.table.rows state],
  saves = made.insertedIs make,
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

--| An add that is always refused, with nothing sent.
def Sql.Add.never (clash: Sql.Clash): Sql.Add db := {
  refused = Some clash,
  steps = [],
  read = cells => Err { table = "", column = "", wrong = NoColumn },
  rest = key => [],
  fresh = state key => True,
  apply = key state => Err clash,
  does = key state => state,
  saves = key state after => cases,
  above = state => 0,
  aboveFresh = state gap => byComputing
}

--| Add a row to a table whose number the database makes
--| ([`Sql.Made.insert`]): `Parcels.table.add (id => { id, tracking,
--| owner })`. Refused with `NotMade`, nothing sent, when the table
--| declares no made column.
def Sql.Table.add (table: Sql.Table db row) (make: Nat → row): Sql.Add db := match table.made with
  | Some column => ({ table, column }: Sql.Made db row).insert make
  | None => Sql.Add.never (NotMade table.name)

--| For this library's tests: [`Sql.Example.table`] with `a` made by the
--| database.
def Sql.Example.numbered: Sql.Table (List Sql.Example.Pair) Sql.Example.Pair :=
  { Sql.Example.table | made = Some (Sql.column Sql.Example.a) }

test "Sql: an add sends every column but the made one, and returns it" :=
  let add := Sql.Example.numbered.add (a => { a, b = Some 5 })
  add.steps.map (.statement)
    == [
      {
        text = "insert into \"pairs\" (\"b\") values ($1) on conflict do nothing returning \"a\"",
        values = [Sql.Value.Whole 5]
      }
    ]

test "Sql: run on the model, an add's number is one no row has, whichever gap" :=
  let add := Sql.Example.numbered.add (a => { a, b = Some 5 })
  add.run 0 [{ a = 1, b = None }, { a = 3, b = None }]
    == Ok (5, [{ a = 5, b = Some 5 }, { a = 1, b = None }, { a = 3, b = None }])
    ∧ add.run 1 [{ a = 1, b = None }, { a = 3, b = None }]
      == Ok (6, [{ a = 6, b = Some 5 }, { a = 1, b = None }, { a = 3, b = None }])

test "Sql: an add then a write that uses the number; refused together" :=
  let both :=
    Sql.Example.numbered.add (a => { a, b = None }) |> .then (a => Sql.Example.numbered.change { a, b = Some a })
  let clash :=
    Sql.Example.numbered.add (a => { a, b = None }) |> .then (a => Sql.Example.table.insert { a = 1, b = Some a })
  both.run 0 [{ a = 1, b = None }] == Ok (2, [{ a = 2, b = Some 2 }, { a = 1, b = None }])
    ∧ clash.run 0 [{ a = 1, b = None }] == Err (Taken "pairs")
    ∧ (both.rest 2).length == 2

test "Sql: a made column can't be given or set; a change by the key leaves it out" :=
  let numbered := Sql.Example.numbered
  (numbered.insert { a = 7, b = None }).refused == Some (Sql.Clash.IsMade "pairs" "a")
    ∧ (numbered.insert { a = 7, b = None }).steps.isEmpty
    ∧ (numbered.insert { a = 7, b = None }).apply [] == Err (Sql.Clash.IsMade "pairs" "a")
    ∧ (numbered.setThat [Sql.to Sql.Example.a 9] ((Sql.is 1).on Sql.Example.a)).refused
      == Some (Sql.Clash.IsMade "pairs" "a")
    ∧ (numbered.setThat [Sql.to Sql.Example.b (Some 9)] ((Sql.is 1).on Sql.Example.a)).refused == None
    ∧ ((numbered.change { a = 1, b = Some 4 }).steps.drop 1).map (.statement)
      == [
        { text = "update \"pairs\" set \"b\" = $1 where \"a\" = $2", values = [Sql.Value.Whole 4, Sql.Value.Whole 1] }
      ]
    ∧ (numbered.change { a = 1, b = Some 4 }).apply [{ a = 1, b = None }] == Ok [{ a = 1, b = Some 4 }]

test "Sql: an add to a table that declares no made column is refused, nothing sent" :=
  let undeclared := Sql.Example.table.add (a => { a, b = None })
  let mismatched := (Sql.Example.table.makes Sql.Example.a).insert (a => { a, b = None })
  undeclared.refused == Some (NotMade "pairs")
    ∧ undeclared.steps.isEmpty
    ∧ undeclared.run 0 [] == Err (NotMade "pairs")
    ∧ mismatched.refused == Some (NotMade "pairs")
    ∧ mismatched.run 0 [] == Err (NotMade "pairs")

test "Sql: a made column is compared with the schema both ways" :=
  let schema: Bool → Sql.Schema := made =>
    {
      tables = [
        {
          name = "pairs",
          columns = [
            { name = "a", kind = Sql.Kind.IntegerKind, nullable = False, made },
            { name = "b", kind = Sql.Kind.IntegerKind, nullable = True }
          ],
          key = ["a"],
          unique = [["b"]],
          references = []
        }
      ]
    }
  Sql.Example.numbered.faults (schema True) == []
    ∧ Sql.Example.table.faults (schema False) == []
    ∧ (Sql.Example.table.faults (schema True)).map (.startsWith "pairs.a is numbered by the database in the schema")
      == [True]
    ∧ (Sql.Example.numbered.faults (schema False)).map (.startsWith "pairs.a is `made` here and not numbered") == [True]

test "Sql: a write then an add: the write's steps go first, and the number is fresh after it" :=
  let both :=
    Sql.Example.numbered.deleteThat ((Sql.is 1).on Sql.Example.a)
      |> .thenAdd (Sql.Example.numbered.add (a => { a, b = None }))
  both.before.map (.statement.text) == ["delete from \"pairs\" where \"a\" = $1"]
    ∧ both.steps.length == 1
    ∧ both.run 0 [{ a = 1, b = None }, { a = 2, b = None }] == Ok (3, [{ a = 3, b = None }, { a = 2, b = None }])
    ∧ both.run 1 [{ a = 1, b = None }, { a = 2, b = None }] == Ok (4, [{ a = 4, b = None }, { a = 2, b = None }])

test "Sql: a write then an add that is refused before sending: nothing is sent, and the model says that refusal too" :=
  let both :=
    (Sql.Example.table.insert { a = 1, b = None }).thenAdd
      (Sql.Example.numbered.add (a => { a, b = Some 9223372036854775808 }))
  both.refused == Some (Sql.Clash.CantHold "pairs" "b" Sql.Unheld.OutsideBigint)
    ∧ both.before.isEmpty
    ∧ both.run 0 [{ a = 1, b = None }] == Err (Sql.Clash.CantHold "pairs" "b" Sql.Unheld.OutsideBigint)

test "Sql: an add whose later write can't be held says so once the number is known" :=
  let add :=
    Sql.Example.numbered.add (a => { a, b = None })
      |> .then (a => Sql.Example.table.insert { a = a + 1, b = Some 9223372036854775808 })
  add.refused == None
    ∧ add.unfit 2 == Some (Sql.Clash.CantHold "pairs" "b" Sql.Unheld.OutsideBigint)
    ∧ (add.rest 2).isEmpty
    ∧ add.run 0 [{ a = 1, b = None }] == Err (Sql.Clash.CantHold "pairs" "b" Sql.Unheld.OutsideBigint)
    ∧ (Sql.Example.numbered.add (a => { a, b = None })).unfit 2 == None

-- A probe of docs/proposals/typed-database.md (SW-7851): the least of its
-- design B, written as an ordinary program with today's compiler, and the
-- lending desk of docs/reviews/second-service/tools.sw on top of it.
--
--   $ stitchwort test desk.sw
--
-- Part 1 is what would be std (`Sql`, `Table`); part 2 is what a service's
-- author writes. `@[json]` stands in for the `row` mark, which doesn't
-- exist: both give a type its description. mistakes.sw.txt has twelve
-- programs refused when compiled; changed.patch.txt is the design as the
-- probe would change it (`patch desk.sw changed.patch.txt`).
import Std (Bool, Described, Fail, Http, Int, Json, List, Map, Nat, Option, Result, State, Text, Throw, byDecision)
import Std.Described.Data (DBool, DCase, DInt, DNat, DText)
import Std.Described.Shape (SBool, SInt, SNat, SOption, SRecord, SText)
import Std.Described.Step (AtEntry, AtItem, InField)
import Std.Http (ApiError, Hole, Request, Response, Route, Status)
import Std.Http.Method (Post)
import Sql.Request (Find, Insert, Update, Select, Written)
import Sql.Step (Begin, Commit, Rollback)
import Sql.Test (Is, AtLeast)
import Sql.Clash (Taken, Missing)

-- Part 1: the layer

--| One value in a row, as a database holds it.
type Cell =
  | Null
  | Whole (number: Int)
  | Words (text: Text)
  | Flag (bool: Bool)

--| A row: each column's name and its cell.
type Row = List (Text, Cell)

type Kind = | WholeKind | WordsKind | FlagKind

--| One column, as a schema states it.
type ColumnFact = { name: Text, kind: Kind, nullable: Bool }

--| One table, as a schema states it: what `stitchwort sql schema` would
--| write from the migrations (typed-database.md §3).
type TableFact = {
  name: Text,
  columns: List ColumnFact,
  unique: List Text,
  references: List (Text, Text)
}

def Kind.name: Kind → Text
  | WholeKind => "a whole number"
  | WordsKind => "text"
  | FlagKind => "a boolean"

def Cell.describe: Cell → Text
  | Null => "null"
  | Whole _ => "a whole number"
  | Words _ => "text"
  | Flag _ => "a boolean"

--| The kind of column a field's shape is stored in: a number, text or a
--| boolean, or a record of one such field (a new type, or a value with a
--| proof beside it).
def Kind.of: (shape: Described.Shape) → Option Kind
  | SNat _ => Some WholeKind
  | SInt _ => Some WholeKind
  | SText => Some WordsKind
  | SBool => Some FlagKind
  | SRecord _ [{ name = _, shape, default = _ }] => Kind.of shape
  | _ => None

def ColumnFact.of (name: Text): (shape: Described.Shape) → Option ColumnFact
  | SOption item => (Kind.of item).map (kind => { name, kind, nullable = True })
  | shape => (Kind.of shape).map (kind => { name, kind, nullable = False })

def ColumnFact.ofFields: (fields: List Described.Field) → Option (List ColumnFact)
  | [] => Some []
  | [{ name, shape, default = _ }, ..rest] =>
    (ColumnFact.of name shape).flatMap (first => (ColumnFact.ofFields rest).map (others => [first, ..others]))

--| The columns a described type is stored in, if it is a record of columns.
def ColumnFact.ofShape: (shape: Described.Shape) → Option (List ColumnFact)
  | SRecord _ fields => ColumnFact.ofFields fields
  | _ => None

def fieldsOf: (shape: Described.Shape) → List Described.Field
  | SRecord _ fields => fields
  | _ => []

--| A cell as the data of a field of this shape, or why it isn't one.
@[noReceiver]
def Cell.toData (column: Text): (shape: Described.Shape) → (cell: Cell) → Result Described.Data Text
  | SOption _, Null => Ok (DCase 0 [])
  | SOption item, cell => (Cell.toData column item cell).map (data => DCase 1 [data])
  | _, Null => Err "column ${column} is null, and its field is not an Option"
  | SNat _, Whole number =>
    if number < 0 then Err "column ${column} holds ${number}, and its field is a Nat" else Ok (DNat number.toNat)
  | SInt _, Whole number => Ok (DInt number)
  | SText, Words text => Ok (DText text)
  | SBool, Flag bool => Ok (DBool bool)
  | SRecord _ [{ name = _, shape, default = _ }], cell => (Cell.toData column shape cell).map (data => DCase 0 [data])
  | shape, cell =>
    Err
      "column ${column} holds ${cell.describe}, and its field wants ${((Kind.of shape).map Kind.name).getOr "what no column holds"}"

--| The cell a field's data is stored as.
def Cell.ofData: (data: Described.Data) → Cell
  | DNat number => Whole number.toInt
  | DInt number => Whole number
  | DText text => Words text
  | DBool bool => Flag bool
  | DCase 1 [inner] => Cell.ofData inner
  | DCase 0 [inner] => Cell.ofData inner
  | _ => Null

def stepText: Described.Step → Text
  | InField name => name
  | AtItem index => "${index}"
  | AtEntry key => key

--| A row read as an `r` by `r`'s description: each field from the column of
--| its name. A column that is missing, null where the field isn't an
--| `Option`, or of another kind is refused by name; so is a row that breaks
--| a rule the type carries (a proof field), since reading proves it again.
def Row.read (row: Row) (described: Described r): Result r Text :=
  let cells := Result.traverse (fieldsOf described.shape) (field =>
    match row.lookup field.name with
      | None => Err "the row has no column ${field.name}"
      | Some cell => Cell.toData field.name field.shape cell)
  cells.flatMap (data =>
    (described.fromData (DCase 0 data)).mapError (refusal =>
      match refusal.path with
        | [] => "the row breaks its type's rule: ${refusal.problem}"
        | steps => "column ${Text.joinWith (steps.map stepText) "."}: ${refusal.problem}"))

@[noReceiver]
def Row.write (described: Described r) (value: r): Row := match described.toData value with
  | DCase 0 cells => (fieldsOf described.shape).zipWith cells (field data => (field.name, Cell.ofData data))
  | _ => []

--| A table, described from the type of its rows. `k` is the key's own type:
--| the key is not a field of `r`.
type Table (k: Type) (r: Type) = {
  name: Text,
  described: Described r,
  key: Nat → k,
  keyOf: k → Nat,
  unique: List Text,
  references: List (Text, Text)
}

--| The table called `name` whose rows are `r`s. Refused when compiled if
--| `r` isn't a record of columns.
def Table.of (r: Type) [auto codec: Json.Codec r] (name: Text) (key: Nat → k) (keyOf: k → Nat)
    [auto flat: (ColumnFact.ofShape (Json.shapeOf r)).isSome = True]:
    Table k r :=
  { name, described = codec.described, key, keyOf, unique = [], references = [] }

--| What the program claims of the schema: the table's facts as its type has them.
def Table.claim (table: Table k r): TableFact := {
  name = table.name,
  columns = (ColumnFact.ofShape table.described.shape).getOr [],
  unique = table.unique,
  references = table.references
}

--| How one column of a type differs from the schema's column of its name.
def ColumnFact.faults (wanted: ColumnFact) (has: List ColumnFact): List Text :=
  match has.find (column => column.name == wanted.name) with
    | None => ["no column ${wanted.name}"]
    | Some column =>
      if column.kind != wanted.kind then ["column ${wanted.name} is ${column.kind.name}, not ${wanted.kind.name}"]
      else if column.nullable ∧ ¬wanted.nullable then
        ["column ${wanted.name} may be null, and its field is not an Option"]
      else if wanted.nullable ∧ ¬column.nullable then
        ["column ${wanted.name} is never null, and its field is an Option"]
      else []

--| Where a type's table and the schema differ, in words; `[]` if nowhere.
--| `theorem …: Tools.table.faults Schema.current = [] := byDecision` makes a
--| stale type a compile error (typed-database.md §3) whose message shows
--| these words.
def Table.faults (table: Table k r) (schema: List TableFact): List Text :=
  match schema.find (fact => fact.name == table.name) with
    | None => ["no table ${table.name}"]
    | Some fact =>
      let claim := table.claim
      let left := fact.columns.filter (has => has.name != "id" ∧ ¬claim.columns.any (wanted => wanted.name == has.name))
      claim.columns.flatMap (wanted => wanted.faults fact.columns)
        ++ left.map (has => "column ${has.name} has no field")
        ++ (claim.unique.filter (column => ¬fact.unique.contains column)).map (column =>
          "column ${column} is not unique")
        ++ (claim.references.filter (reference => ¬fact.references.contains reference)).map ((column, target) =>
          "column ${column} doesn't refer to ${target}")

-- The ability

--| What the database said was wrong: its five-character code, the
--| constraint if one refused, and its message.
type Sql.Error = { code: Text, constraint: Text, message: Text }

type Sql.Test = | Is (cell: Cell) | AtLeast (least: Int)

--| A condition on one column.
type Sql.Cond = { column: Text, must: Sql.Test }

--| What can be asked. The first four are the table functions' statements
--| (design B) and `Select` the least of a filter; `Written` is SQL text
--| with its values apart, which no fake can run.
type Sql.Request =
  | Find (table: Text) (key: Nat)
  | Insert (table: Text) (row: Row)
  | Update (table: Text) (key: Nat) (row: Row)
  | Select (table: Text) (conds: List Sql.Cond)
  | Written (text: Text) (values: List Cell)

type Sql.Step = | Begin | Commit | Rollback

ability Sql where
  --| Runs one request and gives its rows, each with its key in column `id`.
  ask: Sql.Request → {Sql} Result (List Row) Sql.Error
  --| A transaction's edges: `Sql.transaction` is the way to call it.
  step: Sql.Step → {Sql} Result () Sql.Error

def Sql.rows (request: Sql.Request): {Sql, Throw Sql.Error} List Row := (Sql.ask request).orThrow

def Sql.badRow (why: Text): Sql.Error := { code = "row", constraint = "", message = why }

--| The rows of written SQL, each read as an `r` by its description.
def Sql.query (r: Type) [auto codec: Json.Codec r] (text: Text) (values: List Cell): {Sql, Throw Sql.Error} List r :=
  (Sql.rows (Written text values)).map (row => ((row.read codec.described).mapError Sql.badRow).orThrow)

--| One transaction round `work`: committed when it returns, rolled back
--| when it throws.
def Sql.transaction (work: () → {Sql, Throw Sql.Error | e} a): {Sql, Throw Sql.Error | e} a :=
  let _ := Sql.step Begin
  let outcome :=
    handle work() with
      | return result => Ok result
      | Throw.raise error, _ => Err error
  match outcome with
    | Err error =>
      let _ := Sql.step Rollback
      Throw.throw error
    | Ok result =>
      match Sql.step Commit with
        | Ok _ => result
        | Err error => Throw.throw error

def Cell.fits (cell: Cell) (column: ColumnFact): Bool := match cell with
  | Null => column.nullable
  | Whole _ => column.kind == WholeKind
  | Words _ => column.kind == WordsKind
  | Flag _ => column.kind == FlagKind

--| Whether a column of this kind can be compared so.
def Sql.Cond.suits (cond: Sql.Cond) (column: ColumnFact): Bool := match cond.must with
  | Is cell => cell.fits column
  | AtLeast _ => column.kind == WholeKind

--| Why this test can't be put to this column of the table; `[]` if it can.
def Table.cant (table: Table k r) (column: Text) (must: Sql.Test): List Text :=
  match table.claim.columns.find (fact => fact.name == column) with
    | None => ["${table.name} has no column ${column}"]
    | Some fact =>
      if ({ column, must }: Sql.Cond).suits fact then []
      else ["column ${column} holds ${fact.kind.name}, and can't be compared with that"]

--| A condition on a column of the table, checked when compiled: a column
--| the row's type doesn't have, or a value of another kind, is refused.
def Table.on (table: Table k r) (column: Text) (must: Sql.Test) [auto known: table.cant column must = []]: Sql.Cond :=
  { column, must }

-- The table functions

--| A write a constraint refused: a unique column's value is taken, or a
--| referenced row is missing.
type Sql.Clash = | Taken (column: Text) | Missing (column: Text)

def keyOfRow (row: Row): {Throw Sql.Error} Nat := match row.lookup "id" with
  | Some (Whole number) => number.toNat
  | _ => Throw.throw (Sql.badRow "the row has no key in column id")

def Table.readRow (table: Table k r) (row: Row): {Throw Sql.Error} (k, r) :=
  let value := ((row.read table.described).mapError (why => Sql.badRow "${table.name}: ${why}")).orThrow
  (table.key (keyOfRow row), value)

--| The row with this key.
def Table.find (table: Table k r) (id: k): {Sql, Throw Sql.Error} Option r :=
  match Sql.rows (Find table.name (table.keyOf id)) with
    | [] => None
    | [row, .._] => Some (table.readRow row).snd

--| The rows that meet every condition, in key order.
def Table.where (table: Table k r) (conds: List Sql.Cond): {Sql, Throw Sql.Error} List (k, r) :=
  (Sql.rows (Select table.name conds)).map table.readRow

--| Stores a new row and gives its key, or the constraint that refused it.
def Table.insert (table: Table k r) (value: r): {Sql, Throw Sql.Error} Result k Sql.Clash :=
  match Sql.ask (Insert table.name (Row.write table.described value)) with
    | Ok [row, .._] => Ok (table.key (keyOfRow row))
    | Ok [] => Throw.throw (Sql.badRow "an insert gave no key")
    | Err error =>
      if error.code == "23505" then Err (Taken error.constraint)
      else if error.code == "23503" then Err (Missing error.constraint)
      else Throw.throw error

--| The row with this key changed by `change`, if there is one and `change`
--| has an answer for it; the row afterwards.
def Table.change (table: Table k r) (id: k) (change: r → Option r): {Sql, Throw Sql.Error} Option r :=
  match (table.find id).flatMap change with
    | None => None
    | Some after =>
      let _ := Sql.rows (Update table.name (table.keyOf id) (Row.write table.described after))
      Some after

-- The pretend database

type Stored = { fact: TableFact, rows: Map Nat Row, next: Nat }

type Store = Map Text Stored

--| A pretend database: what is committed, a transaction's working copy,
--| whether a statement in it has failed (after which Postgres refuses the
--| rest, postgres.md §5), and the test's own answers for written SQL,
--| which it can't run.
type Fake = {
  committed: Store,
  working: Option Store,
  failed: Bool,
  written: (Text, List Cell) → Store → Result (List Row) Sql.Error
}

def Sql.refusal (code constraint message: Text): Result a Sql.Error := Err { code, constraint, message }

def Stored.keyed (key: Nat) (row: Row): Row := [("id", Whole key.toInt), ..row]

--| What a database checks of a row before it stores it: its columns, their
--| kinds and nulls, the unique columns, and the references.
def Store.check (store: Store) (stored: Stored) (self: Option Nat) (row: Row): Result () Sql.Error :=
  let table := stored.fact.name
  let data := stored.fact.columns.filter (column => column.name != "id")
  match row.find ((name, _) => ¬data.any (column => column.name == name)) with
    | Some (name, _) => Sql.refusal "42703" "" "column \"${name}\" of relation \"${table}\" does not exist"
    | None =>
      match data.find (column => ¬((row.lookup column.name).getOr Null).fits column) with
        | Some column =>
          if (row.lookup column.name).getOr Null == Null then
            Sql.refusal "23502" ""
              "null value in column \"${column.name}\" of relation \"${table}\" violates not-null constraint"
          else Sql.refusal "42804" "" "column \"${column.name}\" is of type ${column.kind.name}"
        | None =>
          let others := stored.rows.toList.filter ((key, _) => Some key != self)
          match stored.fact.unique.find (column =>
            others.any ((_, other) => other.lookup column == row.lookup column)) with
            | Some column =>
              Sql.refusal "23505" column "duplicate key value violates unique constraint \"${table}_${column}_key\""
            | None =>
              let dangling := stored.fact.references.find ((column, target) =>
                match (row.lookup column, store.get target) with
                  | (Some (Whole key), Some there) => ¬there.rows.contains key.toNat
                  | (Some Null, _) => False
                  | _ => True)
              match dangling with
                | Some (column, _) =>
                  Sql.refusal "23503" column
                    "insert or update on table \"${table}\" violates foreign key constraint \"${table}_${column}_fkey\""
                | None => Ok ()

def Sql.Cond.holds (cond: Sql.Cond) (row: Row): Bool := match (cond.must, row.lookup cond.column) with
  | (Is cell, Some has) => has == cell
  | (AtLeast least, Some (Whole number)) => least ≤ number
  | _ => False

def Store.table (store: Store) (name: Text): Result Stored Sql.Error := match store.get name with
  | Some stored => Ok stored
  | None => Sql.refusal "42P01" "" "relation \"${name}\" does not exist"

--| What one request does to a store: its rows, and the store afterwards.
def Store.answer (store: Store) (fake: Fake): Sql.Request → Result (List Row, Store) Sql.Error
  | Find name key => (store.table name).map (stored => (((stored.rows.get key).map (Stored.keyed key)).toList, store))
  | Insert name row => (store.table name).flatMap (stored =>
    (store.check stored None row).map (_ =>
      (
        [Stored.keyed stored.next row],
        store.insert name { stored | rows = stored.rows.insert stored.next row, next = stored.next + 1 }
      )))
  | Update name key row => (store.table name).flatMap (stored =>
    (store.check stored (Some key) row).map (_ =>
      ([], store.insert name { stored | rows = stored.rows.insert key row })))
  | Select name conds => (store.table name).flatMap (stored =>
    match conds.find (cond => ¬stored.fact.columns.any (column => column.name == cond.column)) with
      | Some cond => Sql.refusal "42703" "" "column \"${cond.column}\" does not exist"
      | None =>
        match conds.find (cond =>
          ¬stored.fact.columns.any (column => column.name == cond.column ∧ cond.suits column)) with
          | Some cond => Sql.refusal "42883" "" "column \"${cond.column}\" can't be compared with that value"
          | None => Ok (
            stored.rows.toList.map ((key, row) => Stored.keyed key row)
              |> .filter (row => conds.all (cond => cond.holds row)),
            store
          ))
  | Written text values => (fake.written (text, values) store).map (rows => (rows, store))

--| Runs `prog` on the pretend database in the state.
def Sql.fake (prog: () → {Sql, State Fake | e} a): {State Fake | e} a :=
  handle prog() with
    | return result => result
    | Sql.step edge, resume =>
      let fake := State.get ()
      match edge with
        | Begin =>
          State.put { fake | working = Some fake.committed, failed = False }
          resume (Ok ())
        | Rollback =>
          State.put { fake | working = None, failed = False }
          resume (Ok ())
        | Commit =>
          if fake.failed then
            State.put { fake | working = None, failed = False }
            resume (Sql.refusal "25P02" "" "a statement in the transaction failed, so it was rolled back")
          else
            State.put { fake | committed = fake.working.getOr fake.committed, working = None }
            resume (Ok ())
    | Sql.ask request, resume =>
      let fake := State.get ()
      if fake.failed then
        resume
          (Sql.refusal "25P02" "" "current transaction is aborted, commands ignored until end of transaction block")
      else
        match (fake.working.getOr fake.committed).answer fake request with
          | Err error =>
            State.put { fake | failed = fake.working.isSome }
            resume (Err error)
          | Ok (rows, after) =>
            State.put (if fake.working.isSome then { fake | working = Some after } else { fake | committed = after })
            resume (Ok rows)

--| An empty database with these tables.
def Fake.of (schema: List TableFact) (written: (Text, List Cell) → Store → Result (List Row) Sql.Error): Fake := {
  committed = (schema.map (fact => (fact.name, ({ fact, rows = Map.empty, next = 1 }: Stored)))).toMap,
  working = None,
  failed = False,
  written
}

--| Whether the database has each table as the schema file states it: what
--| a service asks once, at start (`Sql.verify`, typed-database.md §3 step 4).
def Fake.matches (fake: Fake) (schema: List TableFact): Result () Text :=
  match schema.find (fact => (fake.committed.get fact.name).map (.fact) != Some fact) with
    | None => Ok ()
    | Some fact => Err "the database's table ${fact.name} is not the one this program was built for"

-- Part 2: the lending desk, as its author writes it

-- Not `new Nat`: the mark refuses a new type over a plain `Nat`
-- (`@[json.digits]` goes on a field), so the key is a record and has no
-- constructor function.
@[json]
type ToolId = { @[json.digits] value: Nat }

def ToolId.of (value: Nat): ToolId := { value }

type LoanId = new Nat

--| A kind of tool: how many the library owns and how many are out. There
--| is no `Tool` with more out than owned.
@[json]
type Tool = {
  name: Text,
  @[json.digits] owned: Nat,
  @[json.digits] lent: Nat,
  ok: lent ≤ owned
}

--| A loan's length in days, from 1 to 30.
@[json]
type Days = { @[json.digits] days: Nat, ok: 1 ≤ days ∧ days ≤ 30 }

--| One loan of one tool; `back` once it is returned.
@[json]
type Loan = {
  tool: ToolId,
  member: Text,
  days: Days,
  back: Bool,
  note: Option Text
}

def Tools.table: Table ToolId Tool := { Table.of Tool "tools" ToolId.of (.value) | unique = ["name"] }

def Loans.table: Table LoanId Loan := { Table.of Loan "loans" LoanId (.value) | references = [("tool", "tools")] }

--| What `stitchwort sql schema` would write from the migrations.
def Schema.current: List TableFact := [
  {
    name = "tools",
    columns = [
      { name = "id", kind = WholeKind, nullable = False },
      { name = "name", kind = WordsKind, nullable = False },
      { name = "owned", kind = WholeKind, nullable = False },
      { name = "lent", kind = WholeKind, nullable = False }
    ],
    unique = ["name"],
    references = []
  },
  {
    name = "loans",
    columns = [
      { name = "id", kind = WholeKind, nullable = False },
      { name = "tool", kind = WholeKind, nullable = False },
      { name = "member", kind = WordsKind, nullable = False },
      { name = "days", kind = WholeKind, nullable = False },
      { name = "back", kind = FlagKind, nullable = False },
      { name = "note", kind = WordsKind, nullable = True }
    ],
    unique = [],
    references = [("tool", "tools")]
  }
]

theorem Tools.fitsSchema: Tools.table.faults Schema.current = [] := byDecision

theorem Loans.fitsSchema: Loans.table.faults Schema.current = [] := byDecision

def Tool.new (name: Text) (owned: Nat): Tool := { name, owned, lent = 0, ok = arithmetic }

--| The tool with one more out, or `None` when none is left.
def Tool.lendOne (tool: Tool): Option Tool :=
  if h: tool.lent < tool.owned then Some { tool | lent = tool.lent + 1, ok = h } else None

def Days.parse (days: Nat): Option Days := if h: 1 ≤ days ∧ days ≤ 30 then Some { days, ok = h } else None

-- The paper's five tasks (typed-database.md §2)

--| Task 1: a tool by its key.
def findTool (id: ToolId): {Sql, Throw Sql.Error} Option Tool := Tools.table.find id

--| Task 2: a member's loans of at least so many days.
def longLoansOf (member: Text) (days: Nat): {Sql, Throw Sql.Error} List (LoanId, Loan) :=
  Loans.table.where [Loans.table.on "member" (Is (Words member)), Loans.table.on "days" (AtLeast days.toInt)]

--| A loan that is out, with its tool's name: the row of task 3's join.
@[json]
type OnLoan = { member: Text, @[json.name "tool_name"] toolName: Text }

def onLoanText: Text :=
  "select l.member, t.name as tool_name from loans l join tools t on t.id = l.tool where not l.back order by l.id"

--| Task 3: the loans that are out, each with its tool's name.
def onLoan: {Sql, Throw Sql.Error} List OnLoan := Sql.query OnLoan onLoanText []

--| Task 4: a new kind of tool, whose name may be taken.
def addTool (name: Text) (owned: Nat): {Sql, Throw Sql.Error} Result ToolId Sql.Clash :=
  Tools.table.insert (Tool.new name owned)

type Refusal = | NoSuchTool | NoneLeft

--| Task 5: lends one of a tool. The tool's count and the loan are written
--| in one transaction: both or neither.
def lend (id: ToolId) (member: Text) (days: Days): {Sql, Throw Sql.Error} Result LoanId Refusal :=
  Sql.transaction (() =>
    let Some _ := Tools.table.find id else Err NoSuchTool
    let Some _ := Tools.table.change id Tool.lendOne else Err NoneLeft
    match Loans.table.insert { tool = id, member, days, back = False, note = None } with
      | Ok loan => Ok loan
      | Err _ => Throw.throw (Sql.badRow "the tool went away inside the transaction"))

-- Tests, on the pretend database

--| The fake's answer for the one statement written as SQL: the join, done by hand.
def written: (Text, List Cell) → Store → Result (List Row) Sql.Error
  | (text, _), store =>
    if text != onLoanText then Sql.refusal "42601" "" "the fake has no answer for: ${text}"
    else
      let tools := ((store.get "tools").map (.rows)).getOr Map.empty
      let loans := ((store.get "loans").map (.rows.values)).getOr []
      Ok
        (loans.filterMap (loan =>
          match (loan.lookup "back", loan.lookup "tool", loan.lookup "member") with
            | (Some (Flag False), Some (Whole tool), Some member) =>
              ((tools.get tool.toNat).flatMap (.lookup "name")).map (name => [("member", member), ("tool_name", name)])
            | _ => None))

def Desk.empty: Fake := Fake.of Schema.current written

--| Runs `prog` on `fake`: what it gave or threw, and the database afterwards.
def Desk.run (fake: Fake) (prog: () → {Sql, Throw Sql.Error} a): (Fake, Result a Sql.Error) :=
  State.run fake (() => Throw.toResult (() => Sql.fake prog))

def week: Days := { days = 7, ok = byDecision }

def month: Days := { days = 30, ok = byDecision }

test "the program and the pretend database agree on the schema at start" := Desk.empty.matches Schema.current == Ok ()

test "a database without the tables is refused at start" :=
  (Fake.of [] written).matches Schema.current
    == Err "the database's table tools is not the one this program was built for"

test "the five tasks" :=
  (Desk.run Desk.empty (() =>
    let saw := addTool "saw" 2
    let again := addTool "saw" 5
    let drill := addTool "drill" 1
    let first := lend (ToolId.of 1) "ada" week
    let second := lend (ToolId.of 2) "ada" month
    let none := lend (ToolId.of 2) "grace" week
    let missing := lend (ToolId.of 9) "grace" week
    (
      (saw, again, drill),
      (first, second, none, missing),
      (findTool (ToolId.of 1)).map (tool => (tool.name, tool.owned, tool.lent)),
      (longLoansOf "ada" 10).map ((id, loan) => (id, loan.tool, loan.days.days)),
      onLoan
    ))).snd
    == Ok (
      (Ok (ToolId.of 1), Err (Taken "name"), Ok (ToolId.of 2)),
      (Ok (LoanId 1), Ok (LoanId 2), Err NoneLeft, Err NoSuchTool),
      Some ("saw", 2, 1),
      [(LoanId 2, ToolId.of 2, 30)],
      [{ member = "ada", toolName = "saw" }, { member = "ada", toolName = "drill" }]
    )

test "a transaction that throws writes neither the tool nor the loan" :=
  let (seeded, _) := Desk.run Desk.empty (() => addTool "saw" 2)
  let (after, outcome) := Desk.run seeded (() =>
    Sql.transaction (() =>
      let _ := Tools.table.change (ToolId.of 1) Tool.lendOne
      let _ := Loans.table.insert { tool = ToolId.of 1, member = "ada", days = week, back = False, note = None }
      Throw.throw (Sql.badRow "the request was refused later")))
  (outcome: Result () Sql.Error).isErr
    ∧ (Desk.run after (() => ((findTool (ToolId.of 1)).map (.lent), (longLoansOf "ada" 1).length))).snd
      == Ok (Some 0, 0)

test "a loan of a tool that isn't there is the reference's clash" :=
  (Desk.run Desk.empty (() =>
    Loans.table.insert { tool = ToolId.of 4, member = "ada", days = week, back = False, note = None })).snd
    == Ok (Err (Missing "tool"))

--| A database with rows another program wrote, which the fake's checks let in.
def planted (table: Text) (row: Row): Fake :=
  let (seeded, _) := Desk.run Desk.empty (() => addTool "saw" 2)
  match seeded.committed.answer seeded (Insert table row) with
    | Ok (_, store) => { seeded | committed = store }
    | Err _ => seeded

def message (outcome: Result a Sql.Error): Text := match outcome with
  | Ok _ => "read"
  | Err error => error.message

test "a row that breaks the type's rule is refused when read, naming the column" :=
  message
    (Desk.run
      (planted "loans" [
        ("tool", Whole 1),
        ("member", Words "ada"),
        ("days", Whole 45),
        ("back", Flag False),
        ("note", Null)
      ])
      (() => longLoansOf "ada" 1)).snd
    == "loans: column days: `Days` needs 1 ≤ days ∧ days ≤ 30"
    ∧ message
      (Desk.run (planted "tools" [("name", Words "vice"), ("owned", Whole 1), ("lent", Whole 3)]) (() =>
        findTool (ToolId.of 2))).snd
      == "tools: the row breaks its type's rule: `Tool` needs lent ≤ owned"

-- Mistakes that only the query's run finds (mistakes.sw.txt has those found when compiled)

@[json]
type Borrower = { member: Text, @[json.digits] tool: Nat, phone: Text }

def oneLoan: Fake :=
  (Desk.run Desk.empty (() =>
    let _ := addTool "saw" 2
    lend (ToolId.of 1) "ada" week)).fst

--| A row another program wrote, put past the fake's own checks.
def smuggled (row: Row): Fake :=
  let store := oneLoan.committed
  match store.get "loans" with
    | Some loans => { oneLoan | committed = store.insert "loans" { loans | rows = loans.rows.insert 2 row } }
    | None => oneLoan

def mistakes: List Text :=
  let seeded := oneLoan
  [
    -- a column's name misspelt in a condition
    message (Desk.run seeded (() => Loans.table.where [{ column = "memebr", must = Is (Words "ada") }])).snd,
    -- a condition of the wrong type
    message (Desk.run seeded (() => Loans.table.where [{ column = "member", must = AtLeast 3 }])).snd,
    -- written SQL read as a type with a column the statement doesn't select
    message (Desk.run seeded (() => Sql.query Borrower onLoanText [])).snd,
    -- written SQL read as another table's row
    message (Desk.run seeded (() => Sql.query Tool onLoanText [])).snd,
    -- a null where the type has no Option
    message
      (Desk.run
        (smuggled [("tool", Whole 1), ("member", Null), ("days", Whole 7), ("back", Flag False), ("note", Null)])
        (() => Loans.table.find (LoanId 2))).snd,
    -- a column of another type than the field
    message
      (Desk.run
        (smuggled [
          ("tool", Words "saw"),
          ("member", Words "ada"),
          ("days", Whole 7),
          ("back", Flag False),
          ("note", Null)
        ])
        (() => Loans.table.find (LoanId 2))).snd
  ]

test "mistakes found when the query runs, and what each says" :=
  mistakes
    == ["column \"memebr\" does not exist", "column \"member\" can't be compared with that value",
      "the row has no column tool", "the row has no column name",
      "loans: column member is null, and its field is not an Option",
      "loans: column tool holds text, and its field wants a whole number"]

-- Where a transaction's edges surprise

test "a clash the program handled still loses the whole transaction" :=
  let (after, outcome) := Desk.run Desk.empty (() =>
    Sql.transaction (() =>
      let first := addTool "saw" 2
      let again := addTool "saw" 5
      (first.isOk, again.isErr)))
  message outcome == "a statement in the transaction failed, so it was rolled back"
    ∧ (Desk.run after (() => findTool (ToolId.of 1))).snd == Ok None

--| Lends as `lend` does, but writes the loan before it looks at the count.
def lendCarelessly (id: ToolId) (member: Text) (days: Days): {Sql, Throw Sql.Error} Result LoanId Refusal :=
  Sql.transaction (() =>
    match Loans.table.insert { tool = id, member, days, back = False, note = None } with
      | Err _ => Err NoSuchTool
      | Ok loan => if (Tools.table.change id Tool.lendOne).isSome then Ok loan else Err NoneLeft)

test "a refusal returned from a transaction commits what came before it" :=
  (Desk.run Desk.empty (() =>
    let _ := addTool "saw" 0
    (lendCarelessly (ToolId.of 1) "ada" week, (longLoansOf "ada" 1).length))).snd
    == Ok (Err NoneLeft, 1)

-- The rule, proved: what deciding on the row that is there gives

--| When the tool the desk decided on is the one in the table as the write
--| lands (`locked`: what `for update` must guarantee, the database's part
--| and assumed here), and its count was the number of loans out, then after
--| the lending the count is again the number of loans out, one more, and no
--| more than are owned.
theorem Tool.lendKeepsRule ∀ (read there after: Tool) (out: Nat)
    (locked: read = there)
    (counted: there.lent = out)
    (lent: read.lendOne = Some after):
    after.lent = out + 1 ∧ after.lent ≤ after.owned ∧ after.owned = there.owned :=
  cases

test "without the lock the rule breaks: two requests that read the same row both lend the last saw" :=
  let saw := Tool.new "saw" 1
  let first := saw.lendOne
  let second := saw.lendOne
  first.isSome ∧ second.isSome ∧ second.map (.lent) == Some 1

-- Part 3: a service on top

@[json]
type LoanAsk = { member: Text, @[json.digits] days: Nat }

@[json]
type LoanView = {
  @[json.digits] id: Nat,
  @[json.digits] tool: Nat,
  member: Text,
  @[json.digits] days: Nat
}

def Refusal.refuse: Refusal → {Throw ApiError} a
  | NoSuchTool => Http.refuse Status.notFound "no_such_tool" "no tool has that number"
  | NoneLeft => Http.refuse Status.conflict "none_left" "every one of those is out"

--| A database error is the service's fault, and its words stay out of the
--| answer. Every route that touches the database needs this round it, since
--| a row holds one `Throw` and the service's is `Throw ApiError`.
def Sql.orUnavailable (prog: () → {Throw Sql.Error | e} a): {Throw ApiError | e} a := match Throw.toResult prog with
  | Ok result => result
  | Err _ => Http.refuse Status.internalError "database" "the desk can't be reached now"

def Paths.loans: Http.Path (Nat, LoanAsk) :=
  Http.Path.from "tools" |> .hole (Hole.nat "id") |> .at "loans" |> .body LoanAsk

def respond (request: Request): {Sql, Throw ApiError, Fail} Response :=
  Http.Routes.respond
    [
      Route.on Post Paths.loans ((id, ask) =>
        let Some days := Days.parse ask.days
          else Http.refuse Status.unprocessable "days_refused" "a loan is for 1 to 30 days"
        match Sql.orUnavailable (() => lend (ToolId.of id) ask.member days) with
          | Err refusal => refusal.refuse
          | Ok loan => Http.created ({ id = loan.value, tool = id, member = ask.member, days = ask.days }: LoanView))
    ]
    request

test "a loan over HTTP: lent, none left, no such tool, too long" :=
  let (seeded, _) := Desk.run Desk.empty (() => addTool "saw" 1)
  let ada := (days: Nat) => ({ member = "ada", days }: LoanAsk)
  let requests := [
    Http.Test.post "/tools/1/loans" (ada 7),
    Http.Test.post "/tools/1/loans" (ada 7),
    Http.Test.post "/tools/9/loans" (ada 7),
    Http.Test.post "/tools/1/loans" (ada 31)
  ]
  (State.eval seeded (() => Sql.fake (() => requests.map (request => (Http.answer respond request).status.code))))
    == [201, 409, 404, 422]

--| Fails inside the transaction, which catches `Throw Sql.Error` and nothing else.
def lendAndFail (id: ToolId): {Sql, Throw Sql.Error, Fail} () := Sql.transaction (() =>
  let _ := Tools.table.change id Tool.lendOne
  Fail.fail "the desk is closed")

test "a failure of another kind leaves the transaction open, and the next request writes into it" :=
  let (seeded, _) := Desk.run Desk.empty (() => addTool "saw" 2)
  let (after, outcome) := Desk.run seeded (() =>
    let failed := Fail.toResult (() => lendAndFail (ToolId.of 1))
    let drill := addTool "drill" 1
    (failed, (findTool (ToolId.of 1)).map (.lent), drill.isOk))
  outcome == Ok (Err "the desk is closed", Some 1, True)
    ∧ after.working.isSome
    ∧ (after.committed.get "tools").map (.rows.size) == Some 1

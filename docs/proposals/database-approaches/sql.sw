-- Approach 1 of docs/proposals/database-approaches.md (SW-7951): SQL written
-- as text, with typed holes. The text is parsed when the program is compiled
-- and compared with a schema value by a theorem the compiler decides; the
-- columns a statement gives back, and which of them may be null, are computed
-- from the text.
--
--   $ stitchwort test sql.sw
--
-- Part 1 is what would be the library; part 2 is what a service's author
-- writes. The pretend database is a small evaluator of the parsed statement.
namespace Probe

import Std (Bool, DecEq, List, Nat, Option, Result, Text, byDecision)

-- Part 1: what would be the library

type Kind = | Whole | Words | Flag

def Kind.name: Kind → Text
  | Whole => "a whole number"
  | Words => "text"
  | Flag => "a boolean"

--| One value in a row, as a database holds it.
type Cell = | Null | N (number: Nat) | T (text: Text) | B (flag: Bool)

type Column = { table: Text, name: Text, kind: Kind, nullable: Bool }

--| A table as the schema states it. `unique` names columns no two rows may
--| share; `references` pairs a column with the table whose `id` it holds.
type TableFact = {
  name: Text,
  columns: List Column,
  unique: List Text,
  references: List (Text, Text)
}

type Schema = { tables: List TableFact }

def Schema.table (schema: Schema) (name: Text): Option TableFact := schema.tables.find (table => table.name == name)

def Schema.columnsOf (schema: Schema) (name: Text): List Column := match schema.table name with
  | Some table => table.columns
  | None => []

-- The statements understood: a subset of SQL, with `?` for every value.

type Item = | Plain (column: Text) | Sum (column: Text)
type Test = { column: Text, op: Text }
type Join = { outer: Bool, table: Text, left: Text, right: Text }

type Select = {
  items: List Item,
  from: Text,
  join: Option Join,
  tests: List Test,
  group: Option Text,
  order: Option Text
}

type Statement =
  | Query (select: Select)
  | Insert (table: Text) (columns: List Text)
  | Update (table: Text) (set: Text) (key: Text)

def parseItems: (words: List Text) → (List Item, List Text)
  | [] => ([], [])
  | ["from", ..rest] => ([], rest)
  | ["sum", column, ..rest] =>
    let more := parseItems rest
    ([Sum column, ..more.fst], more.snd)
  | [column, ..rest] =>
    let more := parseItems rest
    ([Plain column, ..more.fst], more.snd)

def parseJoin: (words: List Text) → (Option Join, List Text)
  | ["join", table, "on", left, "=", right, ..rest] => (Some { outer = False, table, left, right }, rest)
  | ["left", "join", table, "on", left, "=", right, ..rest] => (Some { outer = True, table, left, right }, rest)
  | words => (None, words)

def parseTests: (words: List Text) → (List Test, List Text)
  | ["where", column, op, "?", ..rest] =>
    let more := parseTests rest
    ([{ column, op }, ..more.fst], more.snd)
  | ["and", column, op, "?", ..rest] =>
    let more := parseTests rest
    ([{ column, op }, ..more.fst], more.snd)
  | words => ([], words)

def parseTail: List Text → Option (Option Text, Option Text) := match some
  | [] => (None, None)
  | ["group", "by", group] => (Some group, None)
  | ["order", "by", order] => (None, Some order)
  | ["group", "by", group, "order", "by", order] => (Some group, Some order)

def parseSelect (words: List Text): Option Statement :=
  let items := parseItems words
  match items.snd with
    | [from, ..rest] =>
      let join := parseJoin rest
      let tests := parseTests join.snd
      (parseTail tests.snd).map (tail =>
        Query { items = items.fst, from, join = join.fst, tests = tests.fst, group = tail.fst, order = tail.snd })
    | [] => None

def columnsBeforeValues: (words: List Text) → List Text
  | [] => []
  | ["values", .._] => []
  | [column, ..rest] => [column, ..columnsBeforeValues rest]

--| A statement's text as a statement, if it is in the subset. Commas and
--| brackets only separate words.
def Statement.parse (text: Text): Option Statement :=
  match (text.replace "," " " |> .replace "(" " " |> .replace ")" " ").words with
    | ["select", ..rest] => parseSelect rest
    | ["insert", "into", table, ..rest] => Some (Insert table (columnsBeforeValues rest))
    | ["update", table, "set", set, "=", "?", "where", key, "=", "?"] => Some (Update table set key)
    | _ => None

-- A statement against the schema

def Column.answers (column: Column) (name: Text): Bool :=
  name == column.name || name == "${column.table}.${column.name}"

--| The columns a `select` can name: its table's, then the joined table's,
--| which may all be null after a left join.
def Select.scope (select: Select) (schema: Schema): List Column :=
  schema.columnsOf select.from
    ++ (match select.join with
      | None => []
      | Some join =>
        (schema.columnsOf join.table).map (column => { column | nullable = column.nullable || join.outer }))

def nameFaults (scope: List Column) (name: Text): List Text := match scope.filter (column => column.answers name) with
  | [] => ["no column ${name}"]
  | [_] => []
  | _ => ["column ${name} is in two tables: write table.${name}"]

def kindOf (scope: List Column) (name: Text): Option Kind := (scope.find (column => column.answers name)).map .kind

--| What a reader expects of one column.
type Want = { kind: Kind, nullable: Bool }

--| The columns a `select` gives back. A total over a group may be null only
--| if its column may: a group has at least one row. With no group there may
--| be no rows at all, and then SQL's `sum` is null.
def Select.columns (select: Select) (schema: Schema): List Column :=
  let scope := select.scope schema
  select.items.flatMap (match
    | Plain name => (scope.filter (column => column.answers name)).take 1
    | Sum name => ((scope.filter (column => column.answers name)).take 1).map (column =>
      { column | name = "sum(${column.name})", nullable = column.nullable || select.group.isNone }))

def holeFaults (scope: List Column): (place: Nat) → (tests: List Test) → (holes: List Kind) → List Text
  | _, [], [] => []
  | place, [check, ..tests], [given, ..holes] =>
    (match kindOf scope check.column with
      | None => []
      | Some kind =>
        if kind == given then []
        else ["hole ${place} is compared with ${check.column}, ${kind.name}, and is given ${given.name}"])
      ++ holeFaults scope (place + 1) tests holes
  | _, _, _ => ["the statement's holes and the values given differ in number"]

def wantFaults: (place: Nat) → (columns: List Column) → (wants: List Want) → List Text
  | _, [], [] => []
  | place, [column, ..columns], [want, ..wants] =>
    [
      if !(column.kind
        == want.kind) => "column ${place} (${column.table}.${column.name}) is ${column.kind.name}, and is read as ${want.kind.name}",
      if column.nullable
        && !(want.nullable) => "column ${place} (${column.table}.${column.name}) may be null, and is read as a value that can't be"
    ]
      ++ wantFaults (place + 1) columns wants
  | _, _, _ => ["the statement's columns and the reader's differ in number"]

def Select.faults (select: Select) (schema: Schema) (holes: List Kind): List Text :=
  let scope := select.scope schema
  [if (schema.table select.from).isNone => "no table ${select.from}"]
    ++ (match select.join with
      | None => []
      | Some join =>
        [if (schema.table join.table).isNone => "no table ${join.table}"]
          ++ nameFaults scope join.left
          ++ nameFaults scope join.right)
    ++ select.items.flatMap (match
      | Plain name =>
        nameFaults scope name
          ++ [
            if select.group.isSome
              && !(select.group == Some name) => "column ${name} must be the group's column or inside sum()"
          ]
      | Sum name =>
        nameFaults scope name ++ [if !(kindOf scope name == Some Whole) => "sum(${name}) needs a whole number"])
    ++ select.tests.flatMap (check =>
      nameFaults scope check.column ++ [if !(check.op == "=" || check.op == ">=") => "no comparison ${check.op}"])
    ++ holeFaults scope 1 select.tests holes
    ++ (match select.group with
      | None => []
      | Some name => nameFaults scope name)
    ++ (match select.order with
      | None => []
      | Some name =>
        nameFaults scope name
          ++ [
            if kindOf scope name
              == Some
                  Words => "order by ${name}: the order of text is the database's collation, which the pretend database doesn't know"
          ])

def writeFaults (schema: Schema) (table: Text) (columns: List Text) (holes: List Kind): List Text :=
  let scope := schema.columnsOf table
  [if (schema.table table).isNone => "no table ${table}"]
    ++ columns.flatMap (nameFaults scope)
    ++ holeFaults scope 1 (columns.map (column => { column, op = "=" })) holes
    ++ (scope.filter (column => !(column.nullable) && !(columns.contains column.name))).map (column =>
      "column ${column.name} can't be null and is given no value")

--| What is wrong with a statement, in words: a table or column the schema
--| lacks, a hole given the wrong kind of value, a column read as the wrong
--| kind or as never null when it may be. Empty when nothing is.
def Statement.faults (schema: Schema) (text: Text) (holes: List Kind) (wants: List Want): List Text :=
  match Statement.parse text with
    | None => ["not a statement this library reads"]
    | Some (Query select) =>
      (match select.faults schema holes with
        | [] => wantFaults 1 (select.columns schema) wants
        | found => found)
    | Some (Insert table columns) => writeFaults schema table columns holes
    | Some (Update table set key) =>
      holeFaults (schema.columnsOf table) 1 [{ column = set, op = "=" }, { column = key, op = "=" }] holes
        ++ nameFaults (schema.columnsOf table) set
        ++ nameFaults (schema.columnsOf table) key

-- The pretend database: the meaning given to a parsed statement

--| Each table's rows, a row's cells in the order of the schema's columns.
--| A table is a bag: nothing here removes duplicates.
type Db = { tables: List (Text, List (List Cell)) }

type Problem =
  | Taken (constraint: Text)
  | Missing (constraint: Text)
  | Refused (why: Text)

def Db.rowsOf (db: Db) (table: Text): List (List Cell) := (db.tables.lookup table).getOr []

def cellAt (scope: List Column) (row: List Cell) (name: Text): Cell :=
  match (scope.zip row).find (pair => pair.fst.answers name) with
    | Some pair => pair.snd
    | None => Null

--| SQL's `=` as a `where` or `on` uses it: a null on either side is "unknown",
--| and an unknown row is dropped. The subset has no `not` or `or`, the two
--| places where unknown and false differ.
def Cell.same: Cell → Cell → Bool
  | Null, _ => False
  | _, Null => False
  | left, right => left == right

def cellTest (op: Text): (cell: Cell) → (value: Cell) → Bool
  | N cell, N value => if op == ">=" then value ≤ cell else cell == value
  | cell, value => op == "=" && cell.same value

--| `order by`, ascending, nulls last as Postgres has them. Only whole
--| numbers are ordered: the order of text is the database's collation.
def Cell.before: Cell → Cell → Bool
  | N left, N right => left ≤ right
  | _, Null => True
  | _, _ => False

--| The joined rows that pass every test, before ordering and choosing columns.
def Select.matching (select: Select) (schema: Schema) (db: Db) (holes: List Cell): List (List Cell) :=
  let scope := select.scope schema
  let joined := match select.join with
    | None => db.rowsOf select.from
    | Some join => (db.rowsOf select.from).flatMap (row =>
      let hits := (db.rowsOf join.table).filter (other =>
        (cellAt scope (row ++ other) join.left).same (cellAt scope (row ++ other) join.right))
      if hits.isEmpty && join.outer then [row ++ (schema.columnsOf join.table).map (_ => Null)]
      else hits.map (other => row ++ other))
  joined.filter (row =>
    (select.tests.zip holes).all (pair => cellTest pair.fst.op (cellAt scope row pair.fst.column) pair.snd))

def distinct: (cells: List Cell) → List Cell
  | [] => []
  | [cell, ..rest] => [cell, ..(distinct rest).filter (other => !(other == cell))]

def total: (cells: List Cell) → Cell
  | [] => Null
  | [N number, ..rest] =>
    match total rest with
      | N more => N (number + more)
      | _ => N number
  | [_, ..rest] => total rest

--| A `select`'s rows. Without `order by` SQL promises no order, so the
--| pretend database gives the rows backwards: a test that leans on the order
--| rows went in fails here instead of in service.
def Select.run (select: Select) (schema: Schema) (db: Db) (holes: List Cell): List (List Cell) :=
  let scope := select.scope schema
  let found := select.matching schema db holes
  let rows := match select.order with
    | Some name => found.sortWith (left right => (cellAt scope left name).before (cellAt scope right name))
    | None => found.reverse
  match select.group with
    | None => rows.map (row =>
      select.items.map (match
        | Plain name => cellAt scope row name
        | Sum _ => Null))
    | Some group => (distinct (rows.map (row => cellAt scope row group))).map (key =>
      let members := rows.filter (row => cellAt scope row group == key)
      select.items.map (match
        | Plain _ => key
        | Sum name => total (members.map (row => cellAt scope row name))))

def Db.insert (db: Db) (schema: Schema) (table: Text) (columns: List Text) (holes: List Cell): Result Db Problem :=
  let scope := schema.columnsOf table
  let row := scope.map (column => ((columns.zip holes).lookup column.name).getOr Null)
  let fact := (schema.table table).getOr { name = table, columns = [], unique = [], references = [] }
  let taken :=
    fact.unique.find (name => (db.rowsOf table).any (other => (cellAt scope other name).same (cellAt scope row name)))
  let missing := fact.references.find (reference =>
    !(cellAt scope row reference.fst == Null)
      && (!((db.rowsOf reference.snd).any (other =>
        (cellAt (schema.columnsOf reference.snd) other "id").same (cellAt scope row reference.fst)))))
  match taken with
    | Some name => Err (Taken "${table}_${name}_key")
    | None =>
      match missing with
        | Some reference => Err (Missing "${table}_${reference.fst}_fkey")
        | None =>
          Ok { tables = db.tables.map (entry => if entry.fst == table then (table, entry.snd ++ [row]) else entry) }

def Db.update (db: Db) (schema: Schema) (table set key: Text) (value wanted: Cell): Db :=
  let scope := schema.columnsOf table
  {
    tables = db.tables.map (entry =>
      if entry.fst == table then
        (
          table,
          entry.snd.map (row =>
            if (cellAt scope row key).same wanted then
              (scope.zip row).map (pair => if pair.fst.name == set then value else pair.snd)
            else row)
        )
      else entry)
  }

--| Runs a statement's text: the database afterwards, and the rows it gave.
def Db.run (db: Db) (schema: Schema) (text: Text) (holes: List Cell): Result (Db, List (List Cell)) Problem :=
  match Statement.parse text with
    | None => Err (Refused "not a statement this library reads")
    | Some (Query select) => Ok (db, select.run schema db holes)
    | Some (Insert table columns) => (db.insert schema table columns holes).map (after => (after, []))
    | Some (Update table set key) =>
      match holes with
        | [value, wanted] => Ok (db.update schema table set key value wanted, [])
        | _ => Err (Refused "an update takes two values")

-- Typed holes and typed rows

--| How a value fills a statement's holes, and the kind of each.
type Writer (a: Type) = { kinds: List Kind, write: a → List Cell }

def Write.nat: Writer Nat := { kinds = [Whole], write = number => [N number] }
def Write.text: Writer Text := { kinds = [Words], write = text => [T text] }
def Write.flag: Writer Bool := { kinds = [Flag], write = flag => [B flag] }
def Write.nothing: Writer () := { kinds = [], write = _ => [] }

def Writer.orNull (writer: Writer a): Writer (Option a) := {
  kinds = writer.kinds,
  write = match
    | Some inner => writer.write inner
    | None => writer.kinds.map (_ => Null)
}

def Writer.and (first: Writer a) (second: Writer b): Writer (a, b) :=
  { kinds = first.kinds ++ second.kinds, write = pair => first.write pair.fst ++ second.write pair.snd }

--| How a row's cells are read, and what it expects of each column.
type Reader (a: Type) = { wants: List Want, read: List Cell → Option a }

def Read.nat: Reader Nat := { wants = [{ kind = Whole, nullable = False }], read = match some | [N number] => number }

def Read.text: Reader Text := { wants = [{ kind = Words, nullable = False }], read = match some | [T text] => text }

def Read.flag: Reader Bool := { wants = [{ kind = Flag, nullable = False }], read = match some | [B flag] => flag }

def Read.nothing: Reader () := { wants = [], read = _ => Some () }

def Reader.orNull (reader: Reader a): Reader (Option a) := {
  wants = reader.wants.map (want => { want | nullable = True }),
  read = cells => if cells.all (cell => cell == Null) then Some None else (reader.read cells).map Some
}

def Reader.and (first: Reader a) (second: Reader b): Reader (a, b) := {
  wants = first.wants ++ second.wants,
  read = cells =>
    (first.read (cells.take first.wants.length)).flatMap (left =>
      (second.read (cells.drop first.wants.length)).map (right => (left, right)))
}

def Reader.map (reader: Reader a) (change: a → b): Reader b :=
  { wants = reader.wants, read = cells => (reader.read cells).map change }

--| A statement with the types of its holes and of its rows.
type Prepared (args: Type) (row: Type) = {
  text: Text,
  args: Writer args,
  row: Reader row
}

def Prepared.faults (prepared: Prepared args row) (schema: Schema): List Text :=
  Statement.faults schema prepared.text prepared.args.kinds prepared.row.wants

def Db.query (db: Db) (schema: Schema) (prepared: Prepared args row) (given: args): Result (List row) Problem :=
  (db.run schema prepared.text (prepared.args.write given)).flatMap (answer =>
    match List.allSome (answer.snd.map prepared.row.read) with
      | Some rows => Ok rows
      | None => Err (Refused "a row doesn't fit its reader"))

def Db.execute (db: Db) (schema: Schema) (prepared: Prepared args ()) (given: args): Result Db Problem :=
  (db.run schema prepared.text (prepared.args.write given)).map .fst

-- Part 2: what the service's author writes

type Parcel = {
  id: Nat,
  tracking: Text,
  owner: Text,
  grams: Nat,
  courier: Option Nat,
  delivered: Bool
}
type Courier = { id: Nat, name: Text }
type Event = { parcel: Nat, kind: Text }

-- What a command would write from the migrations.
def Schema.current: Schema := {
  tables = [
    {
      name = "parcels",
      columns = [
        { table = "parcels", name = "id", kind = Whole, nullable = False },
        { table = "parcels", name = "tracking", kind = Words, nullable = False },
        { table = "parcels", name = "owner", kind = Words, nullable = False },
        { table = "parcels", name = "grams", kind = Whole, nullable = False },
        { table = "parcels", name = "courier", kind = Whole, nullable = True },
        { table = "parcels", name = "delivered", kind = Flag, nullable = False }
      ],
      unique = ["id", "tracking"],
      references = [("courier", "couriers")]
    },
    {
      name = "couriers",
      columns = [
        { table = "couriers", name = "id", kind = Whole, nullable = False },
        { table = "couriers", name = "name", kind = Words, nullable = False }
      ],
      unique = ["id"],
      references = []
    },
    {
      name = "events",
      columns = [
        { table = "events", name = "parcel", kind = Whole, nullable = False },
        { table = "events", name = "kind", kind = Words, nullable = False }
      ],
      unique = [],
      references = [("parcel", "parcels")]
    }
  ]
}

def Parcel.reader: Reader Parcel :=
  Read.nat.and Read.text
    |> .and Read.text
    |> .and Read.nat
    |> .and Read.nat.orNull
    |> .and Read.flag
    |> .map (cells =>
      {
        id = cells.fst.fst.fst.fst.fst,
        tracking = cells.fst.fst.fst.fst.snd,
        owner = cells.fst.fst.fst.snd,
        grams = cells.fst.fst.snd,
        courier = cells.fst.snd,
        delivered = cells.snd
      })

def Parcel.writer: Writer Parcel :=
  (Write.nat.and Write.text |> .and Write.text |> .and Write.nat |> .and Write.nat.orNull |> .and Write.flag)
    |> (writer =>
      {
        kinds = writer.kinds,
        write = (parcel: Parcel) =>
          writer.write (
            ((((parcel.id, parcel.tracking), parcel.owner), parcel.grams), parcel.courier),
            parcel.delivered
          )
      })

def byId: Prepared Nat Parcel := {
  text = "select id, tracking, owner, grams, courier, delivered from parcels where id = ?",
  args = Write.nat,
  row = Parcel.reader
}

def heavyOf: Prepared (Text, Nat) Parcel := {
  text = "select id, tracking, owner, grams, courier, delivered from parcels where owner = ? and grams >= ? order by grams",
  args = Write.text.and Write.nat,
  row = Parcel.reader
}

def carried: Prepared () (Text, Text) := {
  text = "select tracking, name from parcels join couriers on courier = couriers.id order by parcels.id",
  args = Write.nothing,
  row = Read.text.and Read.text
}

def everyParcel: Prepared () (Text, Option Text) := {
  text = "select tracking, name from parcels left join couriers on courier = couriers.id order by parcels.id",
  args = Write.nothing,
  row = Read.text.and Read.text.orNull
}

def gramsByOwner: Prepared () (Text, Nat) :=
  { text = "select owner, sum(grams) from parcels group by owner", args = Write.nothing, row = Read.text.and Read.nat }

def book: Prepared Parcel () := {
  text = "insert into parcels (id, tracking, owner, grams, courier, delivered) values (?, ?, ?, ?, ?, ?)",
  args = Parcel.writer,
  row = Read.nothing
}

def markDelivered: Prepared (Bool, Nat) () :=
  { text = "update parcels set delivered = ? where id = ?", args = Write.flag.and Write.nat, row = Read.nothing }

def addEvent: Prepared (Nat, Text) () :=
  { text = "insert into events (parcel, kind) values (?, ?)", args = Write.nat.and Write.text, row = Read.nothing }

-- One line a statement: its text, holes and reader fit the schema.
theorem byIdFits: byId.faults Schema.current = [] := byDecision
theorem heavyOfFits: heavyOf.faults Schema.current = [] := byDecision
theorem carriedFits: carried.faults Schema.current = [] := byDecision
theorem everyParcelFits: everyParcel.faults Schema.current = [] := byDecision
theorem gramsByOwnerFits: gramsByOwner.faults Schema.current = [] := byDecision
theorem bookFits: book.faults Schema.current = [] := byDecision
theorem markDeliveredFits: markDelivered.faults Schema.current = [] := byDecision
theorem addEventFits: addEvent.faults Schema.current = [] := byDecision

--| Both writes or neither: a refusal gives back no database, so the caller
--| still holds the one from before.
def deliver (db: Db) (id: Nat): Result Db Problem :=
  let marked <- db.execute Schema.current markDelivered (True, id)
  marked.execute Schema.current addEvent (id, "delivered")

def depot: Db := {
  tables = [
    ("couriers", [[N 7, T "Swift"], [N 8, T "Hare"]]),
    (
      "parcels",
      [
        [N 1, T "SW1", T "ada", N 1200, N 7, B False],
        [N 2, T "SW2", T "ada", N 20, Null, B False],
        [N 3, T "SW3", T "bob", N 500, N 7, B False]
      ]
    ),
    ("events", [])
  ]
}

def tea: Parcel := { id = 4, tracking = "SW4", owner = "cy", grams = 300, courier = None, delivered = False }

test "1: a parcel by id" := (depot.query Schema.current byId 3).map (rows => rows.map .tracking) == Ok ["SW3"]

test "2: ada's parcels of at least 100 grams, by weight" :=
  (depot.query Schema.current heavyOf ("ada", 100)).map (rows => rows.map .id) == Ok [1]

test "3: inner join" := depot.query Schema.current carried () == Ok [("SW1", "Swift"), ("SW3", "Swift")]

test "4: left join" :=
  depot.query Schema.current everyParcel () == Ok [("SW1", Some "Swift"), ("SW2", None), ("SW3", Some "Swift")]

-- No order is asked for, so none is promised: the pretend database answers backwards.
test "5: total grams for each owner" := depot.query Schema.current gramsByOwner () == Ok [("bob", 500), ("ada", 1220)]

test "6: booking" :=
  (depot.execute Schema.current book tea).isOk
    && (depot.execute Schema.current book { tea | tracking = "SW1" }).map (_ => ())
      == Err (Taken "parcels_tracking_key")
    && (depot.execute Schema.current book { tea | courier = Some 9 }).map (_ => ())
      == Err (Missing "parcels_courier_fkey")

test "7: delivered with its event" :=
  ((deliver depot 1).flatMap (after => after.query Schema.current byId 1)).map (rows => rows.map .delivered)
    == Ok [True]
    && (deliver depot 1).map (after => after.rowsOf "events") == Ok [[N 1, T "delivered"]]

test "7: no such parcel, so no event either" := (deliver depot 9).map (_ => ()) == Err (Missing "events_parcel_fkey")

-- What the author would want to be sure of: the owner's list holds only the
-- owner's parcels, on every database.

def heavySelect: Select := {
  items = [Plain "id", Plain "tracking", Plain "owner", Plain "grams", Plain "courier", Plain "delivered"],
  from = "parcels",
  join = None,
  tests = [{ column = "owner", op = "=" }, { column = "grams", op = ">=" }],
  group = None,
  order = Some "grams"
}

--| The text of `heavyOf` is this statement: the parser runs in the checker.
theorem heavyOfParsed: Statement.parse heavyOf.text = Some (Query heavySelect) := byComputing

theorem sameWords ∀ (cell: Cell) (owner: Text) (holds: cellTest "=" cell (T owner) = True): cell = T owner :=
  match cell with | T text => DecEq.sound holds

--| Every row `heavyOf`'s statement keeps, on any database and for any owner
--| and weight, has that owner in its `owner` column.
theorem heavyOnlyOwners ∀ (db: Db) (owner: Text) (least: Nat) (row: List Cell)
    (found: row ∈ heavySelect.matching Schema.current db [T owner, N least]):
    cellAt (heavySelect.scope Schema.current) row "owner" = T owner :=
  let passes := (List.memFilter (db.rowsOf "parcels") _ found).right
  sameWords _ owner (Bool.andLeft passes)

--| Running `heavyOf`'s text is running that statement, and leaves the
--| database as it was, whatever the database and the values.
theorem heavyOfRuns ∀ (db: Db) (holes: List Cell):
    db.run Schema.current heavyOf.text holes = Ok (db, heavySelect.run Schema.current db holes) :=
  byComputing

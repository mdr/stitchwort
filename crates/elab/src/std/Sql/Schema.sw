--| A column as the database has it. `made` says the database numbers
--| it and refuses a number that is given: `generated always as identity`.
--| `filled` says that it has a default, which a row gets that leaves the
--| column out: only a column a program leaves over is judged by it
--| ([`Sql.Described.withLeftOver`]).
type Sql.Schema.Column = {
  name: Text,
  kind: Sql.Kind,
  nullable: Bool,
  made: Bool := False,
  filled: Bool := False
}

--| A foreign key as the database has it: `column` holds a value of the
--| table `target`'s column `key`.
type Sql.Schema.Reference = { column: Text, target: Text, key: Text }

--| A table as the database has it: its columns, its primary key's
--| columns, the columns of each unique constraint, its foreign keys, and
--| the text of each check, as the database shows it (`CHECK ((grams >
--| 0))`). The checks are for a reader, and nothing compares them, but for
--| one that lists the words of a column ([`Sql.Schema.Table.wordFaults`]).
--| `leftOver` are columns that have been taken out of `columns`, since the
--| program that is compared leaves them to older versions of itself
--| ([`Sql.Schema.leaving`]); a schema file has none.
type Sql.Schema.Table = {
  name: Text,
  columns: List Sql.Schema.Column,
  key: List Text,
  unique: List (List Text),
  references: List Sql.Schema.Reference,
  checks: List Text := [],
  leftOver: List Text := []
}

--| A migration a schema was made by: its number, its file's name, and
--| the hash of its text as the database computes it (SHA-256 of the
--| UTF-8 bytes, in hex).
type Sql.Schema.Migration = { number: Nat, file: Text, hash: Text }

--| A database's tables, as data. A program's table values are compared
--| with it by [`Sql.Table.faults`]; where a schema comes from (written by
--| hand, or by a tool from the migrations) is not this library's to say.
--| `migrations` are the files a tool made it from, for [`Sql.verify`] to
--| compare with what a live database says it has run; a schema written
--| by hand has none, and then nothing is compared.
type Sql.Schema = {
  tables: List Sql.Schema.Table,
  migrations: List Sql.Schema.Migration := []
}

--| The words that a check of the column lists, if that is all the check
--| does: `check (role in ('owner', 'reader'))`, on a `text` or a `varchar`
--| column. The database shows the first as `CHECK ((role = ANY
--| (ARRAY['owner'::text, 'reader'::text])))`, and in other ways for a
--| `varchar`, for a list of one word, and after a restore from a dump
--| ([`Sql.CheckText.read`]). Any other check is `None`.
def Sql.Schema.wordsOf (column check: Text): Option (List Text) :=
  let (name, words) <- (Sql.CheckText.read check).flatMap .listed
  if name == column then Some words else None

--| How the words of a column's type ([`Spelling.stored`]) differ from those
--| that the schema's checks of the column list ([`Sql.Schema.wordsOf`]). A
--| word the check lacks would be refused by the database when it is
--| written, and one the type lacks couldn't be read. Nothing is said where
--| the type takes every text, or no check lists words.
def Sql.Schema.Table.wordFaults (shape: Sql.Schema.Table) (field: Sql.Field row): List Text := match field.words () with
  | [] => []
  | words =>
    let place := "${shape.name}.${field.name}"
    shape.checks.filterMap (Sql.Schema.wordsOf field.name)
      |> .flatMap (listed =>
        (words.filter (word => word ∉ listed)).map (word =>
          "${place}: the schema's check refuses ${Show.quoteText word}, a word of the type here: add it to the check in a migration")
          ++ (listed.filter (word => word ∉ words)).map (word =>
            "${place}: the schema's check takes ${Show.quoteText word}, which is no word of the type here: a row with it couldn't be read"))

--| How one column of a table value differs from the schema's table;
--| `made` is whether the table value declares it as numbered by the
--| database.
def Sql.Schema.Table.fieldFaults (shape: Sql.Schema.Table) (made: Bool) (field: Sql.Field row): List Text :=
  match shape.columns.find (.name == field.name) with
    | None => [
      if field.name ∈ shape.leftOver then
        "${shape.name}.${field.name} is left over, and is among the table's columns too: take out the one or the other"
      else "${shape.name} has no column ${field.name} in the schema"
    ]
    | Some column => [
      ..shape.wordFaults field,
      if column.kind
        != field.kind => "${shape.name}.${field.name} is ${column.kind.name} in the schema and ${field.kind.name} here",
      if column.nullable
        && !field.nullable => "${shape.name}.${field.name} may be null in the schema, so its type here must be an Option",
      if !column.nullable
        && field.nullable => "${shape.name}.${field.name} is never null in the schema and an Option here",
      if column.made
        && !made => "${shape.name}.${field.name} is numbered by the database in the schema (identity always): declare it with `made` here, or an insert that gives its number is refused",
      if !column.made
        && made => "${shape.name}.${field.name} is `made` here and not numbered by the database in the schema: an add, which leaves it out, would not be given a number"
    ]

--| A constraint's columns, for a message.
def Sql.Schema.listed (columns: List Text): Text := "(${columns.joinWith ", "})"

--| How a table value differs from a schema's table of the same name.
--| When one column here is not in the schema and one of the schema's, of
--| the same kind, is not here, they are named together as a likely
--| rename.
def Sql.Schema.Table.faults (shape: Sql.Schema.Table) (schema: Sql.Schema) (table: Sql.Table db row): List Text :=
  let names := table.columns.map .name
  let pointing :=
    [ for other in schema.tables,
          reference in other.references,
          if reference.target == shape.name =>
      (other.name, reference.column, reference.key) ]
  let listed := table.referredBy.map (referrer => (referrer.table, referrer.column, referrer.key))
  let mine: List Sql.Schema.Reference :=
    table.references.map (reference => { column = reference.column, target = reference.target, key = reference.key })
  let gone := table.columns.filter (field => !(shape.columns.any (.name == field.name)))
  let unread := shape.columns.filter (column => column.name ∉ names)
  let differing: List Text := match gone, unread with
    | [field], [column] =>
      if field.kind == column.kind then
        [
          "${shape.name}.${field.name} is not in the schema, and the schema's ${shape.name}.${column.name} is not among the table's columns: was ${field.name} renamed to ${column.name}?",
          ..(table.columns.filter (.name != field.name)).flatMap (field =>
            shape.fieldFaults (table.isMade field.name) field)
        ]
      else
        table.columns.flatMap (field => shape.fieldFaults (table.isMade field.name) field)
          ++ ["the schema's column ${shape.name}.${column.name} is not among the table's columns"]
    | _, _ =>
      table.columns.flatMap (field => shape.fieldFaults (table.isMade field.name) field)
        ++ unread.map (column => "the schema's column ${shape.name}.${column.name} is not among the table's columns")
  [
    ..differing,
    if names.uniqueDecEq != names => "${shape.name} lists a column twice",
    if table.key.columns
      != shape.key => "the key of ${shape.name} is ${Sql.Schema.listed shape.key} in the schema and ${Sql.Schema.listed table.key.columns} here",
    if table.key.fields.any .nullable => "the key of ${shape.name} has a column that may be null here",
    for columns in table.unique.map .columns, if columns ∉ shape.unique => "${shape.name} ${Sql.Schema.listed columns} is unique here and not in the schema",
    for columns in shape.unique, if columns ∉ table.unique.map .columns => "${shape.name} ${Sql.Schema.listed columns} is unique in the schema and not here",
    for reference in mine, if reference ∉ shape.references => "${shape.name}.${reference.column} refers to ${reference.target}.${reference.key} here and not in the schema",
    for reference in shape.references, if reference ∉ mine => "${shape.name}.${reference.column} refers to ${reference.target}.${reference.key} in the schema and not here",
    for (from, column, key) in pointing, if (
      from,
      column,
      key
    ) ∉ listed => "${from}.${column} refers to ${shape.name}.${key} in the schema and is not in its referredBy",
    for (from, column, key) in listed, if (
      from,
      column,
      key
    ) ∉ pointing => "the referredBy of ${shape.name} lists ${from}.${column} as referring to ${shape.name}.${key}, which the schema doesn't have"
  ]

--| The ways the table's description and the schema differ, in words:
--| a missing table or column, a column of another kind, one that may be
--| null on one side only or numbered by the database on one side only,
--| a column called otherwise than its field ([`Sql.Table.misnamed`]),
--| a column whose check lists other words than its type has
--| ([`Sql.Schema.Table.wordFaults`]),
--| a key, unique constraint or reference that only
--| one side has, and a reference to this table that its `referredBy`
--| leaves out or has pointing at another column (which would let the
--| model delete a row a database wouldn't). Empty when they agree, so a theorem that
--| `table.faults schema = []`, proved by `byDecision`, stops the build
--| when a description falls behind, and the error shows the list.
def Sql.Table.faults (table: Sql.Table db row) (schema: Sql.Schema): List Text :=
  match schema.tables.find (.name == table.name) with
    | None => ["the schema has no table ${table.name}", ..table.misnamed]
    | Some shape => table.misnamed ++ shape.faults schema table

--| A table of any row type as [`Sql.overPostgres`] is given it, to compare
--| with the schema when the service starts: its name, and its
--| [`Sql.Table.faults`], the names of its rules ([`Sql.Table.withCheck`]), and
--| each column whose type has words of its own, with them ([`Spelling`]).
--| Written `Jobs.table.described`, so that tables of
--| different records can be in one list. `leftOver` are the columns of the
--| database's that only older versions of the program use
--| ([`Sql.Described.withLeftOver`]).
type Sql.Described = {
  name: Text,
  faults: Sql.Schema → List Text,
  checks: List Text := [],
  spelled: List (Text, List Text) := [],
  leftOver: List Text := []
}

--| The table, to be compared with a schema: `tables := [Jobs.table.described,
--| Charges.table.described]`.
def Sql.Table.described (table: Sql.Table db row): Sql.Described := {
  name = table.name,
  faults = table.faults,
  checks = table.checks.map .name,
  spelled = (table.columns.map (field => (field.name, field.words ()))).filter (column => !column.snd.isEmpty)
}

--| The schema without the column `name` of the table `table`, as a program
--| that leaves it over is compared with it: the column is the table's
--| `leftOver`, and the unique constraints that it is in are gone
--| ([`Sql.Schema.leftOverFaults`] judges them). A key and a reference stay, so
--| a program that leaves such a column over still has their faults.
def Sql.Schema.leaving (schema: Sql.Schema) (table name: Text): Sql.Schema := { schema |
  tables = schema.tables.map (shape =>
    if shape.name != table then shape
    else
      { shape |
        columns = shape.columns.filter (.name != name),
        unique = shape.unique.filter (names => name ∉ names),
        leftOver = [name, ..shape.leftOver]
      })
}

--| Why a program can't leave the column `name` of the table `table` over to
--| versions of itself that read it as an `a`, by the schema, in words.
def Sql.Schema.leftOverFaults (schema: Sql.Schema) (table name: Text) (a: Type) [auto stored: Sql.Stored a]:
    List Text :=
  let place := "${table}.${name}"
  match schema.tables.find (.name == table) with
    | None => [] -- the table's own fault says it
    | Some shape =>
      match shape.columns.find (.name == name) with
        | None => [
          "${place} is said to be left over, and the schema has no such column: if a migration has dropped it, take its `.withLeftOver` out; the columns of ${table} are ${(shape.columns.map .name).joinWith ", "}"
        ]
        | Some column => [
          if column.kind
            != stored.kind => "${place} is left over, and is ${column.kind.name} in the schema and ${stored.kind.name} in the versions that still use it",
          if column.nullable
            && !stored.nullable => "${place} is left over, and may be null in the schema: a row that this program adds has a null there, which the versions that still use it can't read (a 500). Let a migration keep it `not null`, with a default that they can read; if they do take a null, its type here is an Option",
          if !column.nullable
            && stored.nullable => "${place} is left over, and is never null in the schema: a null that the versions that still use it write there would be refused. Let a migration `drop not null`; if they write none, its type here is no Option",
          if !column.nullable
            && !column.filled
            && !column.made => "${place} is left over, must be given, and has no default: every row that this program adds would be refused. Give it a default by a migration (`alter table ${table} alter column ${name} set default …`), one that the versions that still use it can read",
          for names in shape.unique, if name ∈ names
            && !(column.nullable
              && !column.filled) => "${place} is left over, and ${Sql.Schema.listed names} is unique: a row that this program adds has the column's default there, and is refused where another has the same. Leave such a column over only where it may be null and has no default"
        ]

--| The table, in a program that no longer uses the column `name`, which the
--| database still has for older versions of the program that run beside it:
--|
--|     [Customers.table.described |> .withLeftOver "name" Text, Jobs.table.described]
--|
--| It is the middle stage of removing or renaming a column of a service that
--| can't stop: an older version still reads and writes the column, this one
--| doesn't, and once no older version runs a migration drops it. `a` is the
--| type that the older version's record has for it, an `Option` where a null
--| was allowed.
--|
--| [`Sql.Schema.faults`] then has nothing against the column's being in the
--| schema, and asks of it what both versions need:
--|
--| - it is there, so a misspelt name is a fault, and so is one that a
--|   migration has dropped since;
--| - a row that this program adds, which leaves it out, is accepted: it may
--|   be null, or has a default, and is in no unique constraint unless each
--|   such row has a null there, which clashes with none;
--| - the older version can go on: the column has the kind it reads, and may be
--|   null just if `a` is an `Option`. Whether it can make sense of the
--|   *default* is not seen from here, nor whether a check of the database's
--|   takes the default: the program's start names the checks that no table
--|   declares.
--|
--| [`Sql.overPostgres`] asks the live database the same of its default when
--| the program starts, and lets it run on beside the migration that drops the
--| column. A column in the table's key, or with a reference, can't be left
--| over: the program's model would be wrong about it.
--|
--| SQL that the program has as text is checked against the schema it names.
--| Name the one without the columns that are left over, `Sql.Checked
--| (Schema.current.asUsedBy Tables.all) …` ([`Sql.Schema.asUsedBy`]), and a
--| text with such a column in it is an error now, not when it is dropped.
def Sql.Described.withLeftOver (table: Sql.Described) (name: Text) (a: Type) [auto stored: Sql.Stored a]:
    Sql.Described :=
  { table |
    faults = schema => schema.leftOverFaults table.name name a ++ table.faults (schema.leaving table.name name),
    leftOver = [name, ..table.leftOver]
  }

--| The schema without the columns that the program's tables leave over
--| ([`Sql.Described.withLeftOver`]): what its live database is compared with.
--| It is also the schema to check SQL texts against ([`Sql.Checked`]), so that
--| none names a column that is to be dropped:
--|
--|     -- … the program's own `Schema.current` and `Tables`
--|     def Schema.used: Sql.Schema := Schema.current.asUsedBy Tables.all
--|
--| With nothing left over it has the same tables and columns.
def Sql.Schema.asUsedBy (schema: Sql.Schema) (tables: List Sql.Described): Sql.Schema :=
  tables.foldLeft schema (schema table =>
    table.leftOver.foldLeft schema (schema name => schema.leaving table.name name))

--| The tables of the schema that no table of the list is for, by name.
def Sql.Schema.unlisted (schema: Sql.Schema) (tables: List Sql.Described): List Text :=
  schema.tables.map .name |> .filter (name => !(tables.any (.name == name)))

--| Every way the program's tables and the schema differ, in words: each listed
--| table's [`Sql.Table.faults`], and each table of the schema that the list
--| leaves out. So one theorem is enough for a service, and a table that is
--| added later and forgotten in the list stops the build:
--|
--|     -- … the program's own `Schema.current` and `Tables`
--|     theorem tablesFit: Schema.current.faults Tables.all = [] := byDecision
--|
--| `Tables.all` is the list that [`Sql.overPostgres`] is given, `[Jobs.table.described,
--| Charges.table.described]`. A program that leaves a table to others on purpose
--| states the `faults` of each of its own instead.
def Sql.Schema.faults (schema: Sql.Schema) (tables: List Sql.Described): List Text :=
  tables.flatMap (.faults schema)
    ++ (schema.unlisted tables).map (name =>
      "the schema's table ${name} is not in the program's list of tables: add its `.described`")

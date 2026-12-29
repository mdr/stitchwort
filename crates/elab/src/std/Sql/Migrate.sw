import Sql.Kind (TextKind, IntegerKind, InstantKind)
import Sql.Migrate.Mode (Plain, Quoted, Named, Tagging, Dollar, InLine, InBlock)
import Postgres.Failure (SignInRejected, StatementRefused, Lost)
import Sql.Migrate.Hold (EveryRow, NewRows, NoRow)

--| `Sql.Migrate`: a database's schema kept as numbered SQL files, the
--| migrations, which are the truth; a schema file written from them for
--| the compiler to compare with the program's tables; and the running of
--| those files on a live database, each once.
--|
--| **The files.** `migrations/0001_parcels.sql`, `0002_sender.sql`, …:
--| a number, an underscore, a name, `.sql`. They run in the order of
--| their numbers. A file holds SQL statements ended by `;`.
--|
--| **The schema file.** [`Sql.Migrate.schemaOf`] makes an empty
--| database on a server, runs every migration on it, reads the
--| catalogue (tables, columns, types, which may be null, keys, unique
--| constraints, references, checks), drops the database and writes a
--| Stitchwort file holding a [`Sql.Schema`]. What the schema type can't
--| say (a trigger, a type the library has no kind for, a reference that
--| cascades) is written in the file as a comment and reported: never
--| dropped in silence. For a check that a table can declare, the line that
--| declares it ([`Sql.Table.withCheck`]) is a comment there too. The program's tables are compared with the file
--| when the program is checked: `theorem tablesFit:
--| Schema.current.faults Tables.all = [] := byDecision`, for the list of
--| them that [`Sql.overPostgres`] is given ([`Sql.Schema.faults`]).
--|
--| **A live database.** [`Sql.Migrate.apply`] records each file it has
--| run in the table `stitchwort_migrations`, with a hash of its text, and
--| runs only the files not yet recorded. A recorded file whose text has
--| changed, or is gone, or a new file numbered before a recorded one, is
--| refused and nothing runs. One runner works at a time: it takes an
--| advisory lock, and a second runner is told so and stops. Each file
--| runs in a transaction of its own with its record, so a file that
--| fails leaves nothing behind and is not recorded. A statement
--| PostgreSQL won't run in a transaction (`create index concurrently`)
--| must be alone in its file; it is run outside one and recorded after,
--| so a failure between the two leaves it done and not recorded, and
--| says so.
--|
--| **A file may take as long as it needs.** `apply` puts no limit on a
--| statement, whatever `replyWithin` the connection has: a limit would
--| give up on a file that the server then finishes. It looks after the
--| connection instead ([`Sql.Migrate.waiting`]), so a server that has
--| gone is still noticed. A statement that waits for a lock another
--| program holds waits as long as that; `set local lock_timeout = '5s'`
--| at the start of a file makes it fail instead.
--|
--| **What a failure says.** Whoever runs migrations wrote them, so a
--| failure here holds the server's own sentences
--| ([`Sql.Migrate.inFull`]), which elsewhere are kept back because they
--| can quote a row's values. Show it to that person: not to a client of
--| a service.

--| A migration: its number, its file's name, and the file's text.
type Sql.Migration = { number: Nat, file: Text, text: Text }

--| The number a migration file's name starts with: `0002_sender.sql` is
--| 2. `None` for a name that isn't digits, an underscore, a name and
--| `.sql`.
def Sql.Migration.numbered (file: Text): Option Nat :=
  let (digits, rest) := file.toList.span .isAsciiDigit
  if file.endsWith ".sql" && (rest.take 1) == ['_'] && 5 < rest.length then (Text.fromList digits).toNat else None

--| Where a reader of a migration's text is: in plain SQL, in a quoted
--| text or a quoted name, reading what may be a dollar quote's tag, in a
--| dollar quote, or in a comment (block comments nest).
type Sql.Migrate.Mode =
  | Plain
  | Quoted
  | Named
  | Tagging (tag: List Char)
  | Dollar (closing: List Char)
  | InLine
  | InBlock (depth: Nat)

--| A text being split into statements: the statements done, latest
--| first; the one being read, its characters latest first; whether it has
--| anything but spaces; the character before; and the mode.
type Sql.Migrate.Split = {
  done: List Text,
  current: List Char,
  substance: Bool,
  before: Char,
  mode: Sql.Migrate.Mode
}

--| The split with the statement being read ended.
def Sql.Migrate.Split.ended (split: Sql.Migrate.Split): Sql.Migrate.Split := {
  done = if split.substance then [(Text.fromList split.current.reverse).trim, ..split.done] else split.done,
  current = [],
  substance = False,
  before = ' ',
  mode = Plain
}

--| Read one more character of plain SQL: a `;` ends the statement, and
--| a quote, a `$` or a comment's second character changes the mode.
def Sql.Migrate.Split.plain (split: Sql.Migrate.Split) (char: Char): Sql.Migrate.Split :=
  let kept := { split | current = [char, ..split.current], before = char }
  if char == ';' then split.ended
  else if char == '-' && split.before == '-' then
    { split | current = split.current.drop 1, before = ' ', mode = InLine }
  else if char == '*' && split.before == '/' then
    { split | current = split.current.drop 1, before = ' ', mode = InBlock 1 }
  else if char == '\'' then { kept | substance = True, mode = Quoted }
  else if char == '"' then { kept | substance = True, mode = Named }
  else if char == '$' then { kept | substance = True, mode = Tagging [] }
  else { kept | substance = split.substance || !(char.isWhitespace || char == '-' || char == '/') }

--| Read one more character. Comments are left out of the statements; a
--| `;` ends one only in plain SQL.
def Sql.Migrate.Split.step (split: Sql.Migrate.Split) (char: Char): Sql.Migrate.Split :=
  let kept := { split | current = [char, ..split.current], before = char }
  match split.mode with
    | Plain => split.plain char
    | Quoted => if char == '\'' then { kept | mode = Plain } else kept
    | Named => if char == '"' then { kept | mode = Plain } else kept
    | Tagging tag =>
      if char == '$' then { kept | mode = Dollar (['$', ..tag] ++ ['$']) }
      else if char.isAsciiLetter || char == '_' || (char.isAsciiDigit && !tag.isEmpty) then
        { kept | mode = Tagging [char, ..tag] }
      else { split | mode = Plain }.plain char
    | Dollar closing =>
      if char == '$' && Text.startsWithChars closing kept.current then { kept | mode = Plain } else kept
    | InLine => if char == '\n' then { split | current = [' ', ..split.current], mode = Plain } else split
    | InBlock depth =>
      if char == '/' && split.before == '*' then
        (match depth with
          | Succ (Succ less) => { split | before = ' ', mode = InBlock (Succ less) }
          | _ => { split | current = [' ', ..split.current], before = ' ', mode = Plain })
      else if char == '*' && split.before == '/' then { split | before = ' ', mode = InBlock (depth + 1) }
      else { split | before = char }

--| A migration's statements, in order, without their `;` and without
--| comments. Quoted texts and names, and dollar-quoted bodies (`$$ … $$`,
--| `$body$ … $body$`), are kept whole, with any `;` in them.
--|
--| A text quoted with backslash escapes (`E'it\'s'`) is not understood:
--| write `'it''s'`.
def Sql.Migration.statements (text: Text): List Text :=
  let start: Sql.Migrate.Split := { done = [], current = [], substance = False, before = ' ', mode = Plain }
  (text.toList.foldLeft start Sql.Migrate.Split.step).ended.done.reverse

--| A statement's first words, in lower case.
def Sql.Migrate.opening (statement: Text): List Text := statement.toAsciiLower.words.take 4

--| Whether PostgreSQL refuses to run the statement inside a transaction:
--| an index made, dropped or rebuilt `concurrently`, `vacuum`, and
--| making or dropping a database.
def Sql.Migrate.aloneOnly (statement: Text): Bool :=
  let words := Sql.Migrate.opening statement
  ("concurrently" ∈ words && (words.take 1 == ["create"] || words.take 1 == ["drop"] || words.take 1 == ["reindex"]))
    || words.take 1 == ["vacuum"]
    || words.take 2 == ["create", "database"]
    || words.take 2 == ["drop", "database"]

--| Whether the statement opens or ends a transaction itself, which a
--| migration may not: the runner makes the transaction.
def Sql.Migrate.ownTransaction (statement: Text): Bool :=
  (Sql.Migrate.opening statement).take 1 ∈ [["begin"], ["commit"], ["rollback"], ["start"], ["end"], ["abort"]]

--| Whether the statement runs a body that may commit for itself: `do` and
--| `call`. PostgreSQL lets the body `commit` when the statement is the
--| first of its file, and what it committed stays though a later
--| statement fails.
def Sql.Migrate.mayCommit (statement: Text): Bool := match Sql.Migrate.opening statement with
  | [first, .._] => first == "call" || first == "do" || first.startsWith "do\$"
  | [] => False

--| How a migration is to be run: its statements in one transaction, or
--| one statement outside any.
type Sql.Migrate.Run = {
  migration: Sql.Migration,
  statements: List Text,
  alone: Bool
}

--| How to run a migration, or why it can't be: it is empty, it opens or
--| ends a transaction itself, or it puts a statement that can't be in a
--| transaction beside others.
def Sql.Migration.run (migration: Sql.Migration): Result Sql.Migrate.Run Text :=
  let statements := Sql.Migration.statements migration.text
  match statements.find Sql.Migrate.ownTransaction, statements.find Sql.Migrate.aloneOnly with
    | Some own, _ =>
      Err
        "${migration.file}: `${(Sql.Migrate.opening own).take 1 |> .joinWith " "}` is not for a migration: each file is run in a transaction the runner makes"
    | None, Some alone =>
      if statements.length == 1 then Ok { migration, statements, alone = True }
      else
        Err
          "${migration.file}: `${(Sql.Migrate.opening alone).joinWith " "} …` can't run inside a transaction, so it must be the only statement of its file"
    | None, None =>
      if statements.isEmpty then Err "${migration.file}: no statement in it"
      else Ok { migration, statements, alone = False }

--| A migration a database says it has run.
type Sql.Migrate.Recorded = { number: Nat, file: Text, hash: Text }

--| The migrations still to run, given the files (each with its text's
--| hash) and what the database has recorded; or why nothing may run: a
--| recorded file is gone or renamed, its text has changed, a new file is
--| numbered before a recorded one, or two files share a number.
def Sql.Migrate.pending (files: List (Sql.Migration, Text)) (recorded: List Sql.Migrate.Recorded):
    Result (List Sql.Migration) Text :=
  let sorted := files.sortOn .fst.number
  let last := (recorded.map .number).foldLeft 0 Nat.max
  let problems: List Text := [
    for (one, other) in sorted.zipWithNext, if one.fst.number
      == other.fst.number => "${one.fst.file} and ${other.fst.file} have the same number",
    for record in recorded, if !(sorted.any
      (.fst.number == record.number)) => "${record.file} was run on this database and its file is gone",
    for (migration, _) in sorted, record in recorded, if record.number == migration.number
      && record.file
        != migration.file => "migration ${record.number} was run on this database as ${record.file}, and its file is now ${migration.file}",
    for (migration, hash) in sorted, record in recorded, if record.number == migration.number
      && record.file == migration.file
      && record.hash
        != hash => "${migration.file} was run on this database with another text (its hash then ${record.hash}, now ${hash}): a migration that has run is never changed; write a new one",
    for (migration, _) in sorted, if migration.number < last
      && !(recorded.any
        (.number
          == migration.number)) => "${migration.file} is new and numbered before a migration that has run (${last}): number it after"
  ]
  match problems with
    | [] => Ok ((sorted.map .fst).filter (migration => !(recorded.any (.number == migration.number))))
    | _ => Err (problems.joinWith "\n")

--| What the catalogue of a database holds, as the rows of the queries of
--| [`Sql.Migrate.catalogueQueries`], in their order.
type Sql.Migrate.Catalogue = {
  relations: List (List (Option Text)),
  columns: List (List (Option Text)),
  constraints: List (List (Option Text)),
  indexes: List (List (Option Text)),
  triggers: List (List (Option Text))
}

--| The table the runner keeps its record in.
def Sql.Migrate.recordTable: Text := "stitchwort_migrations"

--| In SQL, whether the column `a` whose type is `t` is never null: by its
--| own `not null`, or by its type's, which a domain can have, or that of
--| the domain it is made from, and so on down.
-- A domain over a `not null` domain has no `typnotnull` of its own.
def Sql.Migrate.neverNull: Text :=
  "(a.attnotnull or (with recursive under(needed, base) as (select t.typnotnull, t.typbasetype union all select b.typnotnull, b.typbasetype from under join pg_type b on b.oid = under.base) select bool_or(needed) from under))"

--| In SQL, the statements after which the type `t` of the column `a` lets
--| it be null: one for the type, if it is a domain with a `not null` of
--| its own, and one for each such domain it is made from. Null if there is
--| none.
def Sql.Migrate.neverNullBy: Text :=
  "(with recursive under(oid, needed, base) as (select t.oid, t.typnotnull, t.typbasetype union all select b.oid, b.typnotnull, b.typbasetype from under join pg_type b on b.oid = under.base) select string_agg('alter domain ' || format_type(oid, null) || ' drop not null', '; ' order by oid) from under where needed)"

--| The queries that read the catalogue of the schema `public`: tables
--| and other relations; columns in their order; constraints with their
--| columns; unique indexes, with the columns that are in their key (not
--| those they only `include`) and any nondeterministic collation they
--| compare by; triggers. Whether a column is never null is `true`,
--| `false`, or, where its type makes it so, what would undo that
--| ([`Sql.Migrate.neverNullBy`]). A column with no default of its own
--| has its type's, if that has one, as a domain can. Each is sorted by name, so the
--| answer doesn't depend on the order things were made in. A partition is
--| a relation of the kind `partition`, and a reference to a partitioned
--| table is one constraint, without the one PostgreSQL adds for each
--| partition. A relation's last cell names the tables it inherits from,
--| and a generated column's identity is `s`, stored, or `v`, virtual.
def Sql.Migrate.catalogueQueries: List Text := [
  "select c.relname, case when c.relispartition and c.relkind in ('r', 'p') then 'partition' else c.relkind::text end, coalesce((select string_agg(p.relname, ',' order by p.relname) from pg_inherits i join pg_class p on p.oid = i.inhparent where i.inhrelid = c.oid and not c.relispartition), '') from pg_class c join pg_namespace n on n.oid = c.relnamespace where n.nspname = 'public' and c.relkind in ('r', 'v', 'm', 'p', 'f') and c.relname <> 'stitchwort_migrations' order by c.relname",
  "select c.relname, a.attname, a.atttypid::text, format_type(a.atttypid, a.atttypmod), coalesce(${Sql.Migrate.neverNullBy}, a.attnotnull::text), a.attidentity::text || a.attgenerated::text, coalesce((select pg_get_expr(d.adbin, d.adrelid) from pg_attrdef d where d.adrelid = a.attrelid and d.adnum = a.attnum), t.typdefault, '') from pg_attribute a join pg_type t on t.oid = a.atttypid join pg_class c on c.oid = a.attrelid join pg_namespace n on n.oid = c.relnamespace where n.nspname = 'public' and c.relkind in ('r', 'p') and a.attnum > 0 and not a.attisdropped and c.relname <> 'stitchwort_migrations' order by c.relname, a.attnum",
  "select r.relname, con.conname, con.contype::text, coalesce((select string_agg(a.attname, ',' order by k.ord) from unnest(con.conkey) with ordinality as k(num, ord) join pg_attribute a on a.attrelid = con.conrelid and a.attnum = k.num), ''), coalesce(f.relname, ''), coalesce((select string_agg(a.attname, ',' order by k.ord) from unnest(con.confkey) with ordinality as k(num, ord) join pg_attribute a on a.attrelid = con.confrelid and a.attnum = k.num), ''), con.confdeltype::text, con.confupdtype::text, con.condeferrable::text, pg_get_constraintdef(con.oid) from pg_constraint con join pg_class r on r.oid = con.conrelid join pg_namespace n on n.oid = r.relnamespace left join pg_class f on f.oid = con.confrelid where n.nspname = 'public' and (con.conparentid = 0 or f.oid is null or not f.relispartition) and r.relname <> 'stitchwort_migrations' order by r.relname, con.contype, 4, con.conname",
  "select r.relname, i.relname, coalesce((select string_agg(a.attname, ',' order by k.ord) from unnest(ix.indkey::int2[]) with ordinality as k(num, ord) join pg_attribute a on a.attrelid = ix.indrelid and a.attnum = k.num where k.ord <= ix.indnkeyatts), ''), (ix.indpred is not null or ix.indexprs is not null)::text, exists (select 1 from pg_constraint con where con.conindid = ix.indexrelid)::text, ix.indnullsnotdistinct::text, ix.indisvalid::text, coalesce((select string_agg(o.collname, ',') from unnest(ix.indcollation::oid[]) as l(id) join pg_collation o on o.oid = l.id where not o.collisdeterministic), '') from pg_index ix join pg_class i on i.oid = ix.indexrelid join pg_class r on r.oid = ix.indrelid join pg_namespace n on n.oid = r.relnamespace where n.nspname = 'public' and ix.indisunique and r.relname <> 'stitchwort_migrations' order by r.relname, 3, i.relname",
  "select r.relname, t.tgname from pg_trigger t join pg_class r on r.oid = t.tgrelid join pg_namespace n on n.oid = r.relnamespace where n.nspname = 'public' and not t.tgisinternal and r.relname <> 'stitchwort_migrations' order by r.relname, t.tgname"
]

--| A schema read from a catalogue, and what the catalogue holds that the
--| schema can't say, in words. `unmet` names the columns, as
--| `table.column`, that the schema leaves out and a new row must give
--| ([`Sql.Migrate.Catalogue.unmet`]), and `byDomain` those of them that a
--| domain keeps from being null, each with the statements that change it.
--| `narrowed` are the stops of a service's start for the columns of a type
--| narrower than their kind ([`Sql.Migrate.narrowed`]). `suggested` says how
--| a program can declare the checks it can keep too
--| ([`Sql.Schema.Table.suggestion`]).
type Sql.Migrate.Read = {
  schema: Sql.Schema,
  unsaid: List Text,
  unmet: List Text,
  byDomain: List (Text, Text),
  narrowed: List Text := [],
  suggested: List Text := []
}

--| The kind of a column whose type has this number, if the library has
--| one for it.
def Sql.Migrate.kindOf (number: Text): Option Sql.Kind := Sql.Kind.all.find (.takes (number.toNat.getOr 0))

--| Whether a type, as the catalogue shows it, holds all that `kind`, the
--| kind it is read as, does: the kind's own type, and for text a `varchar`
--| with no length as well.
-- https://www.postgresql.org/docs/18/datatype-character.html: "If character
-- varying (or varchar) is used without length specifier, the type accepts
-- strings of any length."
def Sql.Migrate.holdsAll (kind: Sql.Kind) (shown: Text): Bool :=
  shown == kind.catalogued || kind == TextKind && shown == "character varying"

--| The stop of a service's start ([`Sql.verify`]) for a column whose type,
--| as the database shows it, holds less than its kind: `integer`,
--| `varchar(20)`, `timestamptz(3)`. The schema command says it too, before
--| there is a service.
def Sql.Migrate.narrowed (table column shown: Text) (kind: Sql.Kind): Option Text :=
  if Sql.Migrate.holdsAll kind shown then None
  else
    Some
      "${table}.${column} is ${shown} in the database, narrower than the schema's ${kind.name}: a value the model holds would be ${if kind == InstantKind then "rounded" else "refused"} there\n  `alter table ${table} alter column ${column} type ${kind.catalogued}`"

--| What to use in place of a type the library has no kind for, by the
--| type's number, where there is an answer.
def Sql.Migrate.instead: (number: Text) → Text
  | "1114" => " (it doesn't say which moment it is, only what a clock showed: make it `timestamptz`, an `Instant`)"
  | _ => ""

--| A list of names as the catalogue queries give it.
def Sql.Migrate.names (joined: Text): List Text := if joined == "" then [] else (joined.split ',').toList

--| What a foreign key does when the row it points at goes or changes,
--| when that is more than refuse.
def Sql.Migrate.action: (code: Text) → Option Text := match some
  | "c" => "cascade"
  | "n" => "set null"
  | "d" => "set default"

--| What one constraint adds to its table, and what of it can't be said.
type Sql.Migrate.Part = {
  key: List Text,
  unique: List (List Text),
  references: List Sql.Schema.Reference,
  checks: List Text,
  unsaid: List Text
}

--| Which rows PostgreSQL holds to a check, a foreign key or a `not null`: every one;
--| those written since it was made, for one made `not valid`; or none,
--| for one that is `not enforced`.
type Sql.Migrate.Hold = | EveryRow | NewRows | NoRow

--| Which rows a constraint holds, by its text, and that text without what
--| says so.
-- `pg_get_constraintdef` writes these last, after any `deferrable`, and at
-- most one of them (PostgreSQL's ruleutils.c). The column that says a
-- constraint is enforced, `conenforced`, is new in PostgreSQL 18, and
-- naming it would fail on an older server.
def Sql.Migrate.hold (shown: Text): (Sql.Migrate.Hold, Text) :=
  match shown.stripSuffix " NOT ENFORCED", shown.stripSuffix " NOT VALID" with
    | Some rule, _ => (NoRow, rule)
    | None, Some rule => (NewRows, rule)
    | None, None => (EveryRow, shown)

--| A check, a foreign key or a `not null` that doesn't hold every row: its
--| name, what it is (`check`, `reference` or `not null constraint`), the
--| columns it is on, the rows it holds, its text without what says so, and
--| the reference if it is one of one column.
type Sql.Migrate.Loose = {
  constraint: Text,
  what: Text,
  columns: List Text,
  hold: Sql.Migrate.Hold,
  rule: Text,
  reference: Option Sql.Schema.Reference
}

--| Why a reference or a `not null` of `table` that doesn't hold every row
--| stops a service whose schema has it, and what can be done: the lines under the one that
--| names it, from the schema command and at a service's start.
def Sql.Migrate.Loose.why (loose: Sql.Migrate.Loose) (table: Text): Text :=
  let change := "`alter table ${table}"
  if loose.hold == NoRow then
    "\n  it refuses nothing, so a row that points at nothing, which the model refuses, would be saved. ${change} alter constraint ${loose.constraint} enforced`, in a migration, makes the database keep it, once no row points at nothing"
  else if loose.what == "not null constraint" then
    "\n  it was made `not valid`: a new row is held to it, but one from before may have a null there, which the program can't read. ${change} validate constraint ${loose.constraint}`, in a migration, looks at them all, and fails while one is null"
  else
    "\n  it was made `not valid`: a new row is held to it, but one from before may point at nothing, and what is proved of the rows that point is false of it. ${change} validate constraint ${loose.constraint}`, in a migration, looks at them all, and fails while one points at nothing"

--| What the schema command says of a check, a reference or a `not null`
--| that doesn't hold every row. One that holds none is not in the schema.
def Sql.Migrate.Loose.said (loose: Sql.Migrate.Loose) (table: Text): Text :=
  let begins := "${table}: the ${loose.what} ${loose.constraint} is"
  match loose.hold, loose.what with
    | NoRow, "check" =>
      "${begins} not enforced, and is left out: ${loose.rule}\n  it refuses nothing. To have it kept, drop it and add it again without `not enforced`, in a migration"
    | NoRow, _ => "${begins} not enforced, and is left out: ${loose.rule}${loose.why table}"
    | _, "check" =>
      "${begins} not valid for the rows from before it: ${loose.rule}\n  ${Sql.Migrate.oldRows table loose.constraint}"
    | _, _ =>
      "${begins} not valid for the rows from before it: ${loose.rule}\n  a service stops at its start for it${loose.why table}"

--| What a check that is `not valid` does to a row from before it, and what
--| can be done, on one line.
def Sql.Migrate.oldRows (table constraint: Text): Text :=
  "a row from before may break it, and then any change to that row that leaves it so fails (a 500) and saves nothing. `alter table ${table} validate constraint ${constraint}`, in a migration, looks at them all, and fails while one breaks it"

--| Why an exclusion constraint stops a service, and what can be done:
--| lines of their own under the one that names it, which alone is what
--| [`Sql.Verify.Report.allowing`] compares.
def Sql.Migrate.unknownRule: Text :=
  "\n  the model doesn't know this rule: it saves rows the database refuses. Either keep the rule in a transaction that reads before it writes, prove it with `Sql.keeps`, and drop the constraint; or accept this line by name (`accepted`), and then a write the constraint refuses fails (a 500) and saves nothing"

--| Why a trigger stops a service, and what can be done, as
--| [`Sql.Migrate.unknownRule`] says it of a constraint.
def Sql.Migrate.unknownTrigger: Text :=
  "\n  the model doesn't know what it does: a trigger can refuse a write, change or drop the row, or write other rows. Either do its work in the program and drop it; or, if it only writes tables the program doesn't know (an audit, say), accept this line by name (`accepted`)"

--| What one constraint's row says.
def Sql.Migrate.part (name: Text): (row: List (Option Text)) → Sql.Migrate.Part
  | [
      _,
      Some constraint,
      Some kind,
      Some own,
      Some target,
      Some theirs,
      Some onDelete,
      Some onUpdate,
      Some deferrable,
      Some shown
    ] => {
    key = if kind == "p" then Sql.Migrate.names own else [],
    unique = [if kind == "u" => Sql.Migrate.names own],
    references = match kind, Sql.Migrate.names own, Sql.Migrate.names theirs with
      | "f", [column], [key] => [{ column, target, key }]
      | _, _, _ => [],
    checks = [if kind == "c" => (Sql.Migrate.hold shown).snd],
    unsaid = [
      if kind == "f"
        && (Sql.Migrate.names own).length
          != 1 => "${name}: the reference ${constraint} is over several columns: ${shown}\n  the model has references of one column only: a row the model saves would be refused where it points at nothing. Refer by one column; or accept this line, and then such a write fails (a 500) and saves nothing",
      if kind == "x" => "${name}: the constraint ${constraint}: ${shown}${Sql.Migrate.unknownRule}",
      if kind == "t" => "${name}: the constraint ${constraint}: ${shown}${Sql.Migrate.unknownTrigger}",
      if deferrable
        == "true" => "${name}: the constraint ${constraint} is deferrable\n  it may be judged only when the transaction is committed, too late for the program to be told of a clash. `alter table ${name} alter constraint ${constraint} not deferrable` for a reference; make any other again without `deferrable`",
      for what in (Sql.Migrate.action onDelete).toList, if kind
        == "f" => "${name}: the reference ${constraint} is `on delete ${what}`, where the library's model refuses the delete\n  make the reference again without it, and let the program delete or change the rows itself, in one transaction",
      for what in (Sql.Migrate.action onUpdate).toList, if kind
        == "f" => "${name}: the reference ${constraint} is `on update ${what}`, where the library's model refuses the change\n  make the reference again without it, and let the program change the rows itself, in one transaction"
    ]
  }
  | _ =>
    { key = [], unique = [], references = [], checks = [], unsaid = ["${name}: a constraint's row was not understood"] }

--| Whether a column's last two cells (its identity, `a`, `d` or empty, or
--| for a generated column `s`, stored, or `v`, virtual; and its default's
--| text) say the database numbers it and refuses a
--| number that is given: `generated always as identity` only.
def Sql.Migrate.isMade: (numbering: List (Option Text)) → Bool := matches | [Some "a", .._]

--| Whether the last two cells of a column that is not made say that the
--| database gives it a value when a new row leaves it out: a default, its
--| own or its type's, or `generated by default as identity`.
def Sql.Migrate.isFilled: (numbering: List (Option Text)) → Bool := matches
  | [Some "d", .._] => True
  | [Some "", Some default] => default != ""

--| What is said of a column the database numbers only when no number is
--| given: `generated by default as identity`, and a default that draws
--| from a sequence (`serial`). The schema doesn't count them as made,
--| since a number given for one is accepted, and then the sequence can
--| make that number again.
def Sql.Migrate.numbered (table column: Text): (numbering: List (Option Text)) → List Text
  | [Some "d", .._] => [
    "${table}.${column} is `generated by default as identity`: the database numbers a row only when no number is given, so the schema has it as a column the program gives; make it `generated always` for the library to leave the number to the database"
  ]
  | [_, Some default] => [
    if default.startsWith
        "nextval(" => "${table}.${column} takes its default from a sequence (`serial`): the schema has it as a column the program gives; make it `generated always as identity` for the library to leave the number to the database"
  ]
  | _ => []

--| Whether a column whose type the library has no kind for must be given
--| all the same: it may not be null, and its last two cells (its
--| identity and its default's text) say that nothing fills it in.
def Sql.Migrate.mustBeGiven (notNull: Text): (numbering: List (Option Text)) → Bool := matches
  | [Some "", Some ""] => notNull != "false"

--| The columns, as `table.column`, that the library has no kind for and
--| a new row must give. The library's inserts can't name such a column,
--| so the database refuses every one of them.
def Sql.Migrate.Catalogue.unmet (catalogue: Sql.Migrate.Catalogue): List Text :=
  catalogue.columns.flatMap (match
    | [Some table, Some column, Some number, _, Some notNull, ..numbering] =>
      [if (Sql.Migrate.kindOf number).isNone && Sql.Migrate.mustBeGiven notNull numbering => "${table}.${column}"]
    | _ => [])

--| The columns of [`Sql.Migrate.Catalogue.unmet`] that a domain keeps from
--| being null, each with the statements that change the domain.
def Sql.Migrate.Catalogue.byDomain (catalogue: Sql.Migrate.Catalogue): List (Text, Text) :=
  catalogue.columns.filterMap (match
    | [Some table, Some column, _, _, Some notNull, .._] =>
      if "${table}.${column}" ∈ catalogue.unmet ∧ notNull ≠ "true" then Some ("${table}.${column}", notNull) else None
    | _ => None)

--| The checks, the foreign keys and the `not null`s of the table `name`
--| that don't hold every row.
-- A `not null` is a row of `pg_constraint` (`contype` `n`) since PostgreSQL
-- 18, which is also the first to let one be `not valid`; `attnotnull` is
-- true of its column all the same.
def Sql.Migrate.Catalogue.loose (catalogue: Sql.Migrate.Catalogue) (name: Text): List Sql.Migrate.Loose :=
  catalogue.constraints.flatMap (match
    | [Some table, Some constraint, Some kind, Some own, Some target, Some theirs, _, _, _, Some shown] =>
      let (hold, rule) := Sql.Migrate.hold shown
      let reference: Option Sql.Schema.Reference := match kind, Sql.Migrate.names own, Sql.Migrate.names theirs with
        | "f", [column], [key] => Some { column, target, key }
        | _, _, _ => None
      [
        if table == name && hold != EveryRow && kind ∈ ["c", "f", "n"] => {
          constraint,
          what = match kind with
            | "c" => "check"
            | "f" => "reference"
            | _ => "not null constraint",
          columns = Sql.Migrate.names own,
          hold,
          rule,
          reference
        }
      ]
    | _ => [])

--| One table of the schema, and what the catalogue says of it that the
--| schema can't. A check or a reference the database doesn't enforce is in
--| neither: it refuses nothing and does nothing
--| ([`Sql.Migrate.Catalogue.loose`] has it).
def Sql.Migrate.Catalogue.table (catalogue: Sql.Migrate.Catalogue) (name: Text): (Sql.Schema.Table, List Text) :=
  let mine := (rows: List (List (Option Text))) => rows.filter (.head == Some (Some name))
  let columns := (mine catalogue.columns).map (match
    | [_, Some column, Some number, Some shown, Some notNull, ..numbering] =>
      (match Sql.Migrate.kindOf number with
        | Some kind => (
          Some {
            name = column,
            kind,
            nullable = notNull == "false",
            made = Sql.Migrate.isMade numbering,
            filled = Sql.Migrate.isFilled numbering
          },
          [
            if !(Sql.Migrate.holdsAll kind
                shown) => "${name}.${column} is ${shown}, read as ${kind.name}: what ${shown} holds less than ${kind.name} is not in the schema",
            ..Sql.Migrate.numbered name column numbering
          ]
        )
        | None =>
          let refused :=
            if Sql.Migrate.mustBeGiven notNull numbering then
              ", and since it must be given and has no default, every insert the library sends would be refused"
            else ""
          (
            None,
            [
              "${name}.${column} is ${shown}, a type the library has no kind for${Sql.Migrate.instead number}: the column is left out${refused}"
            ]
          ))
    | _ => (None, ["${name}: a column's row was not understood"]))
  let enforced := (mine catalogue.constraints).filter (row =>
    !(row.last.any (match
      | Some shown => (Sql.Migrate.hold shown).fst == NoRow
      | None => False)))
  let constraints := enforced.map (Sql.Migrate.part name)
  let indexes := (mine catalogue.indexes).map (match
    | [_, Some index, Some own, Some special, Some constrained, Some nullsEqual, Some valid, ..loose] => (
      [if special != "true" && constrained != "true" && valid == "true" => Sql.Migrate.names own],
      [
        if special
          == "true" => "${name}: the unique index ${index} is partial or over an expression\n  the model can't say this rule: it saves rows the database refuses. Either keep the rule in a transaction that reads before it writes, and drop the index; or accept this line, and then a write the index refuses fails (a 500) and saves nothing",
        if nullsEqual
          == "true" => "${name}: the unique index ${index} is `nulls not distinct`, where the library's model lets nulls repeat\n  make it again without `nulls not distinct`; or accept this line, and then a second null fails (a 500) and saves nothing",
        if valid
          != "true" => "${name}: the unique index ${index} is invalid (a build that failed): drop it and make it again",
        for collation in loose.filterMap (cell => cell), if collation
          != "" => "${name}: the unique index ${index} compares by the collation ${collation}, which is nondeterministic: it takes texts for equal that the model holds apart, so it refuses rows the model saves\n  make the index again with a deterministic collation (`collate \"C\"`)"
      ]
    )
    | _ => ([], ["${name}: an index's row was not understood"]))
  let triggers := (mine catalogue.triggers).map (match
    | [_, Some trigger] => "${name}: the trigger ${trigger}${Sql.Migrate.unknownTrigger}"
    | _ => "${name}: a trigger's row was not understood")
  (
    {
      name,
      columns = columns.filterMap .fst,
      key = constraints.flatMap .key,
      unique = constraints.flatMap .unique ++ indexes.flatMap .fst,
      references = constraints.flatMap .references,
      checks = constraints.flatMap .checks
    },
    columns.flatMap .snd ++ constraints.flatMap .unsaid ++ indexes.flatMap .snd ++ triggers
  )

--| The columns, as (table, column, stored), that the database computes
--| from the row's others.
def Sql.Migrate.Catalogue.generated (catalogue: Sql.Migrate.Catalogue): List (Text, Text, Bool) :=
  catalogue.columns.filterMap (match some
    | [Some table, Some column, _, _, _, Some "s", .._] => (table, column, True)
    | [Some table, Some column, _, _, _, Some "v", .._] => (table, column, False))

--| Why a generated column is left out of the schema, and what can be done.
def Sql.Migrate.leftOut (table column: Text) (stored: Bool): Text :=
  let ordinary :=
    if stored then "`alter table ${table} alter column ${column} drop expression` in a migration"
    else "in a migration, drop it and add it again without `generated`"
  "${table}.${column} is generated by the database: the column is left out\n  the library's writes give every column of a table, and the database refuses a value for this one. So a program can't read it either: work it out from the columns it is made of. Or make it an ordinary column (${ordinary}) and let the program write it\n  a program that reads it today finds it gone once this file is written again: its table value is refused, since the column is not in the schema"

--| Why a unique constraint or a reference with these generated columns in
--| it stops a service, and what can be done: the lines under the one that
--| names it, here and at a service's start ([`Sql.verify`]).
def Sql.Migrate.overGenerated (columns: List Text): Text :=
  "\n  no table value can say it, since the database generates ${columns.joinWith ", "}, which the schema leaves out, so a service stops at its start for it. Drop it by a migration; or accept that stop by its first line (`accepted`), and then a write it refuses fails (a 500) and saves nothing"

--| What is said of a table whose `key` has these `generated` columns in it,
--| here and at a service's start ([`Sql.verify`]). The schema has the key
--| all the same, as the database does: without it a service that leaves the
--| table alone would stop.
def Sql.Migrate.generatedKey (table: Text) (key generated: List Text): Text :=
  let about := generated.joinWith ", "
  "${table}: the key (${key.joinWith ", "}) has ${about} in it, which the database generates and the schema leaves out: no table value can say this key, so none fits the schema. For a program to use the table, make ${about} an ordinary column by a migration, or make the key of other columns"

--| A table without what it says of its generated `columns`, and that in
--| words: a unique constraint or a reference that one is in. A key that one
--| is in is kept, and said ([`Sql.Migrate.generatedKey`]).
def Sql.Schema.Table.without (table: Sql.Schema.Table) (columns: List Text): (Sql.Schema.Table, List Text) :=
  let holds := (names: List Text) => names.any (name => name ∈ columns)
  let rule := (what: Text) (names: List Text) =>
    let about := names.filter (name => name ∈ columns)
    "${table.name}: ${what} ${about.joinWith ", "}, a generated column, and is left out${Sql.Migrate.overGenerated about}"
  let keyed := table.key.filter (name => name ∈ columns)
  (
    { table |
      unique = table.unique.filter (names => !(holds names)),
      references = table.references.filter (reference => reference.column ∉ columns)
    },
    [
      if !keyed.isEmpty => Sql.Migrate.generatedKey table.name table.key keyed,
      for names in table.unique, if holds names => rule "that (${names.joinWith ", "}) is unique is about" names,
      for reference in table.references, if reference.column ∈ columns => rule
        "the reference to ${reference.target} is from"
        [reference.column]
    ]
  )

--| What is said of a table that inherits from others.
def Sql.Migrate.heir (name: Text) (parents: List Text): Text :=
  let from := parents.joinWith ", "
  let parted := (parents.map (parent => "`alter table ${name} no inherit ${parent}`")).joinWith " and "
  "${name} inherits from ${from}: it is written as a table of its own\n  a read of ${from} gives its rows too, which the model doesn't know, so a service with ${from} in its schema stops at its start. ${parted}, in a migration, parts them, and keeps the tables and their rows"

--| The schema a catalogue holds, with what it can't say. A column the
--| database generates is left out ([`Sql.Migrate.leftOut`]).
def Sql.Migrate.Catalogue.read (catalogue: Sql.Migrate.Catalogue): Sql.Migrate.Read :=
  let isPartition := (table: Option Text) => catalogue.relations.any (.take 2 == [table, Some "partition"])
  let whole := { catalogue | columns = catalogue.columns.filter (row => !(row.head.any isPartition)) }
  let generated := whole.generated
  let given := { whole |
    columns = whole.columns.filter (row =>
      !(generated.any ((table, column, _) => row.take 2 == [Some table, Some column])))
  }
  let relations := catalogue.relations.map (match
    | [Some name, Some "r", Some parents] =>
      (Some name, [if parents != "" => Sql.Migrate.heir name (Sql.Migrate.names parents)])
    | [Some name, Some "r", .._] => (Some name, [])
    | [Some name, Some "p", .._] =>
      (Some name, ["${name} is a partitioned table: it is written as a plain one, without its partitions"])
    -- Named with the table it is a partition of.
    | [Some _, Some "partition", .._] => (None, [])
    | [Some name, Some "v", .._] => (None, ["${name} is a view"])
    | [Some name, Some "m", .._] => (None, ["${name} is a materialized view"])
    | [Some name, Some _, .._] => (None, ["${name} is a foreign table"])
    | _ => (None, ["a relation's row was not understood"]))
  let tables := (relations.filterMap .fst).map (name =>
    let columns := generated.filter (.fst == name)
    let (table, unsaid) := given.table name
    let (table, dropped) := table.without (columns.map ((_, column, _) => column))
    -- A null in a column the schema leaves out is never read.
    let loose := (catalogue.loose name).filter (one =>
      one.what != "not null constraint" || one.columns.all (column => table.columns.any (.name == column)))
    (
      table,
      columns.map ((_, column, stored) => Sql.Migrate.leftOut name column stored)
        ++ dropped
        ++ loose.map (.said name)
        ++ unsaid
    ))
  {
    schema = { tables = tables.map .fst },
    unsaid = relations.flatMap .snd ++ tables.flatMap .snd,
    unmet = whole.unmet,
    byDomain = whole.byDomain,
    narrowed = given.columns.flatMap (match
      | [Some table, Some column, Some number, Some shown, .._] =>
        ((Sql.Migrate.kindOf number).flatMap (Sql.Migrate.narrowed table column shown)).toList
      | _ => []),
    suggested = tables.flatMap ((table, _) => given.suggested table)
  }

--| How a program can declare the table's checks, for each that it can. A
--| check the database doesn't enforce is not one of them.
def Sql.Migrate.Catalogue.suggested (catalogue: Sql.Migrate.Catalogue) (table: Sql.Schema.Table): List Text :=
  catalogue.constraints.flatMap (match
    | [Some name, Some constraint, Some "c", _, _, _, _, _, _, Some shown] =>
      let (hold, rule) := Sql.Migrate.hold shown
      if name == table.name && hold != NoRow then (table.suggestion constraint rule).toList else []
    | _ => [])

--| A text as a Stitchwort text literal.
def Sql.Migrate.literal (text: Text): Text := Show.quoteText text

--| A list of texts as a Stitchwort list of literals.
def Sql.Migrate.literals (texts: List Text): Text := "[${(texts.map Sql.Migrate.literal).joinWith ", "}]"

--| A record literal whose lines begin at column `indent`, laid out as the
--| formatter lays it, so that the file is already formatted: on one line if
--| that fits in 120 columns with what comes `after` and no field has several
--| lines, a field to a line otherwise.
def Sql.Migrate.record (indent: Nat) (fields: List Text) (after: Text): Text :=
  let margin := " ".repeat indent
  let together := "${margin}{ ${fields.joinWith ", "} }${after}"
  if together.length ≤ 120 && !(together.contains "\n") then together
  else "${margin}{\n${(fields.map (field => "${margin}  ${field}")).joinWith ",\n"}\n${margin}}${after}"

--| A list of text literals after what `begins` its line, laid out as the
--| formatter lays it: as many on a line as fit in 120 columns, the lines
--| after the first two columns further in than `indent`, the line's own.
def Sql.Migrate.texts (indent: Nat) (begins: Text) (literals: List Text) (after: Text): Text :=
  let margin := " ".repeat (indent + 2)
  let last := literals.length - 1
  let pieces :=
    literals.withIndex.map ((index, literal) => if index == last then "${literal}]${after}" else "${literal},")
  match pieces with
    | [] => "${begins}[]${after}"
    | [first, ..rest] =>
      let (done, line) := rest.foldLeft ([], "${begins}[${first}") ((done, line) piece =>
        if line.length + 1 + piece.length ≤ 120 then (done, "${line} ${piece}")
        else ([line, ..done], "${margin}${piece}"))
      ([line, ..done].reverse).joinWith "\n"

--| A field of a table's record that holds a list, laid out as the formatter
--| lays it: on one line if that fits in 120 columns, and otherwise an item to
--| a line, each written by `item` from the column it begins at and what comes
--| after it.
def Sql.Migrate.listed (field: Text) (items: List a) (item: (indent: Nat) → a → (after: Text) → Text): Text :=
  let together := "${field} = [${(items.map (one => item 0 one "")).joinWith ", "}]"
  -- Six columns before it, and a comma after it.
  if together.length ≤ 113 && !(together.contains "\n") then together
  else
    let last := items.length - 1
    let lines := items.withIndex.map ((index, one) => item 8 one (if index == last then "" else ","))
    "${field} = [\n${lines.joinWith "\n"}\n      ]"

--| A table as a Stitchwort record, indented by four spaces.
def Sql.Schema.Table.source (table: Sql.Schema.Table) (after: Text): Text :=
  let column := (indent: Nat) (column: Sql.Schema.Column) =>
    Sql.Migrate.record indent [
      "name = ${Sql.Migrate.literal column.name}",
      "kind = ${column.kind}",
      "nullable = ${if column.nullable then "True" else "False"}",
      if column.made => "made = True",
      if column.filled => "filled = True"
    ]
  let reference := (indent: Nat) (reference: Sql.Schema.Reference) =>
    Sql.Migrate.record indent [
      "column = ${Sql.Migrate.literal reference.column}",
      "target = ${Sql.Migrate.literal reference.target}",
      "key = ${Sql.Migrate.literal reference.key}"
    ]
  let unique := (indent: Nat) (columns: List Text) =>
    Sql.Migrate.texts indent (" ".repeat indent) (columns.map Sql.Migrate.literal)
  -- The field's margin and the comma after it, which the record writes, count in its lines.
  let texts := (field: Text) (texts: List Text) (ending: Text) =>
    let laid := Sql.Migrate.texts 6 "      ${field} = " (texts.map Sql.Migrate.literal) ending
    laid.slice 6 (laid.length - ending.length)
  Sql.Migrate.record 4
    [
      "name = ${Sql.Migrate.literal table.name}",
      Sql.Migrate.listed "columns" table.columns column,
      texts "key" table.key ",",
      Sql.Migrate.listed "unique" table.unique unique,
      Sql.Migrate.listed "references" table.references reference,
      texts "checks" table.checks ""
    ]
    after

--| The Stitchwort file that holds a schema: `header` lines as comments,
--| what the schema can't say as comments, the lines with which a program can
--| declare the checks as comments, then `def Schema.current`. It is laid out
--| as `stitchwort fmt` lays it, so that formatting a project leaves the file
--| as `schema --check` expects it. Tables are in the order of their names and
--| columns in the order the database has them, so a change to the schema
--| changes few lines but those that say it. `space` is the file's namespace
--| line, if it has one.
def Sql.Migrate.Read.source (read: Sql.Migrate.Read) (space: Option Text) (header: List Text): Text :=
  let unsaid := match read.unsaid with
    | [] => []
    | notes => ["--", "-- In the database and not said below:", ..(notes.flatMap .lines).map (line => "--   ${line}")]
  let suggested := match read.suggested with
    | [] => []
    | lines => [
      "--",
      "-- Checks of the database that the program can have too, on its tables:",
      ..(lines.flatMap .lines).map (line => "--   ${line}")
    ]
  let held := read.schema.tables.flatMap .columns |> .map .kind
  let kinds := Sql.Kind.all.filter (kind => kind ∈ held)
  let lines :=
    header.map (line => "-- ${line}")
      ++ unsaid
      ++ suggested
      ++ (match space with
        | Some name => ["namespace ${name}", ""]
        | None => [])
      ++ [
        "import Std (Bool, Sql)",
        if !kinds.isEmpty => "import Std.Sql.Kind (${(kinds.map (kind => "${kind}")).joinWith ", "})",
        "",
        ..(match read.schema.tables, read.schema.migrations with
          | [], [] => ["def Schema.current: Sql.Schema := { tables = [], migrations = [] }"]
          | tables, migrations => [
            "def Schema.current: Sql.Schema := {",
            ..(if tables.isEmpty then ["  tables = [],"]
               else
                 [
                   "  tables = [",
                   ..(tables.take (tables.length - 1)).map (.source ","),
                   ..tables.last.toList.map (.source ""),
                   "  ],"
                 ]),
            ..Sql.Migrate.madeBy migrations,
            "}"
          ])
      ]
  lines.joinWith "\n" ++ "\n"

--| One migration of a schema file's list, laid out ([`Sql.Migrate.record`]).
def Sql.Migrate.madeByOne (migration: Sql.Schema.Migration) (last: Bool): Text :=
  Sql.Migrate.record 4
    [
      "number = ${migration.number}",
      "file = ${Sql.Migrate.literal migration.file}",
      "hash = ${Sql.Migrate.literal migration.hash}"
    ]
    (if last then "" else ",")

--| The lines of a schema file that say which migrations made it.
def Sql.Migrate.madeBy: (migrations: List Sql.Schema.Migration) → List Text
  | [] => ["  migrations = []"]
  | migrations => ["  migrations = [", (Sql.Migrate.madeByEach migrations).joinWith "\n", "  ]"]

--| Each migration of a schema file's list, laid out.
def Sql.Migrate.madeByEach: (migrations: List Sql.Schema.Migration) → List Text
  | [] => []
  | [one] => [Sql.Migrate.madeByOne one True]
  | [one, ..rest] => [Sql.Migrate.madeByOne one False, ..Sql.Migrate.madeByEach rest]

--| What a database's record says has run on it, in the order of the
--| numbers.
def Sql.Migrate.recorded (connection: Postgres.Connection):
    {Net, Clock} (Result (List Sql.Schema.Migration) Text, Postgres.Connection) :=
  -- `Sql.verify` asks this from a running service, so a failure is in the words that are safe to log.
  match connection.ask
    (Postgres.Query.plain "select number::text, file, hash from stitchwort_migrations order by number") with
    | (Err failure, after) => (Err failure.describe, after)
    | (Ok answer, after) => (
      Ok
        (answer.rows.filterMap (match some
          | [Some number, Some file, Some hash] => { number = number.toNat.getOr 0, file, hash })),
      after
    )

--| The migrations of a folder, in the order of their numbers: every
--| file whose name ends `.sql`. A `.sql` file whose name has no number
--| is an error, so that none is skipped in silence.
def Sql.Migrate.files (folder: Path): {Files} Result (List Sql.Migration) Text := match Files.list folder with
  | Err error => Err "${error}"
  | Ok entries =>
    let found := Result.traverse (entries.filter (.name.endsWith ".sql")) (entry =>
      match Sql.Migration.numbered entry.name, Files.read (folder.child entry.name) with
        | None, _ => Err "${entry.name}: a migration is named with its number first, as 0001_name.sql"
        | _, Err error => Err "${error}"
        | Some number, Ok text => Ok { number, file = entry.name, text })
    found.map (.sortOn .number)

--| The number the runner's advisory lock is taken on: the same for every
--| runner, so that two can't work on one database at once.
def Sql.Migrate.lock: Text := "5718273645001"

--| All the server said of an error: its code and message, where in the
--| statement it was found, and on lines of their own its detail and its
--| hint, if it gave them.
--|
--| The sentences can quote a row's values (`Key (name)=(saw) already
--| exists.`), so this is for the person running migrations, never for a
--| service's answer or its log: that is [`Postgres.Error.describe`].
def Sql.Migrate.inFull (error: Postgres.Error): Text :=
  let place := match error.position with
    | Some character => " (at character ${character} of the statement, counted without comments)"
    | None => ""
  [
        "${error.describe}: ${error.message.reveal}${place}",
        for detail in error.detail.toList => "  detail: ${detail.reveal}",
        for hint in error.hint.toList => "  hint: ${hint.reveal}"
      ].joinWith "\n"

--| A failure for the person running migrations: the server's refusals
--| [in full](Sql.Migrate.inFull), and every other as
--| [`Postgres.Failure.describe`] says it.
def Sql.Migrate.said (failure: Postgres.Failure): Text := match failure with
  | SignInRejected error => "sign-in refused: ${Sql.Migrate.inFull error}"
  | StatementRefused error => Sql.Migrate.inFull error
  | _ => failure.describe

--| Ask one statement, the failure in words for the person running
--| migrations.
def Sql.Migrate.ask (connection: Postgres.Connection) (query: Postgres.Query):
    {Net, Clock} (Result Postgres.Answer Text, Postgres.Connection) :=
  match connection.ask query with
    | (Ok answer, after) => (Ok answer, after)
    | (Err failure, after) => (Err (Sql.Migrate.said failure), after)

--| Each migration with the hash of its text: SHA-256 of its UTF-8 bytes,
--| in hex ([`Crypto.sha256Hex`]). It is what the database itself gives
--| for `encode(sha256(convert_to(text, 'UTF8')), 'hex')`, which is how
--| the hashes were made before this library could hash, so a record
--| written then still matches.
def Sql.Migrate.hashed (migrations: List Sql.Migration): List (Sql.Migration, Text) :=
  migrations.map (migration => (migration, Crypto.sha256Hex migration.text))

--| A statement's first words as it was written, for saying which one is
--| meant: six at most, and no more than 60 characters.
def Sql.Migrate.firstWords (statement: Text): Text :=
  let opening := (statement.words.take 6).joinWith " "
  if opening.length ≤ 60 ∧ statement.words.length ≤ 6 then opening else "${opening.take 60 |> .trim} …"

--| Where in a file run in a transaction the server refused, given the
--| statement's `place` ([`Postgres.Misstep`]): the statement's number and
--| first words, or, after the file's own statements, at its record or at
--| the end. Nothing for a file of one statement refused there, which
--| leaves nothing to ask.
def Sql.Migrate.placed (statements: List Text) (place: Option Nat): Text := match place with
  | None => ""
  | Some index =>
    match List.get statements index with
      | Some statement =>
        if statements.length == 1 then ""
        else " at statement ${index + 1} of ${statements.length}, `${Sql.Migrate.firstWords statement}`"
      | None =>
        if index == statements.length then " as it was being recorded, after all its statements"
        else " at the end, as what its statements did was being saved"

--| Run one migration and record it; `Ok` with a line saying what was
--| done. A file run in a transaction and refused left nothing behind,
--| but for what a `do` or `call` in it committed for itself; if
--| the connection was lost under it, nobody knows, and the record, which
--| is in the same transaction, tells the next `apply`.
def Sql.Migrate.runOne (connection: Postgres.Connection) (run: Sql.Migrate.Run) (hash: Text):
    {Net, Clock} (Result Text Text, Postgres.Connection) :=
  let record: Postgres.Query := {
    text = "insert into stitchwort_migrations (number, file, hash) values ($1, $2, $3)",
    values = [Some run.migration.number.toText, Some run.migration.file, Some hash]
  }
  if run.alone then
    match connection.run (run.statements.map Postgres.Query.plain) with
      | (Err (Lost why), after) => (
        Err
          "${run.migration.file} was sent, outside a transaction, and the connection was lost (${why.describe}): whether it is done is not known, and it is not recorded. Look at the database: if it is done, record it by hand before running again",
        after
      )
      | (Err failure, after) => (
        Err
          "${run.migration.file} failed, outside a transaction, so what it had done stays (an index it was building is left invalid: drop it): ${Sql.Migrate.said failure}",
        after
      )
      | (Ok _, after) =>
        (match after.run [record] with
          | (Ok _, last) => (Ok "${run.migration.file}: run outside a transaction, then recorded", last)
          | (Err failure, last) => (
            Err
              "${run.migration.file} was run, outside a transaction, and could not be recorded: record it by hand before running again: ${Sql.Migrate.said failure}",
            last
          ))
  else
    match connection.runPlacing (run.statements.map Postgres.Query.plain ++ [record]) with
      | (Ok _, after) => (Ok "${run.migration.file}: run and recorded, in one transaction", after)
      | (Err { failure = Lost why, .. }, after) => (
        Err
          "${run.migration.file} was sent, and the connection was lost (${why.describe}): whether it was kept is not known. Run `apply` again: it runs the file only if the database has no record of it",
        after
      )
      | (Err { failure, place }, after) =>
        let kept :=
          if run.statements.any Sql.Migrate.mayCommit then
            "nothing of it was kept, unless a `do` or `call` in it committed for itself (look at the database)"
          else "nothing of it was kept"
        (
          Err
            "${run.migration.file} failed${Sql.Migrate.placed run.statements place}, and ${kept}: ${Sql.Migrate.said failure}",
          after
        )

--| Run migrations in order until one fails; the lines of those done.
def Sql.Migrate.runAll (done: List Text):
    (runs: List (Sql.Migrate.Run, Text))
      → (connection: Postgres.Connection)
      → {Net, Clock} (Result (List Text) Text, Postgres.Connection)
  | [], connection => (Ok done.reverse, connection)
  | [(run, hash), ..rest], connection =>
    match Sql.Migrate.runOne connection run hash with
      | (Ok line, after) => Sql.Migrate.runAll [line, ..done] rest after
      | (Err why, after) => (Err ((done.reverse ++ [why]).joinWith "\n"), after)

--| With the lock held: make the record's table if it isn't there, read
--| it, work out what is still to run, and run it.
def Sql.Migrate.locked (connection: Postgres.Connection) (migrations: List Sql.Migration):
    {Net, Clock} (Result (List Text) Text, Postgres.Connection) :=
  let made :=
    Sql.Migrate.ask connection
      (Postgres.Query.plain
          "create table if not exists stitchwort_migrations (number bigint primary key, file text not null, hash text not null, run_at timestamptz not null default now())")
  match made with
    | (Err why, after) => (Err why, after)
    | (Ok _, ready) =>
      match Sql.Migrate.ask ready
        (Postgres.Query.plain "select number::text, file, hash from stitchwort_migrations order by number") with
        | (Err why, after) => (Err why, after)
        | (Ok answer, read) =>
          let recorded := answer.rows.filterMap (match some
            | [Some number, Some file, Some hash] => { number = number.toNat.getOr 0, file, hash })
          let hashed := Sql.Migrate.hashed migrations
          let plan :=
            let pending <- Sql.Migrate.pending hashed recorded
            Result.traverse
              (hashed.sortOn .fst.number |> .filter ((migration, _) => pending.any (.number == migration.number)))
              ((migration, hash) => migration.run.map (run => (run, hash)))
          match plan with
            | Err why => (Err why, read)
            | Ok runs => Sql.Migrate.runAll [] runs read

--| The connection for running migrations on: an answer may take as long
--| as the statement needs, and every 30 seconds of waiting the connection
--| is tried ([`Postgres.Settings`]'s `probeEvery`), or as often as its
--| settings already say.
def Sql.Migrate.waiting (connection: Postgres.Connection): Postgres.Connection :=
  let settings := connection.settings
  { connection | settings = { settings | probeEvery = Some (settings.probeEvery.getOr (Duration.ofSeconds 30)) } }

--| Run on a live database the migrations it hasn't run, in order, each
--| recorded with its text's hash; the lines say what was done. A file may
--| take as long as it needs, whatever the connection's `replyWithin`; the
--| connection comes back with the settings it had. Nothing
--| runs when a recorded migration's file has changed or gone, when a
--| file can't be run as it is written, or when another runner holds the
--| lock. `Err` can hold the server's own sentences
--| ([`Sql.Migrate.inFull`]): a service that migrates as it starts should
--| not put it in an answer.
def Sql.Migrate.apply (connection: Postgres.Connection) (migrations: List Sql.Migration):
    {Net, Clock} (Result (List Text) Text, Postgres.Connection) :=
  let (outcome, after) := Sql.Migrate.lockedApply (Sql.Migrate.waiting connection) migrations
  (outcome, { after | settings = connection.settings })

--| [`Sql.Migrate.apply`] on a connection that waits: take the lock, run
--| what is to run, give the lock back.
def Sql.Migrate.lockedApply (connection: Postgres.Connection) (migrations: List Sql.Migration):
    {Net, Clock} (Result (List Text) Text, Postgres.Connection) :=
  match Sql.Migrate.ask connection {
    text = "select pg_try_advisory_lock($1::bigint)::text",
    values = [Some Sql.Migrate.lock]
  } with
    | (Err why, after) => (Err why, after)
    | (Ok answer, held) =>
      if answer.rows != [[Some "true"]] then
        (
          Err
            "another runner is migrating this database (it holds the advisory lock ${Sql.Migrate.lock}): nothing was run",
          held
        )
      else
        let (outcome, after) := Sql.Migrate.locked held migrations
        let (_, released) := Sql.Migrate.ask after {
          text = "select pg_advisory_unlock($1::bigint)::text",
          values = [Some Sql.Migrate.lock]
        }
        (outcome, released)

--| Connect, or say which server couldn't be reached and why.
def Sql.Migrate.reach (settings: Postgres.Settings): {Net, Clock, Entropy} Result Postgres.Connection Text :=
  (Postgres.connect settings).mapError (failure =>
    "${settings.address.host}:${settings.address.port}: ${Sql.Migrate.said failure}")

--| Read a database's catalogue.
def Sql.Migrate.catalogue (connection: Postgres.Connection):
    {Net, Clock} (Result Sql.Migrate.Catalogue Text, Postgres.Connection) :=
  match connection.run (Sql.Migrate.catalogueQueries.map Postgres.Query.plain) with
    | (Err failure, after) => (Err (Sql.Migrate.said failure), after)
    | (Ok [relations, columns, constraints, indexes, triggers], after) => (
      Ok {
        relations = relations.rows,
        columns = columns.rows,
        constraints = constraints.rows,
        indexes = indexes.rows,
        triggers = triggers.rows
      },
      after
    )
    | (Ok _, after) => (Err "the catalogue's queries were not each given an answer", after)

--| Make an empty database on the server `settings` reaches, run every
--| migration on it, read its catalogue, and drop it: the schema the
--| migrations make, with what it can't say. `settings.database` is a
--| database to connect to first (`postgres`, say); the scratch database
--| is named from the clock.
def Sql.Migrate.schemaOf (settings: Postgres.Settings) (migrations: List Sql.Migration):
    {Net, Clock, Entropy} Result Sql.Migrate.Read Text :=
  let scratch := "stitchwort_scratch_${(Clock.elapsed ()).toMicros}"
  match Sql.Migrate.reach settings with
    | Err why => Err why
    | Ok server =>
      match Sql.Migrate.ask server (Postgres.Query.plain "create database ${scratch}") with
        | (Err why, after) =>
          let _ := after.close
          Err why
        | (Ok _, made) =>
          let read := match Sql.Migrate.reach { settings | database = scratch } with
            | Err why => Err why
            | Ok empty =>
              (match Sql.Migrate.apply empty migrations with
                | (Err why, after) =>
                  let _ := after.close
                  Err why
                | (Ok _, applied) =>
                  let (catalogue, looked) := Sql.Migrate.catalogue applied
                  let (recorded, after) := Sql.Migrate.recorded looked
                  let _ := after.close
                  let found <- catalogue
                  let ran <- recorded
                  Ok { found.read | schema = { found.read.schema | migrations = ran } })
          let (_, dropped) := Sql.Migrate.ask made (Postgres.Query.plain "drop database ${scratch}")
          let _ := dropped.close
          read

--| The comment a schema file begins with: how many migrations made it,
--| and the last of them (`files`, in their order).
def Sql.Migrate.header (files: List Text): List Text :=
  let made := match files with
    | [] => "no migrations"
    | [only] => "1 migration, ${only}"
    | several => "${several.length} migrations, the last ${several.last.getOr ""}"
  ["Written by `Sql.Migrate` from ${made}.", "Don't edit it: add a migration and write it again."]

--| An argument that must say something, or that it is empty. An empty one
--| is most often a variable a script didn't set, and PostgreSQL takes an
--| empty database name for the user's own database.
def Sql.Migrate.given (name written: Text): Result Text Text :=
  if written.isEmpty then Err "${name} is empty" else Ok written

--| An argument that an option in the wrong place would be taken for:
--| `--check` is neither a host nor a namespace.
def Sql.Migrate.notAnOption (name written: Text): Result Text Text :=
  if written.startsWith "-" then Err "${name} is '${written}': `--check` goes straight after `schema`"
  else Sql.Migrate.given name written

--| How to reach the server the arguments name, or which of them is wrong.
def Sql.Migrate.settings (host port user database: Text): Result Postgres.Settings Text :=
  let host <- Sql.Migrate.notAnOption "HOST" host
  let port <- (Postgres.portOf port).toResult "PORT is '${port}': expected a number up to 65535"
  let user <- Sql.Migrate.given "USER" user
  let database <- Sql.Migrate.given "DATABASE" database
  Ok { address = { host, port }, user, database }

--| The schema file's namespace, from the arguments after `OUT`: none, or
--| one.
def Sql.Migrate.spaceOf: (rest: List Text) → Result (Option Text) Text
  | [] => Ok None
  | [name] => (Sql.Migrate.notAnOption "NAMESPACE" name).map Some
  | [_, extra, .._] => Err "'${extra}' is one argument too many: NAMESPACE is the last"

--| What the migrations in `folder` make, on the server at `host`, and
--| the text of the schema file that says it. `rest` are the arguments
--| after `OUT`.
def Sql.Migrate.written (host port user folder: Text) (rest: List Text):
    {Net, Clock, Entropy, Files} Result (Sql.Migrate.Read, Text) Text :=
  let settings <- Sql.Migrate.settings host port user "postgres"
  let folder <- Sql.Migrate.given "MIGRATIONS" folder
  let space <- Sql.Migrate.spaceOf rest
  let migrations <- Sql.Migrate.files folder.toPath
  let read <- Sql.Migrate.schemaOf settings migrations
  Ok (read, read.source space (Sql.Migrate.header (migrations.map .file)))

--| Why `schema` fails though it wrote its file: the columns that make
--| every insert impossible ([`Sql.Migrate.Read`]'s `unmet`), and what to
--| do.
def Sql.Migrate.Read.refusals (read: Sql.Migrate.Read): Option Text := match read.unmet with
  | [] => None
  | columns =>
    let needed :=
      read.byDomain.map (column => "; what keeps ${column.fst} from being null is its type, a domain: `${column.snd}`")
    Some
      "${columns.joinWith ", "}: must be given, has no default, and has a type the library has no kind for, so every insert the library sends to that table would be refused. Give the column a default, or let it be null${Text.concat needed}"

--| The line that names a stop: its first.
def Sql.Verify.named (stop: Text): Text := stop.lines.head.getOr stop

--| Whether the author listed the stop.
def Sql.Verify.isAccepted (accepted: List Text) (stop: Text): Bool :=
  stop ∈ accepted || Sql.Verify.named stop ∈ accepted

--| The read without the stops for narrower columns that the service's
--| author `accepted`, as the service's start is given them
--| ([`Sql.Verify.Report.allowing`]): each by its first line.
def Sql.Migrate.Read.allowing (read: Sql.Migrate.Read) (accepted: List Text): Sql.Migrate.Read :=
  { read | narrowed = read.narrowed.filter (stop => !(Sql.Verify.isAccepted accepted stop)) }

--| What is said last of columns of a narrower type than their kind: that a
--| service will refuse to start, in the words of its start, and what to do.
--| `schema` only says it, since its file is right; `schema --check` fails
--| with it ([`Sql.Migrate.compare`]).
def Sql.Migrate.Read.stopping (read: Sql.Migrate.Read): Option Text := match read.narrowed with
  | [] => None
  | stops =>
    Some
      "a service with this schema will refuse to start on a database these migrations made, whether or not it uses the column:\n${(stops.map (stop => "stop: ${stop}")).joinWith "\n"}\nIf the migration has run on no database you keep, change the type in it. If it has, write the `alter table` in a new migration. Then run `schema` again"

--| `schema`'s last step: `text`, the schema file, is written to `out`, and
--| what the schema can't say is printed, with what will stop a service
--| ([`Sql.Migrate.Read.stopping`]) after the rest. With `-` for `out` the
--| text goes to standard output and everything else to standard error, so
--| standard output is the file byte for byte.
def Sql.Migrate.deliver (out text: Text) (read: Sql.Migrate.Read): {Files, IO} Result () Text :=
  let piped := out == "-"
  let say: Text → {IO} () := line => if piped then IO.printError line else IO.print line
  read.unsaid.forEach (note => say "not in the schema file's data: ${note}")
  match if piped then Ok (IO.write text) else Files.write (out.toPath, text) with
    | Ok _ =>
      let tables := "${read.schema.tables.length} ${if read.schema.tables.length == 1 then "table" else "tables"}"
      say "wrote ${if piped then "to standard output" else out}: ${tables}"
      read.stopping.toList.forEach (why => say "but ${why}")
      (match read.refusals with
        | None => Ok ()
        | Some why => Err why)
    | Err error => Err "${error}"

--| Why `kept`, the text of a schema file, is not `text`, which `schema` would
--| write now from `migrations`: the migrations that are new, changed or gone,
--| if any is; else that only the layout differs, or the first line that does.
def Sql.Migrate.differing (migrations: List Sql.Schema.Migration) (kept text: Text): Text :=
  -- What stands between quotes, among the rest.
  let quoted := kept.splitList '"'
  let moved := [
    for one in migrations, if !(one.file ∈ quoted
      && one.hash ∈ quoted) => "${one.file} is new, or was changed, since it was written",
    for file in quoted, if file.endsWith ".sql"
      && !(migrations.any (.file == file)) => "${file} was there when it was written, and is gone"
  ]
  let bare := (written: Text) => written.words.joinWith ""
  if !moved.isEmpty then moved.joinWith "; "
  else if bare kept == bare text then "the migrations are those it was written from, and only its layout differs"
  else
    let (before, now) :=
      let lines := (written: Text) => written.lines ++ List.replicate (kept.lines.length + text.lines.length) ""
      ((lines kept).zip (lines text)).find ((one, other) => one != other) |> .getOr ("", "")
    "the migrations are those it was written from, so another version of the library wrote it, or it was edited, or given another NAMESPACE, or the server is another version of PostgreSQL, which shows a check in its own way. The first line that differs is\n  ${before.trim}\nand would be\n  ${now.trim}\n"

--| `schema --check`'s last step: whether the file `out` is `text`, what
--| the migrations in `folder` give, and whether a service with that schema
--| would start on a database they made. If it would refuse to, for a column
--| of a narrower type that is not in `accepted`, so does this, in the same
--| words ([`Sql.Migrate.Read.stopping`]), and with the argument that accepts
--| it beside those accepted already.
def Sql.Migrate.compare (folder out text: Text) (whole: Sql.Migrate.Read) (accepted: List Text := []):
    {Files, IO} Result () Text :=
  let read := whole.allowing accepted
  match Files.read out.toPath with
    | Err error => Err "${out} could not be read (${error}): write it with `schema`"
    | Ok kept =>
      if kept == text then
        IO.print "${out} is what the migrations give"
        read.refusals.toList.forEach (why => IO.print "but ${why}")
        match read.stopping with
          | None => Ok ()
          | Some why =>
            Err
              "${why}\nIf the service accepts it (`accepted`, given to `Sql.overPostgres`), give `Sql.Migrate.command` the same:\n  (accepted := ${Sql.Migrate.literals (accepted ++ read.narrowed.map Sql.Verify.named)})"
      else
        let why := Sql.Migrate.differing whole.schema.migrations kept text
        Err
          "${out} is not what `schema` writes from the migrations in ${folder}: ${why}${if why.endsWith "\n" then "" else ". "}Write it again with `schema`"

--| The command a project runs, as a program's `main` gives it its
--| arguments:
--|
--| - `schema HOST PORT USER MIGRATIONS OUT [NAMESPACE]` writes the schema
--|   file `OUT` from the migrations in the folder `MIGRATIONS`, on an
--|   empty database it makes and drops on the server. It fails, with the
--|   file written, when the schema leaves out a column that every new row
--|   must give. A column of a narrower type than the program's (`integer`,
--|   `varchar(20)`) is no failure, but `schema` says that a service will
--|   refuse to start for it. With `-` for `OUT` the file's text is
--|   printed, and nothing else: the rest of what it says goes to standard
--|   error (a file named `-` is `./-`);
--| - `schema --check HOST PORT USER MIGRATIONS OUT [NAMESPACE]` writes
--|   nothing, and fails when `OUT` is not, byte for byte, what `schema`
--|   would write: a migration was added or edited and the schema file
--|   not written again, or this version of the library writes it otherwise.
--|   It says which ([`Sql.Migrate.differing`]). It is for a build script,
--|   so it fails too when a service with that schema would refuse to start
--|   on a database the migrations made: for a column of a narrower type, whether or not the
--|   program uses it, unless the stop is one of `accepted`. A column every
--|   new row must give is printed again here, and is not a failure: the
--|   table may be one the program only reads. `-` is refused: it needs a
--|   file to compare with;
--| - `apply HOST PORT USER DATABASE MIGRATIONS` runs on `DATABASE` the
--|   migrations it hasn't run.
--|
--| `accepted` are the stops for narrower columns that the service accepts,
--| as it gives them to [`Sql.overPostgres`]: they are not told as stops.
--|
--| It prints what it did, and what the schema can't say. `Ok` when all
--| went well. An argument that can't be right (a port that isn't a
--| number, an empty name) is refused by name before anything is reached,
--| and a failure tells all the server said ([`Sql.Migrate.inFull`]).
def Sql.Migrate.command (arguments: List Text) (accepted: List Text := []):
    {Net, Clock, Entropy, Files, IO} Result () Text :=
  match arguments with
    | ["schema", "--check", _, _, _, _, "-", .._] =>
      Err "OUT is '-': `--check` compares a file with what the migrations give, so it needs the file's name"
    | ["schema", "--check", host, port, user, folder, out, ..rest] =>
      let (read, text) <- Sql.Migrate.written host port user folder rest
      Sql.Migrate.compare folder out text read (accepted := accepted)
    | ["schema", host, port, user, folder, out, ..rest] =>
      let (read, text) <- Sql.Migrate.written host port user folder rest
      Sql.Migrate.deliver out text (read.allowing accepted)
    | ["apply", host, port, user, database, folder] =>
      let settings <- Sql.Migrate.settings host port user database
      let folder <- Sql.Migrate.given "MIGRATIONS" folder
      let migrations <- Sql.Migrate.files folder.toPath
      (match Sql.Migrate.reach settings with
        | Err why => Err why
        | Ok connection =>
          let (outcome, after) := Sql.Migrate.apply connection migrations
          let _ := after.close
          match outcome with
            | Ok [] =>
              IO.print "nothing to run: the database has every migration"
              Ok ()
            | Ok lines =>
              lines.forEach IO.print
              Ok ()
            | Err why => Err why)
    | _ =>
      Err
          "usage: schema [--check] HOST PORT USER MIGRATIONS OUT [NAMESPACE] (OUT is a file, or `-` for standard output), or: apply HOST PORT USER DATABASE MIGRATIONS"

test "Sql.Migrate: a file's number is its name's first part" :=
  Sql.Migration.numbered "0002_sender.sql" == Some 2
    ∧ Sql.Migration.numbered "12_x.sql" == Some 12
    ∧ Sql.Migration.numbered "sender.sql" == None
    ∧ Sql.Migration.numbered "0002_sender.txt" == None

test "Sql.Migrate: statements are split at `;`, but not in a quote, a dollar quote or a comment" :=
  Sql.Migration.statements
      "create table a (x text default 'p;q'); -- one; two\ninsert into a values ($1);\n/* three; /* four; */ */ ;"
    == ["create table a (x text default 'p;q')", "insert into a values ($1)"]
    ∧ Sql.Migration.statements
        "create function f() returns int as $body$ begin; return 1; end $body$ language plpgsql; select \"a;b\" from c"
      == ["create function f() returns int as $body$ begin; return 1; end $body$ language plpgsql",
        "select \"a;b\" from c"]
    ∧ Sql.Migration.statements "  -- nothing here\n ; ;" == []

test "Sql.Migrate: a statement that can't be in a transaction must be alone" :=
  let run := (text: Text) => ({ number = 1, file = "0001_x.sql", text }: Sql.Migration).run.map .alone
  run "create table a (id bigint)" == Ok False
    ∧ run "create index concurrently i on a (id);" == Ok True
    ∧ (run "create table a (id bigint); create unique index concurrently i on a (id);").isErr
    ∧ (run "begin; create table a (id bigint); commit;").isErr
    ∧ (run "-- only a comment").isErr

-- The digest is `sha256sum`'s for a file of this one line, and what
-- PostgreSQL's `encode(sha256(convert_to(…, 'UTF8')), 'hex')` gave when the
-- database did the hashing.
test "Sql.Migrate: `do` and `call` may commit for themselves, and a table named like them doesn't" :=
  ["do $$ begin commit; end $$", "DO$$ begin end $$", "call tidy()"].all Sql.Migrate.mayCommit
    ∧ !(["create table do_it (id bigint)", "document", ""].any Sql.Migrate.mayCommit)

test "Sql.Migrate: a migration's hash is the SHA-256 of its text, in hex" :=
  let seats: Sql.Migration :=
    { number = 1, file = "0001_seats.sql", text = "create table seats (who text primary key);\n" }
  Sql.Migrate.hashed [seats] == [(seats, "0b421deb0ae6cf8bf9219052a5d8f11d0fc53bea0880cc423089ad0897724061")]

test "Sql.Migrate: what is still to run, and what is refused" :=
  let file := (number: Nat) (name: Text) => (({ number, file = name, text = "" }: Sql.Migration), "h${number}")
  let ran := (number: Nat) (name: Text) => ({ number, file = name, hash = "h${number}" }: Sql.Migrate.Recorded)
  (Sql.Migrate.pending [file 2 "0002_b.sql", file 1 "0001_a.sql"] [ran 1 "0001_a.sql"]).map (.map .file)
    == Ok ["0002_b.sql"]
    ∧ (Sql.Migrate.pending [file 1 "0001_a.sql"] [{ number = 1, file = "0001_a.sql", hash = "other" }]).isErr
    ∧ (Sql.Migrate.pending [file 2 "0002_b.sql"] [ran 1 "0001_a.sql"]).isErr
    ∧ (Sql.Migrate.pending [file 1 "0001_a.sql", file 2 "0002_b.sql"] [ran 2 "0002_b.sql"]).isErr
    ∧ (Sql.Migrate.pending [file 1 "0001_a.sql", file 1 "0001_b.sql"] []).isErr
    ∧ (Sql.Migrate.pending [file 1 "0001_renamed.sql"] [ran 1 "0001_a.sql"]).isErr

test "Sql.Migrate: a catalogue is read into a schema, and what it can't say is kept in words" :=
  let read := Sql.Migrate.Catalogue.read {
    relations = [[Some "pets", Some "r"], [Some "seen", Some "v"]],
    columns = [
      [Some "pets", Some "id", Some "20", Some "bigint", Some "true", Some "a", Some ""],
      [Some "pets", Some "tag", Some "20", Some "bigint", Some "true", Some "d", Some ""],
      [
        Some "pets",
        Some "seq",
        Some "20",
        Some "bigint",
        Some "true",
        Some "",
        Some "nextval('pets_seq_seq'::regclass)"
      ],
      [Some "pets", Some "owner", Some "20", Some "bigint", Some "false"],
      [Some "pets", Some "price", Some "1700", Some "numeric", Some "true"]
    ],
    constraints = [
      [
        Some "pets",
        Some "pets_check",
        Some "c",
        Some "id",
        Some "",
        Some "",
        Some " ",
        Some " ",
        Some "false",
        Some "CHECK ((id > 0))"
      ],
      [
        Some "pets",
        Some "pets_owner_fkey",
        Some "f",
        Some "owner",
        Some "owners",
        Some "id",
        Some "c",
        Some "a",
        Some "false",
        Some "FOREIGN KEY (owner) REFERENCES owners(id) ON DELETE CASCADE"
      ],
      [
        Some "pets",
        Some "pets_pkey",
        Some "p",
        Some "id",
        Some "",
        Some "",
        Some " ",
        Some " ",
        Some "false",
        Some "PRIMARY KEY (id)"
      ]
    ],
    indexes = [[Some "pets", Some "pets_owner", Some "owner", Some "false", Some "false", Some "false", Some "true"]],
    triggers = [[Some "pets", Some "pets_touch"]]
  }
  read.schema
    == {
      tables = [
        {
          name = "pets",
          columns = [
            { name = "id", kind = IntegerKind, nullable = False, made = True },
            { name = "tag", kind = IntegerKind, nullable = False, filled = True },
            { name = "seq", kind = IntegerKind, nullable = False, filled = True },
            { name = "owner", kind = IntegerKind, nullable = True }
          ],
          key = ["id"],
          unique = [["owner"]],
          references = [{ column = "owner", target = "owners", key = "id" }],
          checks = ["CHECK ((id > 0))"]
        }
      ]
    }
    ∧ read.unsaid.flatMap (.lines.take 1)
      == ["seen is a view",
        "pets.tag is `generated by default as identity`: the database numbers a row only when no number is given, so the schema has it as a column the program gives; make it `generated always` for the library to leave the number to the database",
        "pets.seq takes its default from a sequence (`serial`): the schema has it as a column the program gives; make it `generated always as identity` for the library to leave the number to the database",
        "pets.price is numeric, a type the library has no kind for: the column is left out",
        "pets: the reference pets_owner_fkey is `on delete cascade`, where the library's model refuses the delete",
        "pets: the trigger pets_touch"]
    ∧ read.unmet == []
    ∧ (read.source None ["made for a test"]).lines.take 4
      == ["-- made for a test", "--", "-- In the database and not said below:", "--   seen is a view"]

test "Sql.Migrate: a schema file says how the program can have a check too, by its name, and nothing of one it can't or that isn't enforced" :=
  let column := (name number shown notNull: Text) => ["trips", name, number, shown, notNull, "", ""].map Some
  let check := (name shown: Text) => ["trips", name, "c", "", "", "", " ", " ", "false", shown].map Some
  let read := Sql.Migrate.Catalogue.read {
    relations = [["trips", "r", ""].map Some],
    columns = [
      column "starts" "20" "bigint" "true",
      column "ends" "20" "bigint" "false",
      column "state" "1043" "character varying" "true"
    ],
    constraints = [
      check "in_order" "CHECK ((starts < ends))",
      check "late" "CHECK ((starts > 5)) NOT VALID",
      check "loose" "CHECK ((starts > 6)) NOT ENFORCED",
      check "odd" "CHECK (((starts % (2)::bigint) = 1))",
      check "state_check"
          "CHECK (((state)::text = ANY ((ARRAY['on'::character varying, 'a\nb'::character varying])::text[])))"
    ],
    indexes = [],
    triggers = []
  }
  let source := read.source None ["made for a test"]
  read.suggested
    == ["trips: |> .withCheck \"in_order\" (row => row.ends.all (ends => row.starts < ends))",
      "trips: |> .withCheck \"late\" (row => row.starts > 5)",
      "trips.state: a type with a `Spelling` of \"on\" or \"a\\nb\""]
    ∧ source.contains
        "\n--\n-- Checks of the database that the program can have too, on its tables:\n--   trips: |> .withCheck \"in_order\" "
    -- A new line in a check is written as `\n`, or the file wouldn't check.
    ∧ source.contains "'a\\nb'::character varying"

test "Sql.Migrate: a partitioned table is written as a plain one, and its partitions are not" :=
  let column := (table: Text) => [table, "id", "20", "bigint", "true", "", ""].map Some
  let shape := (table: Text) => [table, "shape", "600", "point", "true", "", ""].map Some
  let read :=
    ({
      relations = [["trips", "p"].map Some, ["trips_a", "partition"].map Some],
      columns = [column "trips", shape "trips", column "trips_a", shape "trips_a"],
      constraints = [],
      indexes = [],
      triggers = []
    }: Sql.Migrate.Catalogue).read
  read.schema.tables.map .name == ["trips"]
    ∧ read.unmet == ["trips.shape"]
    ∧ read.unsaid.take 1 == ["trips is a partitioned table: it is written as a plain one, without its partitions"]
    ∧ !(read.unsaid.any (.contains "trips_a"))

test "Sql.Migrate: a generated column is left out with the rules about it, and a child table is written, each said with why" :=
  let column := (name made shown: Text) => ["trips", name, "20", "bigint", "true", made, shown].map Some
  let unique := (name own: Text) => ["trips", name, "u", own, "", "", " ", " ", "false", "UNIQUE (${own})"].map Some
  let read :=
    ({
      relations = [["old", "r", "trips"].map Some, ["trips", "r", ""].map Some],
      columns = [column "id" "" "", column "twice" "s" "(id * 2)", column "half" "v" "(id / 2)"],
      constraints = [
        unique "one" "id",
        unique "two" "id,twice",
        ["trips", "trips_pkey", "p", "id,twice", "", "", " ", " ", "false", "PRIMARY KEY (id, twice)"].map Some
      ],
      indexes = [],
      triggers = []
    }: Sql.Migrate.Catalogue).read
  let said := (begins has: Text) => read.unsaid.any (line => line.startsWith begins && line.contains has)
  read.schema.tables.map (table => (table.name, table.columns.map .name, table.key, table.unique))
    == [("old", [], [], []), ("trips", ["id"], ["id", "twice"], [["id"]])]
    ∧ read.unsaid.length == 5
    ∧ Sql.Migrate.generatedKey "trips" ["id", "twice"] ["twice"] ∈ read.unsaid
    ∧ said "old inherits from trips: it is written as a table of its own\n" "`alter table old no inherit trips`"
    ∧ said "trips.twice is generated by the database: the column is left out\n" "alter column twice drop expression"
    ∧ said "trips.half is generated by the database: the column is left out\n" "drop it and add it again"
    ∧ said "trips: that (id, twice) is unique is about twice, a generated column, and is left out\n" "accept that stop"

test "Sql.Migrate: a check or a reference that is not enforced is left out, and one that is not valid is written, as is a column whose not null is not valid, each said with why" :=
  let constraint := (name kind own onDelete shown: Text) =>
    [
          "trips",
          name,
          kind,
          own,
          if kind == "f" then "vans" else "",
          if kind == "f" then "id" else "",
          onDelete,
          "a",
          "false",
          shown
        ].map Some
  let read :=
    ({
      relations = [["trips", "r", ""].map Some],
      columns = [["trips", "load", "20", "bigint", "true", "", ""].map Some],
      constraints = [
        constraint "given" "n" "load" " " "NOT NULL load NOT VALID",
        constraint "size_given" "n" "size" " " "NOT NULL size NOT VALID",
        constraint "id_given" "n" "id" " " "NOT NULL id",
        constraint "full" "c" "load" " " "CHECK ((load > 0))",
        constraint "loose" "c" "load" " " "CHECK ((load > 1)) NOT ENFORCED",
        constraint "late" "c" "load" " " "CHECK ((load > 2)) NOT VALID",
        constraint "van" "f" "van" "c" "FOREIGN KEY (van) REFERENCES vans(id) ON DELETE CASCADE NOT ENFORCED",
        constraint "pair" "f" "a,b" "a" "FOREIGN KEY (a, b) REFERENCES vans(a, b) NOT ENFORCED",
        constraint "spare" "f" "spare" "a" "FOREIGN KEY (spare) REFERENCES vans(id) NOT VALID"
      ],
      indexes = [],
      triggers = []
    }: Sql.Migrate.Catalogue).read
  read.schema.tables.map (table => (table.checks, table.references.map .column))
    == [(["CHECK ((load > 0))", "CHECK ((load > 2))"], ["spare"])]
    ∧ read.unsaid.flatMap (.lines.take 1)
      == ["trips: the not null constraint given is not valid for the rows from before it: NOT NULL load",
        "trips: the check loose is not enforced, and is left out: CHECK ((load > 1))",
        "trips: the check late is not valid for the rows from before it: CHECK ((load > 2))",
        "trips: the reference van is not enforced, and is left out: FOREIGN KEY (van) REFERENCES vans(id) ON DELETE CASCADE",
        "trips: the reference pair is not enforced, and is left out: FOREIGN KEY (a, b) REFERENCES vans(a, b)",
        "trips: the reference spare is not valid for the rows from before it: FOREIGN KEY (spare) REFERENCES vans(id)"]
    ∧ read.unsaid.any (.contains "`alter table trips alter constraint van enforced`")
    ∧ read.unsaid.any (.contains "`alter table trips validate constraint spare`")
    ∧ read.unsaid.any (.contains "`alter table trips validate constraint given`")

test "Sql.Migrate: a column left out that a row must give is said to stop every insert, and one the database fills in isn't" :=
  let column := (name notNull made filled: Text) =>
    ["finishes", name, "1114", "timestamp without time zone", notNull, made, filled].map Some
  let read := Sql.Migrate.Catalogue.read {
    relations = [[Some "finishes", Some "r"]],
    columns = [column "crossed" "true" "" "", column "seen" "true" "" "now()", column "left" "false" "" ""],
    constraints = [],
    indexes = [],
    triggers = []
  }
  read.unmet == ["finishes.crossed"]
    ∧ read.unsaid
      == [
        "finishes.crossed is timestamp without time zone, a type the library has no kind for${Sql.Migrate.instead "1114"}: the column is left out, and since it must be given and has no default, every insert the library sends would be refused",
        "finishes.seen is timestamp without time zone, a type the library has no kind for${Sql.Migrate.instead "1114"}: the column is left out",
        "finishes.left is timestamp without time zone, a type the library has no kind for${Sql.Migrate.instead "1114"}: the column is left out"
      ]
    ∧ read.refusals.isSome
    ∧ Sql.Migrate.instead "1114"
      == " (it doesn't say which moment it is, only what a clock showed: make it `timestamptz`, an `Instant`)"

test "Sql.Migrate: a column that its domain keeps from being null is said to need the domain changed, and no other" :=
  let column := (name notNull made filled: Text) => ["sales", name, "16390", "wanted", notNull, made, filled].map Some
  let read := Sql.Migrate.Catalogue.read {
    relations = [[Some "sales", Some "r"]],
    columns = [
      column "paid" "alter domain needed drop not null" "" "",
      column "owed" "true" "" "",
      column "given" "alter domain needed drop not null" "" "0",
      ["sales", "count", "20", "bigint", "whole", "", ""].map Some
    ],
    constraints = [],
    indexes = [],
    triggers = []
  }
  read.refusals
    == Some
        "sales.paid, sales.owed: must be given, has no default, and has a type the library has no kind for, so every insert the library sends to that table would be refused. Give the column a default, or let it be null; what keeps sales.paid from being null is its type, a domain: `alter domain needed drop not null`"
    ∧ read.schema.tables.flatMap (.columns) == [{ name = "count", kind = IntegerKind, nullable = False }]

test "Sql.Migrate: columns of moments and days are in the schema file, which imports the kinds it uses" :=
  let read := Sql.Migrate.Catalogue.read {
    relations = [[Some "races", Some "r"]],
    columns = [
      ["races", "day", "1082", "date", "true", "", ""].map Some,
      ["races", "began", "1184", "timestamp with time zone", "false", "", ""].map Some,
      ["races", "ended", "1184", "timestamp(3) with time zone", "false", "", ""].map Some
    ],
    constraints = [],
    indexes = [],
    triggers = []
  }
  let source := read.source None []
  source.contains "import Std.Sql.Kind (InstantKind, DateKind)\n"
    ∧ source.contains "{ name = \"day\", kind = DateKind, nullable = False }"
    ∧ source.contains "{ name = \"began\", kind = InstantKind, nullable = True }"
    ∧ read.unsaid
      == ["races.ended is timestamp(3) with time zone, read as timestamptz: what timestamp(3) with time zone holds less than timestamptz is not in the schema"]
    ∧ read.refusals == None
    ∧ read.narrowed.flatMap (.lines.take 1)
      == ["races.ended is timestamp(3) with time zone in the database, narrower than the schema's timestamptz: a value the model holds would be rounded there"]

test "Sql.Migrate: a schema file's migrations are laid out as the formatter lays them" :=
  let hash := "2a0e4fc514a7355343daaab507d182f299f3d9ab9c9f650839ffd95ebdae4fad"
  Sql.Migrate.madeBy [{ number = 1, file = "0001_parcels.sql", hash }, { number = 2, file = "0002_sender.sql", hash }]
    == [
      "  migrations = [",
      "    {\n      number = 1,\n      file = \"0001_parcels.sql\",\n      hash = \"${hash}\"\n    },\n    { number = 2, file = \"0002_sender.sql\", hash = \"${hash}\" }",
      "  ]"
    ]
    ∧ Sql.Migrate.madeBy [] == ["  migrations = []"]

test "Sql.Migrate: a schema file says how many migrations made it, one or several" :=
  (Sql.Migrate.header ["0001_parcels.sql"]).head == Some "Written by `Sql.Migrate` from 1 migration, 0001_parcels.sql."
    ∧ (Sql.Migrate.header ["0001_parcels.sql", "0002_sender.sql"]).head
      == Some "Written by `Sql.Migrate` from 2 migrations, the last 0002_sender.sql."

test "Sql.Migrate: a column the database numbers is written with `made`, and others as before" :=
  let table: Sql.Schema.Table := {
    name = "pets",
    columns = [
      { name = "id", kind = IntegerKind, nullable = False, made = True },
      { name = "name", kind = TextKind, nullable = False }
    ],
    key = ["id"],
    unique = [],
    references = []
  }
  (table.source "").contains "{ name = \"id\", kind = IntegerKind, nullable = False, made = True }"
    ∧ (table.source "").contains "{ name = \"name\", kind = TextKind, nullable = False }"

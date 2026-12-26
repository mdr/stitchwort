import Postgres.Status (Idle)

-- `Sql.Migrate.apply` against a scripted server: what a runner's user
-- sees (the lines, or the refusal) and what the server hears. The files
-- are a line each, so that hashing one, as the definitions have it, is a
-- single block.

--| What `apply` said of these files: its lines, or `refused:` and why.
def Sql.Migrate.Tests.applied (files: List Sql.Migration) (connection: Postgres.Connection):
    {Net, Clock} (Text, Postgres.Connection) :=
  match Sql.Migrate.apply connection files with
    | (Ok lines, after) => (lines.joinWith "\n", after)
    | (Err why, after) => ("refused: ${why}", after)

def Sql.Migrate.Tests.seats: Sql.Migration :=
  { number = 1, file = "0001_seats.sql", text = "create table seats (who text primary key);\n" }

def Sql.Migrate.Tests.rows: Sql.Migration :=
  { number = 2, file = "0002_rows.sql", text = "alter table seats add row bigint;\ncreate index on seats (row);\n" }

--| The runner asks for the lock, and is told `held`: `true` or `false`.
def Sql.Migrate.Tests.locks (held: Text): Net.Exchange :=
  Sql.Verify.Tests.write [("select pg_try_advisory_lock($1::bigint)::text", [Some Sql.Migrate.lock])] [[[held]]]

def Sql.Migrate.Tests.unlocks: Net.Exchange :=
  Sql.Verify.Tests.write [("select pg_advisory_unlock($1::bigint)::text", [Some Sql.Migrate.lock])] [[["true"]]]

--| The runner makes its record's table if it isn't there.
def Sql.Migrate.Tests.makesRecord: Net.Exchange :=
  Sql.Verify.Tests.write
    [
      (
        "create table if not exists stitchwort_migrations (number bigint primary key, file text not null, hash text not null, run_at timestamptz not null default now())",
        []
      )
    ]
    [[]]

--| The runner reads the record, which holds `recorded` (number, file, hash).
def Sql.Migrate.Tests.reads (recorded: List (List Text)): Net.Exchange :=
  Sql.Verify.Tests.write [("select number::text, file, hash from stitchwort_migrations order by number", [])] [recorded]

--| What the runner sends for a file: its statements, then its record.
def Sql.Migrate.Tests.sent (migration: Sql.Migration) (statements: List Text): List (Text, List (Option Text)) :=
  statements.map (text => (text, []))
    ++ [
      (
        "insert into stitchwort_migrations (number, file, hash) values ($1, $2, $3)",
        [Some migration.number.toText, Some migration.file, Some (Crypto.sha256Hex migration.text)]
      )
    ]

test "Sql.Migrate.apply: two files on a new database are each run with their record, in order, under the lock" :=
  Postgres.Tests.talk
    [
      Sql.Migrate.Tests.locks "true",
      Sql.Migrate.Tests.makesRecord,
      Sql.Migrate.Tests.reads [],
      Sql.Verify.Tests.write
        (Sql.Migrate.Tests.sent Sql.Migrate.Tests.seats ["create table seats (who text primary key)"])
        [[], []],
      Sql.Verify.Tests.write
        (Sql.Migrate.Tests.sent Sql.Migrate.Tests.rows ["alter table seats add row bigint",
          "create index on seats (row)"])
        [[], [], []],
      Sql.Migrate.Tests.unlocks,
      Postgres.Tests.goodbye
    ]
    (Sql.Migrate.Tests.applied [Sql.Migrate.Tests.rows, Sql.Migrate.Tests.seats])
    == ("0001_seats.sql: run and recorded, in one transaction\n0002_rows.sql: run and recorded, in one transaction", [])

test "Sql.Migrate.apply: a file that has run is not run again, and only the new one is" :=
  Postgres.Tests.talk
    [
      Sql.Migrate.Tests.locks "true",
      Sql.Migrate.Tests.makesRecord,
      Sql.Migrate.Tests.reads [["1", "0001_seats.sql", Crypto.sha256Hex Sql.Migrate.Tests.seats.text]],
      Sql.Verify.Tests.write
        (Sql.Migrate.Tests.sent Sql.Migrate.Tests.rows ["alter table seats add row bigint",
          "create index on seats (row)"])
        [[], [], []],
      Sql.Migrate.Tests.unlocks,
      Postgres.Tests.goodbye
    ]
    (Sql.Migrate.Tests.applied [Sql.Migrate.Tests.seats, Sql.Migrate.Tests.rows])
    == ("0002_rows.sql: run and recorded, in one transaction", [])

test "Sql.Migrate.apply: a file changed since it ran is refused, nothing runs, and the lock is given back" :=
  Postgres.Tests.talk
    [
      Sql.Migrate.Tests.locks "true",
      Sql.Migrate.Tests.makesRecord,
      Sql.Migrate.Tests.reads [["1", "0001_seats.sql", "0123abcd"]],
      Sql.Migrate.Tests.unlocks,
      Postgres.Tests.goodbye
    ]
    (Sql.Migrate.Tests.applied [Sql.Migrate.Tests.seats, Sql.Migrate.Tests.rows])
    == (
      "refused: 0001_seats.sql was run on this database with another text (its hash then 0123abcd, now ${Crypto.sha256Hex Sql.Migrate.Tests.seats.text}): a migration that has run is never changed; write a new one",
      []
    )

test "Sql.Migrate.apply: a file whose second statement fails says nothing of it was kept, after the files before it" :=
  Postgres.Tests.talk
    [
      Sql.Migrate.Tests.locks "true",
      Sql.Migrate.Tests.makesRecord,
      Sql.Migrate.Tests.reads [],
      Sql.Verify.Tests.write
        (Sql.Migrate.Tests.sent Sql.Migrate.Tests.seats ["create table seats (who text primary key)"])
        [[], []],
      {
        hears = (Postgres.Exchange.write
              (Sql.Migrate.Tests.sent Sql.Migrate.Tests.rows ["alter table seats add row bigint",
                "create index on seats (row)"])).getOr Bytes.empty,
        does = [
          Net.Step.Says
            (Bytes.concat [Sql.Verify.Tests.answer [], Postgres.Tests.erred "42P07", Postgres.Tests.ready Idle])
        ]
      },
      Sql.Migrate.Tests.unlocks,
      Postgres.Tests.goodbye
    ]
    (Sql.Migrate.Tests.applied [Sql.Migrate.Tests.seats, Sql.Migrate.Tests.rows])
    == (
      "refused: 0001_seats.sql: run and recorded, in one transaction\n0002_rows.sql failed at statement 2 of 2, `create index on seats (row)`, and nothing of it was kept: error 42P07: something about the row saw",
      []
    )

--| `apply` of the one file `seats`, which the server answers as `does` says.
def Sql.Migrate.Tests.answered (does: List Net.Step) (after: List Net.Exchange): (Text, List Net.Unexpected) :=
  Postgres.Tests.talk
    ([
      Sql.Migrate.Tests.locks "true",
      Sql.Migrate.Tests.makesRecord,
      Sql.Migrate.Tests.reads [],
      {
        hears = (Postgres.Exchange.write
              (Sql.Migrate.Tests.sent Sql.Migrate.Tests.seats ["create table seats (who text primary key)"])).getOr
            Bytes.empty,
        does
      }
    ]
      ++ after)
    (Sql.Migrate.Tests.applied [Sql.Migrate.Tests.seats])

test "Sql.Migrate.apply: a refusal shows all the server said: its message, the place, the detail and the hint" :=
  let refusal :=
    Postgres.Wire.framed 69
      ("SERROR\u{0}C42703\u{0}Mcolumn \"whom\" does not exist\u{0}DThere is a column named \"who\".\u{0}HPerhaps you meant \"who\".\u{0}P41\u{0}\u{0}".utf8)
  Sql.Migrate.Tests.answered
    [Net.Step.Says (Bytes.concat [refusal, Postgres.Tests.ready Idle])]
    [Sql.Migrate.Tests.unlocks, Postgres.Tests.goodbye]
    == (
      "refused: 0001_seats.sql failed, and nothing of it was kept: error 42703: column \"whom\" does not exist (at character 41 of the statement, counted without comments)\n  detail: There is a column named \"who\".\n  hint: Perhaps you meant \"who\".",
      []
    )

test "Sql.Migrate: a refusal after a file's own statements is said to be at its record or at the end" :=
  let file := ["create table seats (who text)", "insert into seats (who) values ('ada'), ('bob'), ('cy')"]
  let placed := Sql.Migrate.placed file
  placed (Some 1) == " at statement 2 of 2, `insert into seats (who) values ('ada'), …`"
    ∧ placed (Some 2) == " as it was being recorded, after all its statements"
    ∧ placed (Some 3) == " at the end, as what its statements did was being saved"
    ∧ placed None == ""
    ∧ Sql.Migrate.placed ["drop table seats"] (Some 0) == ""

test "Sql.Migrate.apply: a file may take an hour, and a server gone meanwhile is noticed" :=
  let file := Sql.Migrate.Tests.seats
  let flush := Postgres.Tests.bare 72
  let sent :=
    (Postgres.Exchange.write (Sql.Migrate.Tests.sent file ["create table seats (who text primary key)"])).getOr
        Bytes.empty
  let waited := (ending: List Net.Step) =>
    let server :=
      Net.Exchange.peer
        ([
          Postgres.Tests.hello,
          Sql.Migrate.Tests.locks "true",
          Sql.Migrate.Tests.makesRecord,
          Sql.Migrate.Tests.reads [],
          { hears = sent, does = [Net.Step.Waits (Duration.ofSeconds 3600), ..ending] }
        ]
          ++ List.replicate 119 { hears = flush, does = [] }
          ++ [Sql.Migrate.Tests.unlocks, Postgres.Tests.goodbye])
    (Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.answeringTimed Net.Faults.none [server] (() =>
        match Entropy.predictable 0 (() => Postgres.connect Postgres.Tests.desk) with
          | Err failure => failure.describe
          | Ok connection =>
            let (said, after) := Sql.Migrate.Tests.applied [file] connection
            let _ := after.close
            "${said} (${after.settings.replyWithin.toSeconds}, ${after.settings.probeEvery.isSome})"))).fst
  waited [
    Net.Step.Says (Bytes.concat [Sql.Verify.Tests.answer [], Sql.Verify.Tests.answer [], Postgres.Tests.ready Idle])
  ]
    == "0001_seats.sql: run and recorded, in one transaction (30, False)"
    ∧ (waited [Net.Step.Resets]).startsWith
        "refused: 0001_seats.sql was sent, and the connection was lost (the network failed: PeerGone)"

test "Sql.Migrate.apply: a refused file that ran a `do` block isn't said to have left nothing" :=
  let file: Sql.Migration :=
    { number = 1, file = "0001_do.sql", text = "do $$ begin commit; end $$;\ndrop table gone;\n" }
  let refusal := {
    hears = (Postgres.Exchange.write
          (Sql.Migrate.Tests.sent file ["do $$ begin commit; end $$", "drop table gone"])).getOr Bytes.empty,
    does = [Net.Step.Says (Bytes.concat [Postgres.Tests.erred "42P01", Postgres.Tests.ready Idle])]
  }
  Postgres.Tests.talk
    [
      Sql.Migrate.Tests.locks "true",
      Sql.Migrate.Tests.makesRecord,
      Sql.Migrate.Tests.reads [],
      refusal,
      Sql.Migrate.Tests.unlocks,
      Postgres.Tests.goodbye
    ]
    (Sql.Migrate.Tests.applied [file])
    == (
      "refused: 0001_do.sql failed at statement 1 of 2, `do \$\$ begin commit; end \$\$`, and nothing of it was kept, unless a `do` or `call` in it committed for itself (look at the database): error 42P01: something about the row saw",
      []
    )

test "Sql.Migrate.apply: when the server hangs up under a file, nobody says it wasn't kept" :=
  Sql.Migrate.Tests.answered [Net.Step.HangsUp] []
    == (
      "refused: 0001_seats.sql was sent, and the connection was lost (the server hung up): whether it was kept is not known. Run `apply` again: it runs the file only if the database has no record of it",
      []
    )

test "Sql.Migrate.recorded: what a service asks as it starts shows none of the server's sentences" :=
  Postgres.Tests.talk
    [
      Postgres.Tests.hears ["select number::text, file, hash from stitchwort_migrations order by number"] [
        Postgres.Tests.erred "42501",
        Postgres.Tests.ready Idle
      ],
      Postgres.Tests.goodbye
    ]
    (connection =>
      match Sql.Migrate.recorded connection with
        | (Ok _, after) => ("read", after)
        | (Err why, after) => (why, after))
    == ("error 42501", [])

--| What the command says when it is refused, on a machine with no files
--| and no server: `None` if it went well.
def Sql.Migrate.Tests.commanded (arguments: List Text): Option Text :=
  let (_, (_, (outcome, _))) := IO.simulate [] (() =>
    Files.simulate Disk.empty (() =>
      Clock.fixed (Instant.ofSeconds 0) (() =>
        Net.expecting [] (() => Entropy.predictable 0 (() => Sql.Migrate.command arguments)))))
  match outcome with
    | Ok _ => None
    | Err why => Some why

test "Sql.Migrate.command: an argument that can't be right is refused by name, before anything is read or reached" :=
  let said := Sql.Migrate.Tests.commanded
  said ["apply", "127.0.0.1", "5481g", "race", "race", "migrations"]
    == Some "PORT is '5481g': expected a number up to 65535"
    ∧ said ["apply", "127.0.0.1", "65536", "race", "race", "migrations"]
      == Some "PORT is '65536': expected a number up to 65535"
    ∧ said ["apply", "127.0.0.1", "", "race", "race", "migrations"] == Some "PORT is '': expected a number up to 65535"
    ∧ said ["apply", "", "5432", "race", "race", "migrations"] == Some "HOST is empty"
    ∧ said ["apply", "127.0.0.1", "5432", "", "race", "migrations"] == Some "USER is empty"
    ∧ said ["apply", "127.0.0.1", "5432", "race", "", "migrations"] == Some "DATABASE is empty"
    ∧ said ["apply", "127.0.0.1", "5432", "race", "race", ""] == Some "MIGRATIONS is empty"
    ∧ said ["schema", "127.0.0.1", "5481g", "race", "migrations", "Schema.sw"]
      == Some "PORT is '5481g': expected a number up to 65535"
    ∧ said ["schema", "--check", "127.0.0.1", "5481g", "race", "migrations", "Schema.sw"]
      == Some "PORT is '5481g': expected a number up to 65535"
    ∧ said ["schema", "127.0.0.1", "5432", "race", "migrations", "Schema.sw", "--check"]
      == Some "NAMESPACE is '--check': `--check` goes straight after `schema`"
    ∧ said ["schema", "127.0.0.1", "5432", "race", "migrations", "Schema.sw", "Race.Schema", "more"]
      == Some "'more' is one argument too many: NAMESPACE is the last"
    ∧ said ["schema", "--check", "127.0.0.1", "5432", "race", "migrations", "-"]
      == Some "OUT is '-': `--check` compares a file with what the migrations give, so it needs the file's name"

test "Sql.Migrate.command: schema with `-` for the file prints the file's text and nothing else" :=
  let read: Sql.Migrate.Read :=
    { schema = { tables = [], migrations = [] }, unsaid = ["a trigger"], unmet = ["seats.at"], byDomain = [] }
  let text := read.source None ["Made by a test."]
  let given := (out: Text) =>
    let (printed, (disk, outcome)) :=
      IO.simulate [] (() => Files.simulate Disk.empty (() => Sql.Migrate.deliver out text read))
    (printed, disk.files.toList, outcome == (read.refusals.map Err).getOr (Ok ()))
  given "-" == ([text], [], True)
    ∧ given "Schema.sw"
      == (["not in the schema file's data: a trigger", "wrote Schema.sw: 0 tables"], [("Schema.sw".toPath, text)], True)

test "Sql.Migrate: the schema command says that a service won't start for a column of a narrower type, in the words of the start" :=
  let column := (name number shown: Text) => ["jobs", name, number, shown, "true", "", ""].map Some
  let catalogue: Sql.Migrate.Catalogue := {
    relations = [[Some "jobs", Some "r"]],
    columns = [
      column "id" "23" "integer",
      column "bike" "1043" "character varying(20)",
      column "owner" "1043" "character varying",
      column "pence" "20" "bigint",
      column "note" "25" "text"
    ],
    constraints = [],
    indexes = [],
    triggers = []
  }
  let read := catalogue.read
  let started :=
    ({ catalogue, rules = [], secured = [], given = [], recordKept = True }: Sql.Verify.Seen).against read.schema
  read.narrowed
    == ["jobs.id is integer in the database, narrower than the schema's bigint: a value the model holds would be refused there\n  `alter table jobs alter column id type bigint`",
      "jobs.bike is character varying(20) in the database, narrower than the schema's text: a value the model holds would be refused there\n  `alter table jobs alter column bike type text`"]
    ∧ started.stops == read.narrowed
    ∧ read.stopping.any (.contains (started.stops.map (stop => "stop: ${stop}") |> .joinWith "\n"))
    ∧ read.refusals == None
    -- And nothing of `owner`, a `varchar` with no length, which holds all that text does.
    ∧ read.unsaid
      == ["jobs.id is integer, read as bigint: what integer holds less than bigint is not in the schema",
        "jobs.bike is character varying(20), read as text: what character varying(20) holds less than text is not in the schema"]

test "Sql.Migrate: an array, a domain and a `bpchar` are no text, whatever they are made of" :=
  let column := (name number shown: Text) => ["jobs", name, number, shown, "false", "", ""].map Some
  let read :=
    ({
      relations = [[Some "jobs", Some "r"]],
      columns = [
        column "tags" "1015" "character varying[]",
        column "owner" "16405" "owner_name",
        column "code" "1042" "bpchar"
      ],
      constraints = [],
      indexes = [],
      triggers = []
    }: Sql.Migrate.Catalogue).read
  read.schema.tables.flatMap (.columns) == []
    ∧ read.narrowed == []
    ∧ read.unsaid
      == ["jobs.tags is character varying[], a type the library has no kind for: the column is left out",
        "jobs.owner is owner_name, a type the library has no kind for: the column is left out",
        "jobs.code is bpchar, a type the library has no kind for: the column is left out"]

test "Sql.Migrate.command: schema says last that a service won't start for a narrower column, and still writes the file" :=
  let read: Sql.Migrate.Read := {
    schema = { tables = [], migrations = [] },
    unsaid = [],
    unmet = [],
    byDomain = [],
    narrowed = (Sql.Migrate.narrowed "seats" "row" "integer" Sql.Kind.IntegerKind).toList
  }
  let (printed, (disk, outcome)) :=
    IO.simulate [] (() => Files.simulate Disk.empty (() => Sql.Migrate.deliver "Schema.sw" "the file" read))
  (printed, disk.files.toList, outcome)
    == (
      ["wrote Schema.sw: 0 tables",
        "but a service with this schema will refuse to start on a database these migrations made, whether or not it uses the column:\nstop: seats.row is integer in the database, narrower than the schema's bigint: a value the model holds would be refused there\n  `alter table seats alter column row type bigint`\nIf the migration has run on no database you keep, change the type in it. If it has, write the `alter table` in a new migration. Then run `schema` again"],
      [("Schema.sw".toPath, "the file")],
      Ok ()
    )

test "Sql.Migrate.command: schema --check fails for a narrower column in the words of the start, and not for one the service accepts" :=
  let read: Sql.Migrate.Read := {
    schema = { tables = [], migrations = [] },
    unsaid = [],
    unmet = [],
    byDomain = [],
    narrowed = (Sql.Migrate.narrowed "seats" "row" "integer" Sql.Kind.IntegerKind).toList
  }
  let disk := (Disk.empty.write "Schema.sw".toPath "the file").toOption.getOr Disk.empty
  let checked := (text: Text) (accepted: List Text) =>
    let (printed, (_, outcome)) := IO.simulate [] (() =>
      Files.simulate disk (() => Sql.Migrate.compare "migrations" "Schema.sw" text read (accepted := accepted)))
    (printed, outcome)
  let first :=
    "seats.row is integer in the database, narrower than the schema's bigint: a value the model holds would be refused there"
  let same := ["Schema.sw is what the migrations give"]
  let (printed, outcome) := checked "the file" []
  printed == same
    ∧ (match outcome with
      | Ok _ => False
      | Err why =>
        (read.narrowed.all (stop => why.contains "stop: ${stop}")) && why.contains "(accepted := [\"${first}\"])")
    ∧ checked "the file" [first] == (same, Ok ())
    ∧ (match (checked "the file" ["seats.other"]).snd with
      | Ok _ => False
      | Err why => why.contains "(accepted := [\"seats.other\", \"${first}\"])")
    ∧ (checked "another" [first]).snd.isErr

test "Sql.Migrate.differing: which migration is new, changed or gone, or how else a schema file differs" :=
  let table: Sql.Schema.Table := {
    name = "pets",
    columns = [{ name = "identity", kind = Sql.Kind.IntegerKind, nullable = False }],
    key = ["id"],
    unique = [],
    references = []
  }
  let written := (key: Text) (migrations: List Sql.Schema.Migration) =>
    let schema: Sql.Schema := { tables = [{ table | key = [key] }], migrations }
    ({ schema, unsaid = [], unmet = [], byDomain = [] }: Sql.Migrate.Read).source None []
  let one: Sql.Schema.Migration := { number = 1, file = "0001_pets.sql", hash = "aa" }
  let two: Sql.Schema.Migration := { number = 2, file = "0002_tags.sql", hash = "bb" }
  let kept := written "id" [one]
  let said := (migrations: List Sql.Schema.Migration) (kept: Text) =>
    Sql.Migrate.differing migrations kept (written "id" migrations)
  let same := "the migrations are those it was written from, "
  said [one, two] kept == "0002_tags.sql is new, or was changed, since it was written"
    ∧ said [{ one | hash = "cc" }] kept == "0001_pets.sql is new, or was changed, since it was written"
    ∧ said [one] (written "id" [one, two]) == "0002_tags.sql was there when it was written, and is gone"
    ∧ said [one] (Text.joinWith kept.lines "\n\n") == "${same}and only its layout differs"
    ∧ (said [one] (written "tag" [one])).startsWith "${same}so another version of the library wrote it"
    ∧ (said [one] (written "tag" [one])).endsWith "\n  key = [\"tag\"],\nand would be\n  key = [\"id\"],\n"

test "Sql.Migrate: a column's default is in the schema, and so is a number given only when none is" :=
  let column := (name identity default: Text) => ["pets", name, "20", "bigint", "true", identity, default].map Some
  let read :=
    ({
      relations = [["pets", "r", ""].map Some],
      columns = [column "id" "a" "", column "age" "" "0", column "tag" "d" "", column "weight" "" ""],
      constraints = [],
      indexes = [],
      triggers = []
    }: Sql.Migrate.Catalogue).read
  read.schema.tables.flatMap .columns |> .map (column => (column.name, column.made, column.filled))
    == [("id", True, False), ("age", False, True), ("tag", False, True), ("weight", False, False)]
    ∧ (read.source None []).contains "{ name = \"age\", kind = IntegerKind, nullable = False, filled = True },"

test "Sql.Migrate.apply: with another runner at work nothing is asked but the lock" :=
  Postgres.Tests.talk
    [Sql.Migrate.Tests.locks "false", Postgres.Tests.goodbye]
    (Sql.Migrate.Tests.applied [Sql.Migrate.Tests.seats])
    == (
      "refused: another runner is migrating this database (it holds the advisory lock 5718273645001): nothing was run",
      []
    )

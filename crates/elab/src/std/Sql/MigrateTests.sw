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
      "refused: 0001_seats.sql: run and recorded, in one transaction\n0002_rows.sql failed, and nothing of it was kept: error 42P07",
      []
    )

test "Sql.Migrate.apply: with another runner at work nothing is asked but the lock" :=
  Postgres.Tests.talk
    [Sql.Migrate.Tests.locks "false", Postgres.Tests.goodbye]
    (Sql.Migrate.Tests.applied [Sql.Migrate.Tests.seats])
    == (
      "refused: another runner is migrating this database (it holds the advisory lock 5718273645001): nothing was run",
      []
    )

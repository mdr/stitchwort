-- The program: the race's service on PostgreSQL, set up from the environment.
namespace Race.Main
import Race (Tables, respond)
import Race.Schema (Schema)
import Std (Clock, Entropy, Env, Fail, Http, IO, List, Nat, Net, Postgres, Sql, Text)

type Settings = { database: Postgres.Settings, port: Nat }

--| The database from `RACE_DB_HOST`, `_PORT`, `_USER`, `_NAME` and
--| `_PASSWORD`, and the port to listen on from `RACE_PORT`.
def Settings.read (): {Env, Fail} Settings :=
  let written := Env.getOr "RACE_PORT" "8080"
  {
    database = Postgres.Settings.fromEnv "RACE_DB",
    port = (written.toNat.filter (n => n ≤ 65535)).orFail "RACE_PORT: expected a number up to 65535, got '${written}'"
  }

def noted (notes: List Text): {IO} () := notes.forEach (note => IO.print "the database: ${note}")

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let settings := Settings.read ()
        Sql.overPostgres settings.database Schema.current (tables := Tables.all) (notes := noted) (() =>
          Http.serveWith (port := settings.port) (request => respond request))))))

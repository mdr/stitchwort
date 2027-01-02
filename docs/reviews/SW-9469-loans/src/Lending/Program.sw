--| The service on the real network, clock and database.
namespace Lending.Program
import Lending.Model (Tables)
import Lending.Schema (Schema)
import Lending.Service (respond)
import Std (Clock, Entropy, Env, Fail, Http, IO, List, Nat, Net, Postgres, Sql, Text)
import Std.Http (Client, Origin)

def port (): {Env, Fail} Nat :=
  let written := Env.getOr "PORT" "8080"
  (written.toNat.filter (n => n ≤ 65535)).orFail "PORT: expected a number up to 65535, got '${written}'"

def noted (notes: List Text): {IO} () := notes.forEach (note => IO.printError "the database: ${note}")

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let catalogue := Origin.fromEnv "CATALOGUE_URL"
        let port := port ()
        Sql.overPostgres
          (Postgres.Settings.fromEnv "LENDING_DB")
          Schema.current
          (tables := Tables.all)
          (notes := noted)
          (() => Client.overNet (() => Http.serveWith (port := port) (respond catalogue)))))))

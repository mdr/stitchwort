-- The race's migrations, as a program of its own, so that it still runs
-- when the service's tables no longer fit the schema.
--
--   stitchwort run Race.Migrate.main -- apply 127.0.0.1 5432 race race migrations
--   stitchwort run Race.Migrate.main -- schema 127.0.0.1 5432 race migrations src/Race/Schema.sw Race.Schema
namespace Race.Migrate
import Std (Clock, Entropy, Fail, Files, IO, Net, Sql)

def main (): {IO, Fail} () :=
  match Net.real (() =>
    Entropy.system (() => Clock.real (() => Files.onDisk (() => Sql.Migrate.command (IO.args ()))))) with
    | Ok _ => ()
    | Err why => Fail.fail why

-- Chapter 14: the workshop's migrations as a program of their own, so
-- that it still runs when the service's tables no longer fit the schema.
--
--   stitchwort run workshop-migrate.sw -- apply HOST PORT USER DATABASE workshop/migrations
--   stitchwort run workshop-migrate.sw -- schema HOST PORT USER workshop/migrations OUT.sw
import Std (Clock, Entropy, Fail, Files, IO, Net, Sql)

def main (): {IO, Fail} () :=
  match Net.real (() =>
    Entropy.system (() => Clock.real (() => Files.onDisk (() => Sql.Migrate.command (IO.args ()))))) with
    | Ok _ => ()
    | Err why => Fail.fail why

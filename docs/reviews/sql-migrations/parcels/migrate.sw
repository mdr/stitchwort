-- The parcel service's migrations command (docs/reviews/sql-migrations/run.sh
-- shows it at work):
--
--   stitchwort run migrate.sw -- schema 127.0.0.1 PORT USER migrations src/Post/Schema.sw Post
--   stitchwort run migrate.sw -- apply 127.0.0.1 PORT USER DATABASE migrations
--
-- It is a file of its own, outside the project's sources, so that it still
-- runs when the tables no longer fit the schema: that is when it is needed.
import Std (Clock, Entropy, Fail, Files, IO, Net, Sql)

def main (): {IO, Fail} () :=
  match Net.real (() =>
    Entropy.system (() => Clock.real (() => Files.onDisk (() => Sql.Migrate.command (IO.args ()))))) with
    | Ok _ => ()
    | Err why => Fail.fail why

-- The migrations as a program of their own, so that it still runs when the
-- service's tables no longer fit the schema.
namespace Desk.Migrate
import Std (Clock, Entropy, Fail, Files, IO, Net, Sql)

def main (): {IO, Fail} () :=
  match Net.real (() =>
    Entropy.system (() => Clock.real (() => Files.onDisk (() => Sql.Migrate.command (IO.args ()))))) with
    | Ok _ => ()
    | Err why => Fail.fail why

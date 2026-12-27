namespace Gym.Migrate
-- Runs the migrations, or writes the schema from them.
import Std (Clock, Entropy, Fail, Files, IO, Net, Result, Sql)

def main (): {IO, Fail} () :=
  match Net.real (() =>
    Entropy.system (() => Clock.real (() => Files.onDisk (() => Sql.Migrate.command (IO.args ()))))) with
    | Ok _ => ()
    | Err why => Fail.fail why

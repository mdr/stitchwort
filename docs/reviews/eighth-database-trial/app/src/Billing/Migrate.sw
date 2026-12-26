namespace Billing.Migrate

import Std (Clock, Entropy, Fail, Files, IO, Net, Sql)

--| Runs the migrations, or writes the schema they make: `apply` and `schema`.
def main (): {IO, Fail} () :=
  match Net.real (() =>
    Entropy.system (() => Clock.real (() => Files.onDisk (() => Sql.Migrate.command (IO.args ()))))) with
    | Ok _ => ()
    | Err why => Fail.fail why

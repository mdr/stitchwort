namespace Book.Migrate

import Std (Clock, Entropy, Fail, Files, IO, Net, Result, Sql)

--| `apply` runs the migrations on a database; `schema` writes `Book.Schema`.
def main (): {IO, Fail} () :=
  match Net.real (() =>
    Entropy.system (() => Clock.real (() => Files.onDisk (() => Sql.Migrate.command (IO.args ()))))) with
    | Ok _ => ()
    | Err why => Fail.fail why

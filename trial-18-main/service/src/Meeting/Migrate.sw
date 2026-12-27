--| The program that runs the migrations and writes `Meeting.Schema`.
namespace Meeting.Migrate

import Std (Clock, Entropy, Fail, Files, IO, Net, Sql)

def main (): {IO, Fail} () :=
  match Net.real (() =>
    Entropy.system (() => Clock.real (() => Files.onDisk (() => Sql.Migrate.command (IO.args ()))))) with
    | Ok _ => ()
    | Err why => Fail.fail why

namespace Village.Migrate

import Std (Clock, Fail, Files, IO, Net, Sql)

--| The library's migration command: `schema …`, `schema --check …` and
--| `apply …`, as `Sql.Migrate.command` reads them.
def main(): {IO, Fail} () :=
  Net.real (() => Clock.real (() => Files.onDisk (() => (Sql.Migrate.command (IO.args ())).orFail)))

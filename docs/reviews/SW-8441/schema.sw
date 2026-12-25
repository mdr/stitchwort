import Std (Clock, Entropy, Fail, Files, IO, Net, Sql)

--| `schema HOST PORT USER MIGRATIONS OUT`: see suggest.sh.
def main (): {IO, Fail} () := Net.real (() =>
  Entropy.system (() => Clock.real (() => Files.onDisk (() => (Sql.Migrate.command (IO.args ())).orFail))))

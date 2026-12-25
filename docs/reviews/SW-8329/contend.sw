-- One copy of a service, without its HTTP: transactions one after another
-- on one connection, each reading a row and adding one to it (contend.sh).
--
--   stitchwort run contend.sw -- PORT ROW COUNT TRIES IDLE START
--
-- IDLE is how long the copy is idle after each, on average, in
-- milliseconds: a random time up to twice that. START is when to begin,
-- in seconds since 1970, so that copies begin together. For each
-- transaction it prints how it ended (`saved` or `out`) and how long it
-- took in microseconds.
import Std (
  Bytes,
  Clock,
  Duration,
  Entropy,
  Fail,
  Instant,
  IO,
  List,
  Nat,
  Net,
  Option,
  Postgres,
  Result,
  Sql,
  Text,
  Throw
)
import Std.Sql.Kind (IntegerKind)

@[sql]
type Show = { id: Nat, held: Nat }

type Shop = { shows: List Show }

def Shows.table: Sql.Table Shop Show := Sql.table .shows (key := .id)

def schema: Sql.Schema :=
  let number := (name: Text) => ({ name, kind = IntegerKind, nullable = False }: Sql.Schema.Column)
  { tables = [{ name = "shows", columns = [number "id", number "held"], key = ["id"], unique = [], references = [] }] }

def hold (row: Nat) (): {Sql Shop, Fail, Throw Text} () :=
  let [show] := (Shows.table.all.where (.id) (Sql.is row)).fetch else Throw.throw "no such show"
  let _ := (Shows.table.set [Sql.to (.held) (show.held + 1)] (.id) (Sql.is row)).save
  ()

def one (row: Nat): {Sql Shop, Clock} Text :=
  let start := (Clock.elapsed ()).toMicros
  let ended := match Fail.toResult (() => Throw.toResult (() => Sql.transaction (hold row))) with
    | Ok (Ok _) => "saved"
    | Ok (Err why) => why
    | Err why => if why.contains "was tried" then "out" else "failed: ${why}"
  "${ended} ${(Clock.elapsed ()).toMicros - start}"

def main (): {IO, Fail} () := match (IO.args ()).map .toNat with
  | [Some port, Some row, Some count, Some tries, Some idle, Some start] =>
    let lines := Net.real (() =>
      Entropy.system (() =>
        Clock.real (() =>
          Sql.overPostgres
            { address = { host = "127.0.0.1", port }, user = "desk", database = "desk" }
            schema
            (tries := tries)
            (tables := [Shows.table.described])
            (() =>
              Clock.pause ((Instant.ofSeconds start.toInt).since (Clock.now ()))
              (List.range 0 count).map (_ =>
                let answer := one row
                let share := ((Entropy.bytes 2).map .toNatBigEndian).getOr 32768
                Clock.pause (Duration.ofMicros (2000 * idle * share / 65536))
                answer)))))
    lines.forEach IO.print
  | _ => Fail.fail "usage: PORT ROW COUNT TRIES IDLE START"

-- Does an insert say `Taken` when no key the table declares is shared?
-- taken.sh runs this once for each thing a database can have on a table:
--
--   stitchwort run taken.sw -- PORT DATABASE KEYS TABLES BIKE OWNER [ACCEPTED]
--
-- KEYS is what the schema says is unique beside the number: `none`, `bike`,
-- `owner`, `both` (one key of two columns) or `hidden` (the bike, in the
-- schema and not in the table value); or `numbered`: nothing, and the
-- database numbers the jobs. TABLES is `given` or `left` out.
import Std (Bool, Clock, Entropy, Fail, IO, List, Nat, Net, Option, Postgres, Result, Sql, Text)
import Std.Sql.Kind (IntegerKind, TextKind)

type Job = { id: Nat, bike: Text, owner: Option Text }

type Shop = { jobs: List Job }

def plain: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of (id bike owner => { id, bike, owner }) |> .with (.id) |> .with (.bike) |> .with (.owner))
    (whole := job => byComputing)
    (key := (.id))

def table (keys: Text): Sql.Table Shop Job := match keys with
  | "bike" => plain.withUnique (.bike)
  | "owner" => plain.withUnique (.owner)
  | "both" => { plain | unique = [{ fields = [Sql.field (.bike), Sql.field (.owner)] }] }
  | _ => plain

def schema (keys: Text): Sql.Schema := {
  tables = [
    {
      name = "jobs",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = keys == "numbered" },
        { name = "bike", kind = TextKind, nullable = False },
        { name = "owner", kind = TextKind, nullable = True }
      ],
      key = ["id"],
      unique = if keys == "hidden" then [["bike"]] else (table keys).unique.map .columns,
      references = []
    }
  ]
}

def first: Job := { id = 1, bike = "red", owner = None }

def said: (saved: Result () Sql.Clash) → Text
  | Ok _ => "saved"
  | Err clash => "${clash}"

def modelSays (table: Sql.Table Shop Job) (job: Job): Text :=
  said ((table.insert job).apply { jobs = [first] } |> .map (_ => ()))

def tried (port database keys tables bike owner: Text) (accepted: List Text): {Net, Clock, Entropy, Fail, IO} () :=
  let table := table keys
  let job := { id = 2, bike, owner = if owner == "" then None else Some owner }
  Sql.overPostgres
    { address = { host = "127.0.0.1", port = port.toNat.getOr 0 }, user = "desk", database }
    (schema keys)
    (accepted := accepted)
    (tables := if tables == "given" then [table.described] else [])
    (notes := notes => notes.forEach (note => IO.print "  note: ${note}"))
    (() =>
      if keys == "numbered" then
        let numbered := plain.withMade (.id)
        IO.print
          "  PostgreSQL: ${(numbered.add (id => { job | id })).save}; the model: ${((numbered.add (id => { job | id })).run 0 { jobs = [first] }).map .fst}"
      else
        let _ := (table.insert first).save
        match Fail.toResult (() => (table.insert job).save) with
          | Ok saved => IO.print "  PostgreSQL: ${said saved}; the model: ${modelSays table job}"
          | Err why => IO.print "  PostgreSQL: Fail, ${why}; the model: ${modelSays table job}")

def main (): {IO, Fail} () := match (IO.args ()) with
  | [port, database, keys, tables, bike, owner, ..accepted] =>
    (match Fail.toResult (() =>
      Net.real (() =>
        Entropy.system (() => Clock.real (() => tried port database keys tables bike owner accepted)))) with
      | Ok _ => ()
      | Err why => why.lines.drop 1 |> .forEach (line => IO.print "  refused to start: ${line}"))
  | _ => Fail.fail "usage: PORT DATABASE KEYS TABLES BIKE OWNER [ACCEPTED]"

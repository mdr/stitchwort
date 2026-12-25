-- A column whose type has a `Spelling`, through `Sql.overPostgres` on a real
-- PostgreSQL (SW-8454): each word written and read back, a null in a column
-- that may hold one, a word that no value has, and the checks as PostgreSQL
-- shows them, read by `Sql.Schema.wordsOf`. words.sh runs it.

import Std (Clock, Entropy, Fail, IO, List, Nat, Net, Option, Postgres, Result, Spelling, Sql, Text)

type Role = | Owner | Editor | Reader

def Role.spelling: Spelling Role :=
  Spelling.of (match
    | Owner => "owner"
    | Editor => "editor"
    | Reader => "reader")

instance Role.plain: Sql.Plain Role := Role.spelling.plain

instance Role.stored: Sql.Stored Role := Role.spelling.stored

--| `was` is the role before this one, if there was one.
@[sql]
type Member = { id: Nat, role: Role, was: Option Role }

type Club = { members: List Member }

def Members.table: Sql.Table Club Member := Sql.table .members (key := .id)

--| The table as words.sh makes it.
def schema: Sql.Schema := {
  tables = [
    {
      name = "members",
      columns = [
        { name = "id", kind = Sql.Kind.IntegerKind, nullable = False },
        { name = "role", kind = Sql.Kind.TextKind, nullable = False },
        { name = "was", kind = Sql.Kind.TextKind, nullable = True }
      ],
      key = ["id"],
      unique = [],
      references = []
    }
  ]
}

def shown (member: Member): Text :=
  let was := (member.was.map Role.spelling.word).getOrElse "nothing"
  "${member.id}: ${Role.spelling.word member.role}, was ${was}"

def writing (): {Sql Club, Fail} List Text :=
  let members: List Member := [
    { id = 1, role = Owner, was = None },
    { id = 2, role = Editor, was = Some Reader },
    { id = 3, role = Reader, was = Some Owner }
  ]
  let saved := members.map (member => (Members.table.insert member).save.isOk)
  let editors := (Members.table.all |> .where .role (Sql.is Editor) |> .orderBy .id).fetch
  ["saved: ${saved}", ..(Members.table.all |> .orderBy .id).fetch.map shown, "the editors: ${editors.map .id}"]

def reading (): {Sql Club, Fail} List Text := (Members.table.all |> .orderBy .id).fetch.map shown

def main (): {IO, Fail, Partial} () := match IO.args () with
  | ["checks", ..checks] => checks.forEach (check => IO.print "${check}\n  words: ${Sql.Schema.wordsOf "role" check}")
  | [port, what] => Net.real (() =>
    Entropy.system (() =>
      Clock.real (() =>
        let settings: Postgres.Settings :=
          { address = { host = "127.0.0.1", port = port.toNat.getOr 0 }, user = "desk", database = "desk" }
        match Fail.toResult (() =>
          Sql.overPostgres settings schema
            (tables := [Members.table.described])
            (if what == "write" then writing else reading)) with
          | Err why => IO.print "failed: ${why}"
          | Ok lines => lines.forEach IO.print)))
  | _ => IO.print "usage: PORT write|read, or checks CHECK..."

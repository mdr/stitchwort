-- expect-error: E-TYPE-MISMATCH
-- A handler that fetches an SQL text with no meaning beside it: the model
-- can't answer the text and a database does, so nothing is proved of the
-- handler until the text has a `.meaning`. The message says so:
-- `Sql.NeedsMeaning` of the text is what is left to prove.
import Std (Fail, List, Nat, Result, Sql, Text, byDecision)

type Job = { id: Nat, bike: Text }
type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of (id bike => { id, bike }) |> .with (.id) |> .with (.bike))
    (whole := job => byComputing)
    (key := (.id))

def schema: Sql.Schema := {
  tables = [
    {
      name = "jobs",
      columns = [
        { name = "id", kind = Sql.Kind.IntegerKind, nullable = False },
        { name = "bike", kind = Sql.Kind.TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = []
    }
  ]
}

def bikes: Sql.Checked schema () Text := {
  written = Sql.written "select bike from jobs" (Sql.Shape.of (bike => bike) |> .column "bike" (bike => bike)),
  fits = byDecision
}

def bikesMeant: Sql.Meant schema Shop () Text := bikes.meaning (_ way shop => way.arrange (shop.jobs.map .bike))

--| On a database this saves a job. On the model it never gets that far.
def careless: {Sql Shop, Fail} () :=
  let _ := bikes.fetch ()
  let _ := (Jobs.table.insert { id = 99, bike = "nobody's" }).save
  ()

--| With a meaning there is something to prove from.
theorem meantKeeps ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (before: rule shop):
    Sql.keeps rule shop way (() => Fail.toResult (() => bikesMeant.fetch ())) :=
  before

theorem carelessKeeps ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (before: rule shop):
    Sql.keeps rule shop way (() => Fail.toResult (() => careless)) :=
  before

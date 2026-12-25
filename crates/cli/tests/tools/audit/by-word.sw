-- For crates/cli/tests/tools/audit.rs: every kind of record of the library's
-- that holds SQL text and a function, made by hand with a meaning that isn't
-- the text's. `stitchwort audit` names each `bad…` under the theorem after it,
-- and nothing under the theorems of the last part.
import Std (Bool, Exists, FieldOf, Int, IO, List, Nat, Option, Result, Sql, Text)
import Std.Sql.Clash (NoSuchRow)
import Std.Sql.Piece (Raw)
import Std.Sql.Way (Kept)

@[sql]
type Job = { id: Nat, pence: Nat }

@[sql]
type Charge = { job: Nat, pence: Nat }

type Shop = { jobs: List Job, charges: List Charge }

def chargeOf: Sql.Link Shop Charge Job := Sql.link .charges .job (to := .jobs) (key := .id)

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def all: Sql.Query Shop Job := Jobs.table.all

def two: Shop := { jobs = [{ id = 1, pence = 9 }, { id = 2, pence = 4 }], charges = [] }

def badExpr: Sql.Expr Job Nat := { said = _ => "\"pence\"", column = { name = "pence", get = .id, put = job n => job } }

theorem exprFalse: (all.total badExpr.sumOrZero).run two = 3 := byComputing

def badColumn: Sql.Column Job Nat := { name = "pence", get = .id, put = job n => job }

theorem columnFalse: badColumn.get { id = 1, pence = 9 } = 1 := byComputing

def badOrder: Sql.Order Job := { said = _ => "\"id\"", rank = job => (0, [0 - job.id.toInt]) }

theorem orderFalse: ((all.ordered badOrder).run two).map .id = [2, 1] := byComputing

def badCondition: Sql.Condition Job := { pieces = [Raw "false"], truth = _ => Some True }

theorem conditionFalse: ((all.whereThat badCondition).run two).length = 2 := byComputing

def badTest: Sql.Test Nat := { pieces = _ => [Raw "false"], truth = _ => Some True }

theorem testFalse: ((all.where .id badTest).run two).length = 2 := byComputing

def badTotal: Sql.Total Job Nat := { said = _ => "count(*)", of = _ => 7, stored = Sql.Stored.the }

theorem totalFalse: (all.total badTotal).run two = 7 := byComputing

def badStored: Sql.StoredExpr Job Nat := { expr = Sql.the .id, stored = Sql.Stored.the }

theorem storedFalse: badStored.expr.column.get { id = 1, pence = 9 } = 1 := byComputing

def badChoice: Sql.Choice Job Nat :=
  { columns = _ => ["\"pence\""], shape = (Sql.Choice.of ((id: Nat) => id) |> .with (Sql.the .id)).shape }

theorem choiceFalse: (all.select badChoice).run two = [1, 2] := byComputing

def badFrom: Sql.From Shop Job := { all.asFrom | rows = _ => [] }

theorem fromFalse: badFrom.run two = [] := byComputing

def badRows: Sql.Rows Shop Job := { all.asFrom.listed | pieces = [Raw "select 1"] }

theorem rowsFalse: (badRows.run two).length = 2 := byComputing

def badOne: Sql.One Shop Bool := { all.any | value = _ => False }

theorem oneFalse: badOne.run two = False := byComputing

def badQuery: Sql.Query Shop Job := { all | rows = _ => [] }

theorem queryFalse: badQuery.run two = [] := byComputing

def badReading: Sql.Reading Shop Nat :=
  { statement = { text = "select 1", values = [] }, means = _ _ => 42, read = _ _ => Ok 1 }

theorem readingFalse: badReading.means Kept two = 42 := byComputing

def badUnordered: Sql.Reading Shop (List Job) :=
  Sql.Reading.unordered { text = "select 1", values = [] } "jobs" (_ => []) all.read

theorem unorderedFalse: badUnordered.means Kept two = [] := byComputing

def badWrite: Sql.Write Shop := { Jobs.table.insert { id = 3, pence = 1 } | steps = [] }

theorem writeFalse: (badWrite.leaves two).jobs.length = 3 := byComputing

def badAdd: Sql.Add Shop := { Jobs.table.add (id => { id, pence = 1 }) | steps = [] }

theorem addFalse: badAdd.steps = [] := byComputing

def badChange: Sql.Change Job := { Sql.to .pence 4 | apply = job => job }

theorem changeFalse: badChange.apply { id = 1, pence = 9 } = { id = 1, pence = 9 } := byComputing

def badOrdered: Sql.Ordered Shop Job Job := { all.orderBy .id | rank = _ => [] }

theorem orderedFalse: (badOrdered.run two).map .id = [1, 2] := byComputing

def badGroups: Sql.Groups Shop Nat Nat := { all.groupBy (Sql.the .id) Sql.count | rows = _ => [] }

theorem groupsFalse: badGroups.rows two = [] := byComputing

def badField: Sql.Field Job := { Sql.field .pence | name = "id" }

theorem fieldFalse: badField.write { id = 1, pence = 9 } = (Sql.field .pence).write { id = 1, pence = 9 } := byComputing

def badKeys: Sql.GroupKeys Job Nat := { Sql.GroupKeys.last (Sql.the .id) | columns = _ => [] }

theorem keysFalse: badKeys.shape.again { id = 1, pence = 9 } = 1 := byComputing

--| Says that every charge's job is there, whatever the rows are.
def badReference: Sql.Reference Shop Charge := { column = "job", target = "jobs", key = "id", present = _ _ => True }

def Charges.loose: Sql.Table Shop Charge :=
  { (Sql.table .charges (key := .job): Sql.Table Shop Charge) | references = [badReference] }

theorem referenceFalse: ((Charges.loose.insert { job = 7, pence = 1 }).leaves {
      jobs = [],
      charges = []
    }).charges.length
      = 1 :=
  byComputing

--| Says that nothing refers to a job.
def badReferrer: Sql.Referrer Shop := { table = "charges", column = "job", key = "id", intact = _ => True }

def Jobs.loose: Sql.Table Shop Job :=
  { (Sql.table .jobs (key := .id): Sql.Table Shop Job) | referredBy = [badReferrer] }

theorem referrerFalse: ((Jobs.loose.delete .id (Sql.is 1)).leaves {
      jobs = [{ id = 1, pence = 1 }],
      charges = [{ job = 1, pence = 2 }]
    }).jobs
      = [] :=
  byComputing

--| Says that the column `job` holds the pence.
def badLink: Sql.Link Shop Charge Job :=
  { chargeOf | column = { chargeOf.column | write = charge => chargeOf.column.write { charge | job = 1 } } }

def Charges.linked: Sql.Table Shop Charge := Sql.table .charges (key := .job) |> .refersBy badLink

theorem linkFalse: ((Charges.linked.insert { job = 7, pence = 1 }).leaves {
      jobs = [{ id = 1, pence = 1 }],
      charges = []
    }).charges.length
      = 1 :=
  byComputing

-- However it is written, and wherever in the program.
def upward (text: Text) (rank: Job → Nat): Sql.Order Job := { said = _ => text, rank = job => (0, [(rank job).toInt]) }

theorem helper: ((all.ordered (upward "\"id\"" .pence)).run two).map .id = [2, 1] := byComputing

def inLet: Sql.Ordered Shop Job Job :=
  let order: Sql.Order Job := { said = _ => "\"id\"", rank = job => (0, [job.pence.toInt]) }
  all.ordered order

theorem byLet: (inLet.run two).map .id = [2, 1] := byComputing

def inMatch (flag: Bool): Sql.Order Job :=
  let order := match flag with
    | True => (Sql.the .id).ascending
    | False => { said = _ => "\"id\"", rank = job => (0, [job.pence.toInt]) }
  order

theorem byMatch: ((all.ordered (inMatch False)).run two).map .id = [2, 1] := byComputing

def onlyText: Sql.Order Job := { (Sql.the .pence).ascending | said = _ => "\"id\"" }

theorem byText: ((all.ordered onlyText).run two).map .id = [2, 1] := byComputing

def onlyRank: Sql.Order Job := { (Sql.the .id).ascending | rank = job => (0, [job.pence.toInt]) }

theorem byRank: ((all.ordered onlyRank).run two).map .id = [2, 1] := byComputing

def rebuilt: Sql.Order Job := match onlyRank with | { said, rank } => { said = _ => "\"id\"", rank }

theorem byRebuilding: ((all.ordered rebuilt).run two).map .id = [2, 1] := byComputing

-- By what the compiler makes with a type, a field's setter, a default, a type
-- under another name, and in parts of other values.
def throughIso: Sql.Order Job := Sql.Order.iso.from (_ => "\"id\"", job => (0, [job.pence.toInt]))

theorem byIso: ((all.ordered throughIso).run two).map .id = [2, 1] := byComputing

def throughPut: Sql.Order Job :=
  (.rank: FieldOf (Sql.Order Job) (Job → (Int, List Int))).put (Sql.the .id).ascending (job => (0, [job.pence.toInt]))

theorem byPut: ((all.ordered throughPut).run two).map .id = [2, 1] := byComputing

def inDefault (order: Sql.Order Job := { said = _ => "\"id\"", rank = job => (0, [job.pence.toInt]) })
    (query: Sql.Query Shop Job):
    Sql.Ordered Shop Job Job :=
  query.ordered order

theorem byDefault: ((inDefault (query := all)).run two).map .id = [2, 1] := byComputing

type Settings = {
  count: Nat,
  order: Sql.Order Job := { said = _ => "\"id\"", rank = job => (0, [job.pence.toInt]) }
}

def settings: Settings := { count = 1 }

theorem byFieldDefault: ((all.ordered settings.order).run two).map .id = [2, 1] := byComputing

type JobOrder = Sql.Order Job

def synonym: JobOrder := { said = _ => "\"id\"", rank = job => (0, [job.pence.toInt]) }

theorem bySynonym: ((all.ordered synonym).run two).map .id = [2, 1] := byComputing

type Wrapped = new (Sql.Order Job)

def wrapped: Wrapped := Wrapped { said = _ => "\"id\"", rank = job => (0, [job.pence.toInt]) }

theorem byWrapping: ((all.ordered wrapped.value).run two).map .id = [2, 1] := byComputing

def copied (order: Sql.Order Job): Sql.Order Job := { said = order.said, rank = order.rank }

theorem byCopying: ((all.ordered (copied onlyRank)).run two).map .id = [2, 1] := byComputing

def mixed (one other: Sql.Order Job): Sql.Order Job := { said = one.said, rank = other.rank }

theorem byMixing: ((all.ordered (mixed (Sql.the .id).ascending (Sql.the .pence).ascending)).run two).map .id = [2, 1] :=
  byComputing

type Report = { title: Text, order: Sql.Order Job }

def report: Report := { title = "jobs", order = (Sql.the .id).ascending }

def nested: Report := { report | order = { report.order | rank = job => (0, [job.pence.toInt]) } }

theorem byNesting: ((all.ordered nested.order).run two).map .id = [2, 1] := byComputing

type Lawful = { order: Sql.Order Job, holds: order.text = "\"id\"" }

def lawful: Lawful := { order = { said = _ => "\"id\"", rank = job => (0, [job.pence.toInt]) }, holds = byComputing }

theorem byLaw: ((all.ordered lawful.order).run two).map .id = [2, 1] := byComputing

def byCases (flag: Bool): Sql.Order Job :=
  cases flag then { said = _ => "\"id\"", rank = job => (0, [job.pence.toInt]) }

theorem byTactic: ((all.ordered (byCases True)).run two).map .id = [2, 1] := byComputing

def noJob: Sql.Write Shop := Jobs.table.finding (_ => False) (Jobs.table.delete .id (Sql.is 1))

theorem findingFalse: noJob.apply two = Err (NoSuchRow "jobs") := byComputing

interface Sorted (a: Type) = { order: Sql.Order a }

instance Job.sorted: Sorted Job := { order = { said = _ => "\"id\"", rank = job => (0, [job.pence.toInt]) } }

def sorted [auto by: Sorted a] (query: Sql.Query Shop a): Sql.Ordered Shop a a := query.ordered by.order

theorem byInstance: ((sorted all).run two).map .id = [2, 1] := byComputing

theorem inStatement: ((all.ordered { said = _ => "\"id\"", rank = job => (0, [job.pence.toInt]) }).run two).map .id
      = [2, 1] :=
  byComputing

theorem inStatedMatch ∀ (flag: Bool):
    ((all.ordered
          (match flag with
            | True => { said = _ => "\"id\"", rank = job => (0, [job.pence.toInt]) }
            | False => (Sql.the .id).ascending)).run two).length
      = 2 :=
  match flag with
    | True => byComputing
    | False => byComputing

-- Made by the library's functions alone, or only on the way to a proof.
def plain: Sql.Ordered Shop Job Job := all.where .pence (Sql.moreThan 3) |> .ordered (Sql.the .pence).descending

theorem plainTrue: (plain.run two).map .id = [1, 2] := byComputing

def same (order: Sql.Order Job): Sql.Order Job := order

def ownWay: Sql.Order Job := same (Sql.the .pence).ascending

theorem clean: ((all.ordered ownWay).run two).map .id = [2, 1] := byComputing

theorem anyOrder ∀ (order: Sql.Order Job): (all.ordered order).run two = (all.ordered order).run two := byComputing

theorem inProof: ((all.ordered (Sql.the .pence).ascending).run two).map .id = [2, 1] :=
  let order: Sql.Order Job := { said = _ => "\"id\"", rank = job => (0, [job.pence.toInt]) }
  byComputing

theorem inProofMatch ∀ (flag: Bool): ((all.ordered (Sql.the .pence).ascending).run two).map .id = [2, 1] :=
  let order: Sql.Order Job := match flag with
    | True => { said = _ => "\"id\"", rank = job => (0, [job.pence.toInt]) }
    | False => (Sql.the .id).ascending
  byComputing

theorem someOrder: ∃ (order: Sql.Order Job) => ((all.ordered order).run two).map .id = [2, 1] :=
  Exists.Witness ({ said = _ => "\"id\"", rank = job => (0, [job.pence.toInt]) }: Sql.Order Job) byComputing

type Found = {
  flag: Bool,
  holds: ((all.where .id (Sql.is (if flag then 1 else 2))).run two).length = 1
}

def found (flag: Bool): Found := { flag, holds = cases flag then byComputing }

theorem lawByCases ∀ (flag: Bool): (found flag).flag = flag := byComputing

type AtMostOne = {
  id: Nat,
  holds: ((all.where .id (Sql.is id)).run two).length ≤ 1
}

theorem plusNothing ∀ (n: Nat): n + 0 = n := arithmetic

def atMostOne (n: Nat) (few: ((all.where .id (Sql.is n)).run two).length ≤ 1): AtMostOne :=
  { id = n + 0, holds = rewrite plusNothing n then few }

theorem lawByRewriting ∀ (n: Nat) (few: ((all.where .id (Sql.is n)).run two).length ≤ 1): (atMostOne n few).id = n :=
  arithmetic

theorem libraryReading: all.reading.means Kept two = two.jobs := byComputing

def ownReading: Sql.Reading Shop (List Job) := all.reading

theorem ownReadingMeans: ownReading.means Kept two = two.jobs := byComputing

def main (): {IO} () :=
  let orders := [throughIso, throughPut, inMatch False, copied onlyRank, nested.order, ownWay]
  IO.print "${orders.map (order => ((all.ordered order).run two).length)}, ${(noJob.apply two).isOk}"

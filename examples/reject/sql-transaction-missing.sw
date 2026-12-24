-- expect-error: E-REWRITE-NOTHING
-- A handler that needs a transaction and has none, and a proof that opens
-- one: the error says that the `Sql.transaction` is missing, and
-- `L-SPLIT-TRANSACTION` where. With the transaction this is
-- examples/accept/sql-keeps-race.sw.
import Std (Bool, Fail, List, Nat, Sql, Text, Throw)

type Runner = { id: Nat, withdrawn: Bool }
type Finish = { runner: Nat, seconds: Nat }
type Event = { runners: List Runner, finishes: List Finish }

def Runners.table: Sql.Table Event Runner :=
  Sql.table "runners"
    (.runners)
    (Sql.Shape.of ((id: Nat) (withdrawn: Bool) => { id, withdrawn }) |> .with (.id) |> .with (.withdrawn))
    (key := (.id))

def Finishes.table: Sql.Table Event Finish :=
  Sql.table "finishes"
    (.finishes)
    (Sql.Shape.of ((runner seconds: Nat) => { runner, seconds }) |> .with (.runner) |> .with (.seconds))
    (key := (.runner))

def runnerById (id: Nat): Sql.Query Event Runner := Runners.table.all |> .whereIs (.id) id

def record (runner seconds: Nat): Sql.Write Event := Finishes.table.insert { runner, seconds }

--| Everyone in the results is entered and has not withdrawn.
def Event.Fair (event: Event): Prop :=
  ∀ (f ∈ event.finishes) => ∃ (r ∈ event.runners) => r.id = f.runner ∧ r.withdrawn = False

--| The runner recorded is one of the event's, who hasn't withdrawn.
theorem recordFair ∀ (event after: Event) (id seconds: Nat) (runner: Runner) (before: event.Fair)
    (read: runner ∈ (runnerById id).rows event)
    (running: runner.withdrawn = False)
    (done: (record id seconds).apply event = Ok after):
    after.Fair :=
  let (entered, isIt) := Runners.table.all.whereSound ((Sql.is id).on (.id)) event runner read
  rewrite (record id seconds).savedIs event after done then
    (f member =>
      match member with
        | Inl new => (runner, entered, rewrite <- new then Sql.isSound (.id) id runner isIt, running)
        | Inr old => before f old)

--| Reads the runner, decides, and records the finish. There is a gap before
--| the write unless a transaction is put round it.
def finished (id seconds: Nat): {Sql Event, Fail, Throw Text} () := match (runnerById id).first.fetch with
  | None => Throw.throw "no runner has that number"
  | Some runner =>
    if runner.withdrawn then Throw.throw "that runner has withdrawn"
    else
      match (record id seconds).save with
        | Ok _ => ()
        | Err _ => Throw.throw "that runner has finished already"

--| The proof opens a transaction that `finished` doesn't have.
theorem finishedKeeps ∀ (event: Event) (way: Sql.Way) (id seconds: Nat) (before: event.Fair):
    Sql.keeps Event.Fair event way (() => Fail.toResult (() => Throw.toResult (() => finished id seconds))) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match read: (runnerById id).first.means way event with
          | None => before
          | Some runner =>
            match out: runner.withdrawn with
              | True => before
              | False =>
                match saved: (record id seconds).apply event with
                  | Ok after =>
                    recordFair event after id seconds runner before
                      (Sql.Query.firstFrom (runnerById id) way event runner read)
                      out
                      saved
                  | Err clash => before

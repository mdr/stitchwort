-- expect-error: E-TYPE-MISMATCH
-- The race's handler without its transaction (accept/sql-keeps-race.sw): the
-- proof one would try. The runner was read from `event`, and the finish is
-- saved in `now`, where the runner may have withdrawn since.
import Std (Fail, List, Nat, Option, Result, Sql, Text, Throw)

type Runner = { id: Nat, withdrawn: Bool }
type Finish = { runner: Nat, seconds: Nat }
type Event = { runners: List Runner, finishes: List Finish }

def Runners.table: Sql.Table Event Runner :=
  Sql.table "runners"
    (.runners)
    (Sql.Shape.of ((id: Nat) (withdrawn: Bool) => { id, withdrawn }) |> .with (.id) |> .with (.withdrawn))
    (whole := runner => byComputing)
    (key := (.id))

def Finishes.table: Sql.Table Event Finish :=
  Sql.table "finishes"
    (.finishes)
    (Sql.Shape.of ((runner seconds: Nat) => { runner, seconds }) |> .with (.runner) |> .with (.seconds))
    (whole := finish => byComputing)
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

theorem finishedKeeps ∀ (event: Event) (way: Sql.Way) (id seconds: Nat) (before: event.Fair):
    Sql.keeps Event.Fair event way (() => Fail.toResult (() => Throw.toResult (() => finished id seconds))) :=
  match read: (runnerById id).first.means way event with
    | None => before
    | Some runner =>
      match out: runner.withdrawn with
        | True => before
        | False => (
          before,
          now kept =>
            match saved: (record id seconds).apply now with
              | Ok after =>
                recordFair now after id seconds runner kept
                  (Sql.Query.firstFrom (runnerById id) way event runner read)
                  out
                  saved
              | Err clash => kept
        )

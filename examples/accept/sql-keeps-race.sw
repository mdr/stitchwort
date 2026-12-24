-- A handler that needs its transaction: `finished` reads that a runner is
-- still in the race, and records the finish. Inside one `Sql.transaction` it
-- keeps the rule that nobody in the results has withdrawn; without one it
-- doesn't, and `Sql.keeps` tells the two apart, where a theorem on
-- `Sql.onModel` holds of both. sql-keeps-no-transaction.sw in reject/ is the
-- proof one would try. The guide's chapter 14, "Handlers".
import Std (Bool, Fail, List, Nat, Option, Result, Sql, Text, Throw, Void)
import Std.Sql.Turn (Arrives, GoesOn)
import Std.Sql.Way (Kept)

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

def finishedTogether (id seconds: Nat): {Sql Event, Fail, Throw Text} () := Sql.transaction (() => finished id seconds)

--| In one transaction: kept.
theorem togetherKeeps ∀ (event: Event) (way: Sql.Way) (id seconds: Nat) (before: event.Fair):
    Sql.keeps Event.Fair event way (() => Fail.toResult (() => Throw.toResult (() => finishedTogether id seconds))) :=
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

--| Without it, the statement for a request that has the database to itself is
--| still true.
theorem aloneKeeps ∀ (event: Event) (way: Sql.Way) (id seconds: Nat) (before: event.Fair):
    ((Sql.onModel event way (() => Fail.toResult (() => Throw.toResult (() => finished id seconds)))).fst).Fair :=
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

--| One runner, and no results.
def oneRunner (withdrawn: Bool): Event := { runners = [{ id = 1, withdrawn }], finishes = [] }

--| And the statement with others about is false. The runner is still in the
--| race when the handler reads, and has withdrawn when it writes.
theorem apartDoesNot: ¬(∀ (event: Event) (way: Sql.Way) (id seconds: Nat) => event.Fair
      → Sql.keeps Event.Fair event way (() => Fail.toResult (() => Throw.toResult (() => finished id seconds)))) :=
  claimed =>
    let (_, others) := claimed (oneRunner False) Kept 1 9 (f none => Void.impossible none)
    let after: Event.Fair { oneRunner True | finishes = [{ runner = 1, seconds = 9 }] } :=
      others (oneRunner True) (f none => Void.impossible none)
    match after _ (Inl byComputing) with
      | (r, Inl same, _, running) =>
        Void.impossible (Bool.falseNotTrue (rewrite <- same at running then running.flipped))
      | (_, Inr none, _) => Void.impossible none

type Request = | Finishes (id seconds: Nat) | Withdraws (id: Nat)

--| Withdraws a runner who isn't in the results.
def withdrawn (id: Nat): {Sql Event, Fail, Throw Text} () := Sql.transaction (() =>
  if (Finishes.table.all |> .whereIs (.runner) id).any.fetch then Throw.throw "that runner has finished already"
  else
    match (Runners.table.set [Sql.to (.withdrawn) True] (.id) (Sql.is id)).save with
      | Ok _ => ()
      | Err _ => Throw.throw "not withdrawn")

test "the withdrawal comes between the read and the write: both are answered, and the results are wrong" :=
  let serve: Request → () → {Sql Event} Result (Result () Text) Text :=
    (match
      | Finishes id seconds => () => Fail.toResult (() => Throw.toResult (() => finished id seconds))
      | Withdraws id => () => Fail.toResult (() => Throw.toResult (() => withdrawn id)))
  let after := Sql.mixed serve (oneRunner False) [
    Arrives (Finishes 1 9) Kept,
    Arrives (Withdraws 1) Kept,
    GoesOn 0,
    GoesOn 1,
    GoesOn 0
  ]
  after.now == { runners = [{ id = 1, withdrawn = True }], finishes = [{ runner = 1, seconds = 9 }] }
    ∧ after.answered.map .answer == [Ok (Ok ()), Ok (Ok ())]

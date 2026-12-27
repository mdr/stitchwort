-- A worker that goes over a waiting list, each guest decided in a transaction of
-- their own: the place is taken because of what was counted there. Each guest is
-- a job by itself, `offer`, and the round only calls it for one after another,
-- so that a guest whose job fails doesn't stop the next. One theorem about the
-- job (`Sql.keepsThenWorkingAt`) is then enough, for `Sql.everyMixtureKeeps` is
-- about any number of jobs, one after another or at the same time as other
-- workers' and requests. (docs/guide, chapter 16; SW-8776)
import Std (Clock, Empty, Fail, IO, Instant, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Http (Client, Hole, Origin, Path, Problem)
import Std.Http.Method (Get)

@[sql]
type Place = { id: Nat, guest: Nat, since: Instant, pay: Option Text }

@[sql]
type Waiting = { guest: Nat }

type Course = { places: List Place, waiting: List Waiting }

def Places.table: Sql.Table Course Place := Sql.table .places (key := .id) |> .withMade .id
def Waiting.table: Sql.Table Course Waiting := Sql.table .waiting (key := .guest)

def wheels: Nat := 8

def taken: Sql.One Course Nat := Places.table.all.total Sql.count

def holding (guest: Nat) (since: Instant): Sql.Add Course := Places.table.add (id => { id, guest, since, pay = None })

def paidAt (id: Nat) (pay: Text): Sql.Write Course := Places.table.set [Sql.to .pay (Some pay)] .id (Sql.is id)

--| Holds a place for a guest, if one is free.
def claimed (guest: Nat) (now: Instant): {Sql Course, Fail} Option Nat := Throw.never (() =>
  Sql.transaction (() => if taken.fetch ≥ wheels then None else (holding guest now).save |> match some | Ok id => id))

def told (id: Nat) (answer: Result Text Problem): {Sql Course, Fail} () := match answer with
  | Err problem => Fail.fail problem.describe
  | Ok pay =>
    match (paidAt id pay).save with
      | Ok _ => ()
      | Err clash => Fail.fail "place ${id}: ${clash}"

--| Asks where the place is paid for, and writes it down.
def tell (api: Origin): (place: Option Nat) → {Client, Sql Course, Fail} ()
  | None => ()
  | Some id => told id (Client.call Get api (Path.from "pay" |> .hole (Hole.nat "place")) id Text)

--| The job: one guest of the list.
@[allow "split-transaction"] -- a call can't be in a transaction, and the second write takes no place
def offer (api: Origin) (guest: Nat): {Client, Clock, Sql Course, Fail} () :=
  let now := Clock.now ()
  tell api (claimed guest now)

--| Every guest who waits, one job each. A job that fails is logged, and the next is done.
@[allow "split-transaction"] -- `offer` counts again, in a transaction of its own
def round (api: Origin): {Client, Clock, Sql Course, Fail, IO} () := Waiting.table.all.fetch.forEach (waiting =>
  match Fail.toResult (() => offer api waiting.guest) with
    | Ok _ => ()
    | Err why => IO.printError "guest ${waiting.guest}: ${why}")

--| No more places are held than there are.
def Course.Fits (course: Course): Prop := course.places.length ≤ wheels

theorem claimedGives ∀ (course: Course) (way: Sql.Way) (guest: Nat) (now: Instant) (before: course.Fits):
    Sql.keepsGiving Course.Fits (_ => Unit) course way (Sql.outcome [r := Empty] (() => claimed guest now)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match free: taken.value course ≥ wheels with
      | True => (before, ())
      | False =>
        match ran: (holding guest now).onModel way.asked course with
          | Err _ => (before, ())
          | Ok (id, after) =>
            let saved := Sql.Add.onModelSaved _ _ course after id ran
            (rewrite (holding guest now).savedIs course id after saved then arithmetic, ())

theorem paidAtFits ∀ (id: Nat) (pay: Text): (paidAt id pay).Keeps Course.Fits := course after before done =>
  rewrite (paidAt id pay).savedIs course after done then arithmetic [List.lengthMap course.places _]

theorem tellSteps ∀ (api: Origin) (place: Option Nat): Sql.WorkerSteps Course.Fits (() => tell api place) :=
  match place with
    | None => _ _ => byComputing
    | Some id =>
      Sql.WorkerSteps.callThenSql
        [call := () => Client.call Get api (Path.from "pay" |> .hole (Hole.nat "place")) id Text]
        [next := told id]
        (match
          | Err _ => .impossible
          | Ok pay => now kept => (paidAtFits id pay).step kept (saved := byComputing) (refused := _ => .impossible))

--| One guest's job keeps the rule.
theorem offerKeeps ∀ (api: Origin) (guest: Nat) (course: Course) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (before: course.Fits):
    Sql.keeps Course.Fits course way (Sql.workerOutcome now answers (() => offer api guest)) :=
  Sql.keepsThenWorkingAt
    [first := claimed guest]
    [next := _ => tell api]
    (claimedGives course way guest now before)
    (place _ => tellSteps api place)

--| A job, at its own time, with what its call was answered.
type Job = { guest: Nat, now: Instant, answers: Client.Answers }

--| However many jobs are done, in whatever order and by however many workers, the course is never overfull.
theorem neverOverfull ∀ (api: Origin) (course: Course) (turns: List (Sql.Turn Job)) (before: course.Fits):
    let work := (job: Job) => Sql.workerOutcome job.now job.answers (() => offer api job.guest)
    (Sql.mixed work course turns).now.Fits :=
  Sql.everyMixtureKeeps Course.Fits _ course turns
    (job way now kept => offerKeeps api job.guest now way job.now job.answers kept)
    before

namespace Jobs.Tests
import Jobs (..)
import Jobs.Cli (Outcome.waiting, compare, stats)
import Std (Fail, List, Nat, Random, Result, State, Text)

def pauses: Pauses := { first = 1, longest = 4 }

def job (name: Text) (duration: Nat) (failures: Nat := 0) (allowed: Nat := 1) (priority: Nat := 0) (arrival: Nat := 0):
    Job :=
  { name, duration, failures, allowed, priority, arrival }

def pretend (jobs: List Job): (World, List Outcome) := simulate {} (() => runJobs byPriority pauses jobs)

def order (jobs: List Job): List Text := (pretend jobs).snd.map .job.name

def lines (jobs: List Job): List Text := (pretend jobs).fst.log.reverse.map .line

test "no jobs" := pretend [] == ({}, [])

test "a job that fails twice, and its pauses" :=
  lines [job "tea" 3 (failures := 2) (allowed := 3)]
    == ["[0] tea: try 1", "[3] tea: try 1 failed (failure 1 of 2)", "[3] tea: pausing for 1", "[4] tea: try 2",
      "[7] tea: try 2 failed (failure 2 of 2)", "[7] tea: pausing for 2", "[9] tea: try 3", "[12] tea: done after 3"]

test "never succeeds: given up after its last try, with no pause after it" :=
  let (world, outcomes) := pretend [job "x" 1 (failures := 99) (allowed := 5)]
  outcomes.map .ending == [{ tries = 5, succeeded = False }] ∧ world.waited == 1 + 2 + 4 + 4 ∧ world.worked == 5

test "priority, then arrival, then the file" :=
  order [
    job "a" 5,
    job "b" 1 (priority := 1) (arrival := 2),
    job "c" 1 (arrival := 1),
    job "d" 1 (priority := 1) (arrival := 1),
    job "e" 1 (arrival := 1)
  ]
    == ["a", "d", "b", "c", "e"]

test "two with the same name and priority" := order [job "a" 1, job "a" 1] == ["a", "a"]

test "waits for a job that comes later" :=
  lines [job "a" 1 (arrival := 9)] == ["[0] nothing to do until 9", "[9] a: try 1", "[10] a: done after 1"]

test "cancelled between two tries, and before the first" :=
  let (world, outcomes) :=
    pretend [{ job "a" 2 (failures := 9) (allowed := 9) | cancelled = Some 4 }, { job "b" 2 | cancelled = Some 4 }]
  outcomes.map .ending == [{ tries = 2, succeeded = False }, { tries = 0, succeeded = False }]
    ∧ world.log.head == Some { at = 7, event = Cancelled "b" 0 }

test "with cancelling, the policy can decide what succeeds" :=
  let jobs := [job "a" 5, { job "b" 1 | cancelled = Some 2 }]
  def done (policy: Policy): List Text :=
    (simulate {} (() => runJobs policy pauses jobs)).snd.filter (.ending.succeeded) |> .map .job.name
  done byPriority == ["a"] ∧ done shortestFirst == ["b", "a"]

test "the same jobs, shortest first" :=
  let (world, outcomes) := simulate {} (() => runJobs shortestFirst pauses [job "a" 5, job "b" 1])
  outcomes.map .job.name == ["b", "a"]
    ∧ world.log.reverse.head == Some { at = 0, event = Remark "shortest first: passing 1 by" }

test "until stops in a pause that is longer than what is left" :=
  let (world, result) :=
    simulate {} (() => until 7 (() => runJobs byPriority pauses [job "tea" 2 (failures := 9) (allowed := 9)]))
  result == None ∧ world.clock == 7

test "a budget stops before the try that is too much" :=
  let (world, spent) :=
    simulate {} (() => budgeted 5 (() => runJobs byPriority pauses [job "a" 2, job "b" 2, job "c" 2]))
  spent == { used = 4, result = None } ∧ world.worked == 4

test "a large budget changes nothing" :=
  let jobs := [job "a" 2 (failures := 1) (allowed := 2), job "b" 2]
  let (world, spent) := simulate {} (() => budgeted 6 (() => runJobs byPriority pauses jobs))
  (world, spent.result) == ((pretend jobs).fst, Some (pretend jobs).snd)

def sample: Text := """
  # the morning
  tea:    takes 3, fails 2, tries 3, priority 1

  été ☕:  takes 2, at 4
  """

test "reads a file" :=
  readJobs sample == [job "tea" 3 (failures := 2) (allowed := 3) (priority := 1), job "été ☕" 2 (arrival := 4)]

def refusal (text: Text): Result (List Job) Text := Fail.toResult (() => readJobs text)

test "errors name the line" :=
  ["a: takes 1\n\nb: takes x", "a takes 1", "a: fails 1", "a: takes 1, takes 2", "a: takes 1, tries 0",
        "a: takes 1, colour 3", ": takes 1", "a: takes"].map refusal
    == [
      Err "line 3: expected a whole number after 'takes', got 'x'",
      Err "line 1: expected 'name: takes N, …', got 'a takes 1'",
      Err "line 1: 'takes' is missing",
      Err "line 1: 'takes' is given twice",
      Err "line 1: a job needs at least one try",
      Err "line 1: unknown word 'colour', expected one of takes, fails, tries, priority, at, cancelled",
      Err "line 1: the job has no name",
      Err "line 1: expected a word and a number, got 'takes'"
    ]

-- Properties on random jobs: the guide has no property tests, so each makes its own from a seed.
def randomJob (): {State Nat} Job := {
  name = "j${Random.drawBelow 5}",
  duration = Random.drawBelow 6,
  failures = Random.drawBelow 5,
  allowed = Random.drawBetween (low := 1) (high := 5),
  priority = Random.drawBelow 3,
  arrival = Random.drawBelow 30
}

def randomJobs (seed: Nat): List Job := Random.eval seed (() => (0 ..< Random.drawBelow 12).map (_ => randomJob ()))

def everyRandom (holds: List Job → Bool): Bool := (0 ..< 100).all (holds ∘ randomJobs)

def descends: List Nat → Bool
  | [a, b, ..more] => a ≥ b && descends [b, ..more]
  | _ => True

test "random: every job is there once" := everyRandom (jobs => (pretend jobs).snd.map .job |> .sort == jobs.sort)
test "random: times never go down" := everyRandom (jobs => descends ((pretend jobs).fst.log.map .at))
test "random: the clock" := everyRandom (jobs =>
  let world := (pretend jobs).fst
  world.clock == world.worked + world.waited)
test "random: none starts before it arrives" :=
  everyRandom (jobs => (pretend jobs).snd.all (outcome => outcome.job.arrival <= outcome.started))

-- Handlers that don't play by the rules.
def forgets (prog: () → {Work | e} a): {e} Option a :=
  handle prog() with
    | return result => Some result
    | attempt _, _ => None

def twice (prog: () → {Work | e} a): {e} List a :=
  handle prog() with
    | return result => [result]
    | attempt _, resume => resume (Ok ()) ++ resume (Err "no")

def oneJob: List Job := [job "a" 1 (allowed := 2)]

test "a handler that never goes on" :=
  (simulate {} (() => forgets (() => runJobs byPriority pauses oneJob))).snd == None

test "a handler that goes on twice: every way the tries can end" :=
  (simulate {} (() => twice (() => runJobs byPriority pauses oneJob))).snd.map (.map .ending)
    == [[{ tries = 1, succeeded = True }], [{ tries = 2, succeeded = True }], [{ tries = 2, succeeded = False }]]

-- What is promised about the runner in the pretend world: for every policy, all pauses and any jobs.
namespace Jobs.Spec
import Jobs (..)
import Std (List, Nat, Option)

-- The program itself, run from the start of time.
def ran (policy: Policy) (pauses: Pauses) (jobs: List Job): (World, List Outcome) :=
  simulate {} (() => runJobs policy pauses jobs)

def world (policy: Policy) (pauses: Pauses) (jobs: List Job): World := (ran policy pauses jobs).fst

def outcomes (policy: Policy) (pauses: Pauses) (jobs: List Job): List Outcome := (ran policy pauses jobs).snd

-- (a) Every job of the file is in the result as often as it is in the file: once for each line.
def EveryJobOnce: Prop :=
  ∀ (policy: Policy) (pauses: Pauses) (jobs: List Job) (job: Job) => (outcomes policy pauses jobs).map .job
    |> .count (== job)
    = jobs.count (== job)

-- (b) No job is tried more often than it may be.
def NoTryTooMany: Prop :=
  ∀ (policy: Policy) (pauses: Pauses) (jobs: List Job) => ∀ (outcome ∈ outcomes policy pauses
      jobs) => outcome.ending.tries ≤ outcome.job.allowed

-- The entries of a log, newest first: none is later than `time`, and none later than the one that came after it.
def NewestFirst (time: Nat): List Entry → Prop
  | [] => Unit
  | [entry, ..older] => entry.at ≤ time ∧ NewestFirst entry.at older

-- (c) The log's times never go down, and none is after the end.
def TimesNeverGoDown: Prop :=
  ∀ (policy: Policy) (pauses: Pauses) (jobs: List Job) => NewestFirst
    (world policy pauses jobs).clock
    (world policy pauses jobs).log

-- (d) The clock at the end is what was worked and what was waited, and what was worked is every job's tries.
def ClockAddsUp: Prop :=
  ∀ (policy: Policy) (pauses: Pauses) (jobs: List Job) => (world policy pauses jobs).clock
    = (world policy pauses jobs).worked + (world policy pauses jobs).waited
    ∧ (world policy pauses jobs).worked
      = (outcomes policy pauses jobs).sumBy (outcome => outcome.ending.tries * outcome.job.duration)

-- (e) A job that nobody cancels succeeds exactly when it fails fewer times than it has tries, and one that is
-- cancelled never does better.
def SucceedsIfItCan: Prop :=
  ∀ (policy: Policy) (pauses: Pauses) (jobs: List Job) => ∀ (outcome ∈ outcomes policy pauses
      jobs) => (outcome.job.cancelled = None
    → (outcome.ending.succeeded = True ↔ outcome.job.failures < outcome.job.allowed))
    ∧ (outcome.ending.succeeded → outcome.job.failures < outcome.job.allowed)

-- (f) A budget of at least the work there is changes nothing: the same world and the same result.
def BudgetChangesNothing: Prop :=
  ∀ (policy: Policy) (pauses: Pauses) (jobs: List Job) (budget: Nat) => (world policy pauses jobs).worked ≤ budget
    → simulate {} (() => budgeted budget (() => runJobs policy pauses jobs))
      = (
        world policy pauses jobs,
        { used = (world policy pauses jobs).worked, result = Some (outcomes policy pauses jobs) }
      )

-- Those that succeeded, of the jobs that nobody cancels.
def succeeded (policy: Policy) (pauses: Pauses) (jobs: List Job): List Job :=
  (outcomes policy pauses jobs).filter (outcome => outcome.job.cancelled == None && outcome.ending.succeeded)
    |> .map .job

-- (g) Whatever the policy, the same jobs succeed of those that nobody cancels, though perhaps in another order.
-- (A job cancelled at some time may be done before it under one policy and not under another.)
def PolicyDoesNotDecide: Prop :=
  ∀ (one other: Policy) (pauses: Pauses) (jobs: List Job) => (succeeded one pauses jobs).Perm
    (succeeded other pauses jobs)

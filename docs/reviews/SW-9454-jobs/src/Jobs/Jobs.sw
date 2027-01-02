-- Made-up jobs, and the runner: written against three abilities, a clock, a log and work, and nothing else.
namespace Jobs
import Std (Bool, List, Nat, Option, Result, Text)

type Job = {
  name: Text,
  duration: Nat,
  failures: Nat,
  allowed: Nat,
  priority: Nat,
  arrival: Nat,
  cancelled: Option Nat := None
}

def Job.isCancelled (job: Job) (time: Nat): Bool := job.cancelled.any (<= time)

-- The pause after a first failure, and the longest one: it doubles in between.
type Pauses = { first: Nat := 1, longest: Nat := 60 }

def Pauses.next (pauses: Pauses) (pause: Nat): Nat := Nat.min (pause * 2) pauses.longest

type Event =
  | Trying (name: Text) (number: Nat)
  | Failed (name: Text) (number: Nat) (why: Text)
  | Pausing (name: Text) (pause: Nat)
  | Succeeded (name: Text) (tries: Nat)
  | GaveUp (name: Text) (tries: Nat)
  | Cancelled (name: Text) (tries: Nat)
  | Idle (until: Nat)
  | Remark (text: Text)

ability Clock where
  now: () → {Clock} Nat
  wait: Nat → {Clock} ()

ability Log where
  say: Event → {Log} ()

-- One try of a job, the first being number 1.
ability Work where
  attempt: (Job, Nat) → {Work} Result () Text

type Ending = { tries: Nat, succeeded: Bool }

type Outcome = { job: Job, started: Nat, ending: Ending }

-- Which of the jobs that are ready goes next, as a position in the list. They are in order of arrival.
type Policy = (time: Nat) → (ready: List Job) → {Log} Nat

def runJob (pauses: Pauses) (job: Job) (made pause: Nat): (left: Nat) → {Clock, Log, Work} Ending
  | 0 =>
    say (GaveUp job.name made)
    { tries = made, succeeded = False }
  | Succ left =>
    if job.isCancelled (now ()) then
      say (Cancelled job.name made)
      { tries = made, succeeded = False }
    else
      say (Trying job.name (made + 1))
      match attempt (job, made + 1) with
        | Ok _ =>
          say (Succeeded job.name (made + 1))
          { tries = made + 1, succeeded = True }
        | Err why =>
          say (Failed job.name (made + 1) why)
          if left != 0 then rest job pause
          runJob pauses job (made + 1) (pauses.next pause) left

def rest (job: Job) (pause: Nat): {Clock, Log} () :=
  say (Pausing job.name pause)
  wait pause

-- The time, once it is at least `time`.
def waitUntil (time: Nat): {Clock, Log} Nat :=
  let before := now ()
  if before < time then
    say (Idle time)
    wait (time - before)
  now ()

-- The item at a position, the last one if the list is shorter, and the others in their order.
def pick (first: Job) (others: List Job) (position: Nat): (Job, List Job) := match position, others with
  | Succ before, [second, ..more] =>
    let (picked, left) := pick second more before
    (picked, [first, ..left])
  | _, _ => (first, others)

theorem pickLength ∀ (first: Job) (others: List Job) (position: Nat):
    (pick first others position).snd.length = others.length :=
  match position, others with
    | Succ before, [second, ..more] => arithmetic [pickLength second more before]
    | Zero, _ => byComputing
    | Succ _, [] => byComputing

-- Runs the jobs of a queue, which is in order of arrival, one at a time.
def runQueue (policy: Policy) (pauses: Pauses) (queue: List Job): {Clock, Log, Work} List Outcome
    decreasing queue.length
:=
  match queue with
    | [] => []
    | [first, ..others] =>
      let started := waitUntil first.arrival
      let position := policy started [first, ..others.takeWhile (.arrival <= started)]
      let picked := pick first others position
      let ending := runJob pauses picked.fst 0 (Nat.min pauses.first pauses.longest) picked.fst.allowed
      let later := runQueue policy pauses picked.snd [decreasing := arithmetic [pickLength first others position]]
      [{ job = picked.fst, started, ending }, ..later]

def runJobs (policy: Policy) (pauses: Pauses) (jobs: List Job): {Clock, Log, Work} List Outcome :=
  runQueue policy pauses (jobs.sortOn .arrival)

-- The command line.
namespace Jobs.Cli
import Jobs (..)
import Std (ExitStatus, Fail, Files, IO, List, Nat, Option, State, Text)

def pauses: Pauses := { first = 1, longest = 60 }

-- Runs with the log printed as it goes, in pretend time: the world afterwards and the result.
def printing (prog: () → {Clock, Log, Work, IO} a): {IO} (World, a) :=
  State.run {} (() => pretendWork (() => printLog (() => pretendClock prog)))

def summary (world: World) (outcomes: List Outcome): Text :=
  let done := outcomes.count (.ending.succeeded)
  "${done} of ${outcomes.length} done, ${outcomes.length - done} given up, at ${world.clock} (worked ${world.worked}, waited ${world.waited})"

def run (jobs: List Job): {IO} () :=
  let (world, outcomes) := printing (() => runJobs byPriority pauses jobs)
  IO.print (summary world outcomes)

def runUntil (limit: Nat) (jobs: List Job): {IO} () :=
  match printing (() => until limit (() => runJobs byPriority pauses jobs)) with
    | (world, Some outcomes) => IO.print (summary world outcomes)
    | (world, None) => IO.print "stopped at ${limit} with jobs left (worked ${world.worked}, waited ${world.waited})"

def runBudget (budget: Nat) (jobs: List Job): {IO} () :=
  let (_, spent) := printing (() => budgeted budget (() => runJobs byPriority pauses jobs))
  match spent.result with
    | Some _ => IO.print "used ${spent.used} of ${budget}"
    | None => IO.print "stopped: used ${spent.used} of ${budget}, and the next try needs more"

def Outcome.waiting (outcome: Outcome): Nat := outcome.started - outcome.job.arrival

def statsLine (outcome: Outcome): Text :=
  let ending := if outcome.ending.succeeded then "done" else "given up"
  "${outcome.job.name}: waited ${outcome.waiting}, tries ${outcome.ending.tries}, ${ending}"

def stats (jobs: List Job): List Text :=
  let (world, outcomes) := simulate {} (() => runJobs byPriority pauses jobs)
  [..outcomes.map statsLine, summary world outcomes]

def compareLine (name: Text) (policy: Policy) (jobs: List Job): Text :=
  let (world, outcomes) := simulate {} (() => runJobs policy pauses jobs)
  let waited := outcomes.sumBy .waiting
  "${name}: waiting ${waited} in all, longest ${outcomes.maximumOf .waiting |> .getOrElse 0}; ${summary world outcomes}"

def compare (jobs: List Job): List Text :=
  [compareLine "by priority" byPriority jobs, compareLine "shortest first" shortestFirst jobs]

def load (path: Text): {Files, Fail} List Job :=
  Fail.context path (() => readJobs ((Files.read path.toPath).mapError .show |> .orFail))

def usage: Text := "usage: jobs run FILE [--until T | --budget N] | jobs stats FILE | jobs compare FILE"

def main(): {IO, Fail} ExitStatus := Files.onDisk (() =>
  match IO.args () with
    | ["run", file] => (run (load file); ExitStatus.success)
    | ["run", file, "--until", time] =>
      runUntil (time.toNat.orFail "--until takes a whole number, got '${time}'") (load file)
      ExitStatus.success
    | ["run", file, "--budget", budget] =>
      runBudget (budget.toNat.orFail "--budget takes a whole number, got '${budget}'") (load file)
      ExitStatus.success
    | ["stats", file] => ((stats (load file)).forEach IO.print; ExitStatus.success)
    | ["compare", file] => ((compare (load file)).forEach IO.print; ExitStatus.success)
    | _ => (IO.printError usage; ExitStatus.of 2))

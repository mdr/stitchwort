--| The command line.
namespace Mk.Cli
import Mk (..)
import Std (ExitStatus, Files, IO, List, Option, Result, Set, Text, Throw)

--| Exit statuses, as `make -q` has them: 0 for nothing to say, 1 for a cycle
--| found or something out of date, 2 for a mistake.
def trouble: ExitStatus := ExitStatus.of 2

def usage: Text := """
  usage: mk order FILE TARGET
         mk stale FILE STAMPS TARGET
         mk levels FILE TARGET
         mk why FILE STAMPS TARGET
         mk cycles FILE
  """

def load (name: Text) (read: Text → {Throw Mistake} a): {Files, Throw Text} a :=
  let text := match Files.read name.toPath with
    | Ok text => text
    | Err error => Throw.throw "${error}"
  Throw.mapError (mistake => "${name}:${mistake.line}: ${mistake.problem.describe}") (() => read text)

def loadGraph (file: Text): {Files, Throw Text} Graph := (load file readRules).graph

def showCycle (cycle: List Text): Text := [..cycle, ..cycle.take 1].joinWith " -> "

--| The plan for `target`, which has a rule.
def planFor (graph: Graph) (target: Text): {Throw Text} Done := match graph.plan target with
  | Looped cycle => Throw.throw "a cycle: ${showCycle cycle}"
  | Finished done => done

def noRule (target: Text): Text := "no rule for '${target}'"

def showReason: (Text, Reason) → Text
  | (name, Phony) => "${name} is phony"
  | (name, Missing) => "${name} doesn't exist"
  | (name, Older need) => "${name} is older than ${need}"
  | (name, Rebuilt need) => "${name} needs ${need}, which is rebuilt"

--| The lines to print, and whether all is well.
type Answer = { lines: List Text, clean: Bool }

def planStale (file stampFile target: Text): {Files, Throw Text} (Graph, Stamps, Set Text, Done) :=
  let rules := load file readRules
  let (graph, phony) := (rules.graph, rules.phony)
  let stamps := load stampFile readStamps
  if target ∉ graph && target ∉ stamps then Throw.throw (noRule target)
  let done := planFor graph target
  match done.lost graph stamps phony with
    | [(need, name), .._] => Throw.throw "${noRule need}, which ${name} needs and which doesn't exist"
    | [] => (graph, stamps, phony, done)

def answer (arguments: List Text): {Files, Throw Text} Answer := match arguments with
  | ["order", file, target] =>
    let graph := loadGraph file
    if target ∉ graph then Throw.throw (noRule target)
    { lines = (planFor graph target).order, clean = True }
  | ["levels", file, target] =>
    let graph := loadGraph file
    if target ∉ graph then Throw.throw (noRule target)
    { lines = (planFor graph target).levels graph |> .map (.joinWith " "), clean = True }
  | ["stale", file, stampFile, target] =>
    let (graph, stamps, phony, done) := planStale file stampFile target
    let lines := done.stale graph stamps phony
    { lines, clean = lines.isEmpty }
  | ["why", file, stampFile, target] =>
    let (graph, stamps, phony, done) := planStale file stampFile target
    match done.why graph stamps phony target with
      | [] => { lines = ["${target} is up to date"], clean = True }
      | chain => { lines = chain.map showReason, clean = False }
  | ["cycles", file] =>
    match (loadGraph file).cycle with
      | None => { lines = [], clean = True }
      | Some cycle => { lines = [showCycle cycle], clean = False }
  | _ => Throw.throw usage.trim

def program (): {IO, Files} ExitStatus :=
  let arguments := IO.args()
  match Throw.toResult (() => answer arguments) with
    | Ok { lines, clean } =>
      lines.forEach IO.print
      if clean then ExitStatus.success else ExitStatus.failure
    | Err message =>
      IO.printError "mk: ${message}"
      trouble

def main (): {IO} ExitStatus := Files.onDisk program

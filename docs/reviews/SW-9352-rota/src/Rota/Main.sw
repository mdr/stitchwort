-- The commands.
namespace Rota.Main
import Rota (..)
import Rota.Check (..)
import Rota.Choose (..)
import Rota.Plan (..)
import Rota.Print (..)
import Rota (Read)
import Rota.Read (Mistake)
import Std (ExitStatus, Files, IO, List, Option, Result, Text)

-- Dead ends before the search gives up, and rotas compared for the fairest.
def patience: Nat := 20000
def compared: Nat := 1000
def counted: Nat := 1000

type Answer =
  | Fairest (rota: Rota) (of: Nat)
  | NoRota (stuck: Option Stuck)
  | DontKnow

def Problem.make (problem: Problem): Answer :=
  let found := best problem.cost compared Stuck.further patience (() => problem.plan)
  match found.kept.answer, found.status with
    | Some rota, _ => Fairest rota found.kept.seen
    | None, Tired => DontKnow
    | None, _ => NoRota found.furthest

def Problem.count (problem: Problem): (Nat, Status) :=
  let found := upTo counted Stuck.further patience (() => problem.plan)
  (found.kept.length, found.status)

type Report = { lines: List Text, ok: Bool }

def makeReport (problem: Problem): Report := match problem.make with
  | Fairest rota of => {
    lines = [
      ..byDay problem rota,
      "",
      ..(byPerson problem rota).map (line => "# ${line}"),
      "# the fairest of ${of}: ${rota.spread problem.people} between the most shifts and the fewest",
      for duty in rota.unmet => "# ${duty.person.name} asked for ${duty.shift.day} off"
    ],
    ok = True
  }
  | NoRota (Some stuck) => { lines = stuck.explain, ok = False }
  | NoRota None => { lines = ["There is no rota."], ok = False }
  | DontKnow =>
    { lines = ["No rota found, and the search gave up after ${patience} dead ends: there may be one."], ok = False }

def checkReport (problem: Problem) (rota: Rota): Report := match problem.broken rota with
  | [] => { lines = ["The rota keeps every rule."], ok = True }
  | broken => { lines = broken.map .explain, ok = False }

def countReport (problem: Problem): Report := match problem.count with
  | (count, Looking) => { lines = ["${count}"], ok = True }
  | (count, Satisfied) => { lines = ["${count} or more"], ok = True }
  | (count, Tired) => { lines = ["${count} found before the search gave up"], ok = False }

def usage: Text := "usage: rota make FILE | rota check FILE ROTA | rota count FILE"

def readFile (path: Text) (parser: Text → Result a (List Mistake)): {Files} Result a (List Text) :=
  match Files.read path.toPath with
    | Err error => Err ["${error}"]
    | Ok text =>
      (parser text).mapError (mistakes => mistakes.map (mistake => "${path}:${mistake.line}: ${mistake.message}"))

def command (arguments: List Text): {Files} Result Report (List Text) := match arguments with
  | ["make", file] => (readFile file Read.problem).map makeReport
  | ["count", file] => (readFile file Read.problem).map countReport
  | ["check", file, rotaFile] =>
    let problem <- readFile file Read.problem
    let rota <- readFile rotaFile (Read.rota problem)
    Ok (checkReport problem rota)
  | _ => Err [usage]

def main(): {IO} ExitStatus := Files.onDisk (() =>
  match command (IO.args ()) with
    | Ok report =>
      report.lines.forEach IO.print
      if report.ok then ExitStatus.success else ExitStatus.failure
    | Err lines =>
      lines.forEach IO.printError
      ExitStatus.of 2)

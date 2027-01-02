-- The command line. Exit status: 0 when the question was answered, 1 when the
-- file can't be read or has a mistake, 2 when the command is used wrongly.
namespace Agenda.Main
import Agenda (..)
import Std (Date, ExitStatus, Files, IO, List, Nat, Option, Path, Result, Text)

def usage: Text := """
  usage: agenda show FILE FROM TO        what happens from FROM to TO
         agenda next FILE DATE           the next event on or after DATE
         agenda clashes FILE FROM TO     the pairs of events that overlap
         agenda free FILE DATE MINUTES   gaps of MINUTES or more, 09:00 to 17:00
  Dates are written 2027-01-31.
  """

def twoDigits (n: Nat): Text := if n < 10 then "0${n}" else "${n}"

def clock (minute: Nat): Text := "${twoDigits (minute / 60)}:${twoDigits (minute % 60)}"

def spanText (time: Interval): Text :=
  if time.stop <= 1440 then "${clock time.start}-${clock time.stop}"
  else "${clock time.start}-${clock (time.stop - 1440)}+1"

def occurrenceText (o: Occurrence): Text := "${o.date} ${spanText o.time} ${o.title}"

type Question =
  | Show (from: Date) (to: Date)
  | Next (from: Date)
  | Clashes (from: Date) (to: Date)
  | Free (date: Date) (minutes: Nat)

def parseArguments (arguments: List Text): Result (Text, Question) Text := match arguments with
  | ["show", file, from, to] =>
    let first <- dateOf from
    let last <- dateOf to
    Ok (file, Show first last)
  | ["next", file, from] =>
    let first <- dateOf from
    Ok (file, Next first)
  | ["clashes", file, from, to] =>
    let first <- dateOf from
    let last <- dateOf to
    Ok (file, Clashes first last)
  | ["free", file, day, minutes] =>
    let date <- dateOf day
    let least <- numberOf minutes
    Ok (file, Free date least)
  | _ => Err "expected show, next, clashes or free, with their arguments"

def answer (events: List Event) (question: Question): List Text := match question with
  | Show from to => (show events from to).map occurrenceText
  | Next from => [(next events from).map occurrenceText |> .getOrElse "nothing on or after ${from}"]
  | Clashes from to =>
    (clashes events from to).map ((a, b) => "${a.date} ${spanText a.time} ${a.title} / ${spanText b.time} ${b.title}")
  | Free date minutes => (free events date minutes).map spanText

def agenda (arguments: List Text): {IO, Files} ExitStatus := match parseArguments arguments with
  | Err problem =>
    IO.printError "agenda: ${problem}"
    IO.printError usage
    ExitStatus.of 2
  | Ok (file, question) =>
    match Files.read file.toPath with
      | Err error =>
        IO.printError "agenda: ${error}"
        ExitStatus.failure
      | Ok text =>
        match readEvents text with
          | Err problem =>
            IO.printError "agenda: ${file}: ${problem}"
            ExitStatus.failure
          | Ok events =>
            (answer events question).forEach IO.print
            ExitStatus.success

def main(): {IO} ExitStatus := Files.onDisk (() => agenda (IO.args ()))

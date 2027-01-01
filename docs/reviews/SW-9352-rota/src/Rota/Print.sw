-- Everything the program prints.
namespace Rota.Print
import Rota (..)
import Rota.Check (..)
import Rota.Plan (Objection, Stuck)
import Std (Finite, List, Nat, Text)

def clock (minutes: Nat): Text :=
  let twoDigits := n => if n < 10 then "0${n}" else "${n}"
  "${twoDigits (minutes / 60)}:${twoDigits (minutes % 60)}"

def Shift.times (shift: Shift): Text :=
  let end := shift.start + shift.length
  "${clock shift.start}-${clock (if end <= minutesInDay then end else end - minutesInDay)}"

def Shift.label (shift: Shift): Text := "${shift.day} ${shift.times} ${shift.skill}"

-- The rota as `check` reads it: a line for each shift, in the order of the week.
def byDay (problem: Problem) (rota: Rota): List Text :=
  [ for shift in problem.shifts.sortOn .begins =>
    "${shift.label}: ${(rota.peopleOn shift).map (person => "${person.name}") |> .joinWith ", "}" ]

-- A row for each person and a column for each day.
def byPerson (problem: Problem) (rota: Rota): List Text :=
  let rows :=
    [ for person in problem.people =>
      [
        "${person.name}",
        for day in (Finite.all: List Day) => (rota.shiftsOf person).filter (.day == day)
          |> .sortOn .begins
          |> .map .times
          |> .joinWith " "
      ] ]
  let table := [["", ..(Finite.all: List Day).map (day => "${day}")], ..rows]
  let widths := table.transpose.map (column => column.map .length |> .maximum |> .getOrElse 0)
  table.map (row => row.zipWith widths (cell width => cell.padRight width ' ') |> .joinWith "  " |> .trimEnd)

def Objection.reason (objection: Objection): Text := match objection with
  | Objection.Unskilled => "hasn't the skill"
  | Objection.Away => "is away"
  | AlreadyOn => "is already on it"
  | HasEnough shifts => "has ${shifts} shifts already"
  | Objection.TooClose other => "would be too close to ${other.label}"
  | Objection.TooManyNights => "would work too many nights in a row"
  | NotWith other => "can't work with ${other}"

def Stuck.explain (stuck: Stuck): List Text := [
  "There is no rota. The search came furthest with ${stuck.placed} duties given out, and stopped at",
  "${stuck.shift.label}, which needs ${stuck.shift.needs}:",
  for (name,
    objections) in stuck.why => "  ${name} ${if objections.isEmpty then "could, but that led nowhere either" else objections.map .reason |> .joinWith ", "}"
]

def Broken.explain: Broken → Text
  | WrongNumber shift working => "${shift.label} needs ${shift.needs} and has ${working}"
  | Twice duty => "${duty.person.name} is on ${duty.shift.label} twice"
  | Broken.Unskilled duty => "${duty.person.name} hasn't the skill for ${duty.shift.label}"
  | Broken.Away duty => "${duty.person.name} is away on ${duty.shift.day}: ${duty.shift.label}"
  | TooManyShifts person shifts => "${person.name} has ${shifts} shifts"
  | Broken.TooClose person one other => "${person.name} has too little rest between ${one.label} and ${other.label}"
  | Broken.TooManyNights person => "${person.name} works too many nights in a row"
  | Together shift one other => "${one.name} and ${other.name} are together on ${shift.label}"

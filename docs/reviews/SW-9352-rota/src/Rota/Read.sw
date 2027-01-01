-- Reading the two files: the problem, and a rota for it. Every mistake is
-- reported with its line.
namespace Rota.Read
import Rota (..)
import Std (Either, Fail, List, Nat, NonEmptyList, Option, Parse, Result, Text)
import Std.Parse (char, natDigits, spaces, spaces1, text)

type Mistake = { line: Nat, message: Text }

type Entry =
  | PersonEntry (person: Person)
  | ShiftEntry (shift: Shift)
  | ShiftsEach (most: Nat)
  | RestHours (least: Nat)
  | NightsInRow (most: Nat)
  | Apart (one other: Name)

type Numbered (a: Type) = { line: Nat, item: a }

def word (what: Text): {Parse Char} Text := Parse.takeWhile1 what (c => c.isAsciiAlphanumeric || c == '-' || c == '_')

def name(): {Parse Char} Name := Name (word "a name")

def comma(): {Parse Char} () :=
  spaces()
  char ','
  spaces()

def day(): {Parse Char} Day := Parse.pickBy [Mon, Tue, Wed, Thu, Fri, Sat, Sun] (day => "${day}")

-- A time of day, in minutes: `07:30`, and `24:00` for the end of the day.
def time(): {Parse Char} Nat :=
  let hours := natDigits 2 2
  char ':'
  let minutes := natDigits 2 2
  let time := hours * 60 + minutes
  Parse.ensure (minutes < 60 && time <= minutesInDay) "there is no such time of day"
  time

-- `Mon 22:00-06:00 nurse`. A shift that doesn't end later in the day than it
-- begins ends on the next day.
def slot (needs: () → {Parse Char} Nat): {Parse Char} Shift :=
  let day := day()
  spaces1()
  let start := time()
  Parse.ensure (start < minutesInDay) "a shift can't begin at 24:00"
  char '-'
  let end := time()
  spaces1()
  let skill := Skill (word "a skill")
  let needs := needs()
  { day, start, length = if start < end then end - start else end + minutesInDay - start, skill, needs }

def person(): {Parse Char} Entry :=
  text "person "
  let name := name()
  char ':'
  spaces()
  let skills := Parse.sepBy1 (() => Skill (word "a skill")) comma
  let away := Parse.optional (() =>
    spaces()
    text "; away "
    Parse.sepBy1 day comma)
  let wishes := Parse.optional (() =>
    spaces()
    text "; wishes "
    Parse.sepBy1 day comma)
  PersonEntry {
    name,
    skills = skills.toList,
    away = [for days in away, day in days => day],
    wishes = [for days in wishes, day in days => day]
  }

def shift(): {Parse Char} Entry :=
  text "shift "
  let shift := slot (() =>
    spaces1()
    Parse.nat())
  Parse.ensure (shift.needs > 0) "a shift needs at least one person"
  ShiftEntry shift

def rule(): {Parse Char} Entry := Parse.oneOf [
  () =>
    text "at most "
    let most := Parse.nat()
    spaces1()
    Parse.oneOf [
      () =>
        text "shifts a week"
        ShiftsEach most,
      () =>
        text "nights in a row"
        NightsInRow most
    ],
  () =>
    text "at least "
    let least := Parse.nat()
    text " hours between shifts"
    RestHours least,
  () =>
    text "apart "
    let one := name()
    spaces1()
    Apart one (name())
]

def entry(): {Parse Char} Entry :=
  let entry := Parse.oneOf [person, shift, rule]
  spaces()
  entry

-- Each line that isn't blank or a comment, read by `parser`.
def eachEntry (input: Text) (parser: () → {Parse Char} a): (List Mistake, List (Numbered a)) :=
  let lines :=
    [ for (index, line) in input.lines.withIndex,
          if line.trim != "",
          if !(line.trim.startsWith "#") =>
      ({ line = index + 1, item = line }: Numbered Text) ]
  let both := lines.partitionMap (numbered =>
    match Fail.toResult (() => Parse.line numbered.item.trimEnd parser) with
      | Err message => Left { line = numbered.line, message }
      | Ok item => Right { line = numbered.line, item })
  (both.fst, both.snd)

-- The second line that says the same thing as an earlier one.
def repeated (same: a → a → Bool) (describe: a → Text) (entries: List (Numbered a)): List Mistake :=
  [ for entry in entries,
        earlier in entries.find (other => other.line < entry.line && same other.item entry.item) =>
    { line = entry.line, message = "${describe entry.item} is already on line ${earlier.line}" } ]

def Entry.sameAs (one other: Entry): Bool := match one, other with
  | PersonEntry a, PersonEntry b => a.name == b.name
  | ShiftEntry a, ShiftEntry b => { a | needs = b.needs } == b
  | ShiftsEach _, ShiftsEach _ => True
  | RestHours _, RestHours _ => True
  | NightsInRow _, NightsInRow _ => True
  | _, _ => False

def Entry.label: Entry → Text
  | PersonEntry person => "${person.name}"
  | ShiftEntry _ => "this shift"
  | _ => "this rule"

def problem (input: Text): Result Problem (List Mistake) :=
  let (unread, entries) := eachEntry input entry
  let people := entries.filterMap (match some | { item = PersonEntry person, .. } => person)
  let known := people.map .name
  let unknown :=
    [ for some { line, item = Apart one other } in entries,
          name in [one, other],
          if name ∉ known =>
      ({ line, message = "there is no person called ${name}" }: Mistake) ]
  let alone :=
    [ for some { line, item = Apart one other } in entries,
          if one == other =>
      ({ line, message = "${one} can't be kept apart from themselves" }: Mistake) ]
  let mistakes := [..unread, ..repeated Entry.sameAs Entry.label entries, ..unknown, ..alone]
  if !mistakes.isEmpty then Err (mistakes.sortOn .line)
  else
    Ok {
      people,
      shifts = entries.filterMap (match some | { item = ShiftEntry shift, .. } => shift),
      rules = entries.foldLeft {} (rules entry => rules.with entry.item)
    }

def Rules.with (rules: Rules) (entry: Entry): Rules := match entry with
  | ShiftsEach most => { rules | shiftsEach = most }
  | RestHours least => { rules | restHours = least }
  | NightsInRow most => { rules | nightsInRow = most }
  | Apart one other => { rules | apart = [..rules.apart, (one, other)] }
  | PersonEntry _ | ShiftEntry _ => rules

-- A line of a rota: `Mon 07:00-15:00 nurse: Ada, Bo`.
def team(): {Parse Char} (Shift, List Name) :=
  let shift := slot (() => 0)
  char ':'
  spaces()
  let names := Parse.optional (() => Parse.sepBy1 name comma)
  (shift, [for names in names, name in names => name])

def rota (problem: Problem) (input: Text): Result Rota (List Mistake) :=
  let (unread, teams) := eachEntry input team
  let read := [for { line, item = (shift, names) } in teams => (line, problem.shifts.find (sameShift shift), names)]
  let unknownShifts :=
    [for (line, found, _) in read, if found.isNone => ({ line, message = "the problem has no such shift" }: Mistake)]
  let unknownPeople :=
    [ for (line, _, names) in read,
          name in names,
          if (problem.people.find (.name == name)).isNone =>
      ({ line, message = "there is no person called ${name}" }: Mistake) ]
  let twice := repeated (one other => sameShift one.fst other.fst) (_ => "this shift") teams
  let mistakes := [..unread, ..unknownShifts, ..unknownPeople, ..twice]
  if !mistakes.isEmpty then Err (mistakes.sortOn .line)
  else
    Ok
      [ for some (_, Some shift, names) in read,
            name in names,
            person in problem.people.find (.name == name) =>
        { shift, person } ]

def sameShift (one other: Shift): Bool := { one | needs = other.needs } == other

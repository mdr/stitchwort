-- The file format: one event a line, its fields separated by `|`.
--
--   Dentist | 2027-01-12 | 540 to 600
--   Standup | 2027-01-04 | 555 to 570 | every 1 weeks on Mon Tue | until 2027-06-30 | except 2027-04-05
--   Rent    | 2027-01-31 | 0 to 10    | every 1 months on day 31 | 12 times
--   Board   | 2027-01-01 | 600 to 720 | every 3 months on last Fri
--
-- Blank lines and lines that start with `#` are skipped.
namespace Agenda
import Std (Date, List, Nat, Option, Result, Text)
import Std.Date.Weekday (..)

def Which.word: Which → Text
  | First => "first"
  | Second => "second"
  | Third => "third"
  | Fourth => "fourth"
  | Fifth => "fifth"
  | Last => "last"

def Which.read: Text → Option Which := match some
  | "first" => First
  | "second" => Second
  | "third" => Third
  | "fourth" => Fourth
  | "fifth" => Fifth
  | "last" => Last

def dayWord: Date.Weekday → Text
  | Monday => "Mon"
  | Tuesday => "Tue"
  | Wednesday => "Wed"
  | Thursday => "Thu"
  | Friday => "Fri"
  | Saturday => "Sat"
  | Sunday => "Sun"

def readDay: Text → Option Date.Weekday := match some
  | "Mon" => Monday
  | "Tue" => Tuesday
  | "Wed" => Wednesday
  | "Thu" => Thursday
  | "Fri" => Friday
  | "Sat" => Saturday
  | "Sun" => Sunday

--| The words of a field. Not `Text.words`, which the library proves nothing of.
def wordsOf (field: Text): List Text := (field.split ' ').toList.filter (!= "")

def dateOf (word: Text): Result Date Text := (Date.read word).toResult "'${word}' is not a date such as 2027-01-31"

def numberOf (word: Text): Result Nat Text := word.toNat.toResult "'${word}' is not a number"

def stepOf (word: Text): Result Nat Text :=
  let step <- numberOf word
  if step = 0 then Err "an event can't repeat every 0" else Ok step

def weekdayOf (word: Text): Result Date.Weekday Text := (readDay word).toResult "'${word}' is not a day such as Mon"

def timeOf (words: List Text): Result Interval Text := match words with
  | [from, "to", until] =>
    let start <- numberOf from
    let stop <- numberOf until
    if stop < start then Err "the event ends before it starts"
    else if 1440 < start then Err "${start} is past midnight, 1440"
    else if start + 1440 < stop then Err "the event lasts longer than a day"
    else Ok { start, stop }
  | _ => Err "expected a time such as '540 to 600'"

def ruleOf (words: List Text): Result Rule Text := match words with
  | ["every", step, "days"] =>
    let every <- stepOf step
    Ok (Daily every)
  | ["every", step, "weeks", "on", day, ..days] =>
    let every <- stepOf step
    let on <- Result.traverse [day, ..days] weekdayOf
    Ok (Weekly every on)
  | ["every", step, "months", "on", "day", number] =>
    let every <- stepOf step
    let day <- numberOf number
    if 1 <= day && day <= 31 then Ok (MonthDay every day) else Err "no month has a day ${day}"
  | ["every", step, "months", "on", nth, day] =>
    let every <- stepOf step
    let which <- (Which.read nth).toResult "expected first to fifth or last, not '${nth}'"
    let weekday <- weekdayOf day
    Ok (MonthWeekday every which weekday)
  | _ =>
    Err "expected 'every N days', 'every N weeks on Mon …', 'every N months on day D' or 'every N months on last Fri'"

def exceptOf (fields: List (List Text)): Result (List Date) Text := match fields with
  | [] => Ok []
  | [["except", day, ..days]] => Result.traverse [day, ..days] dateOf
  | _ => Err "expected 'until DATE' or 'N times', then 'except DATE …', and nothing more"

def repetitionOf (fields: List (List Text)): Result (Option Repetition) Text := match fields with
  | [] => Ok None
  | [words, ..more] =>
    let rule <- ruleOf words
    match more with
      | [["until", day], ..rest] =>
        let last <- dateOf day
        let except <- exceptOf rest
        Ok (Some { rule, ending = Until last, except })
      | [[number, "times"], ..rest] =>
        let count <- numberOf number
        let except <- exceptOf rest
        Ok (Some { rule, ending = Times count, except })
      | rest =>
        let except <- exceptOf rest
        Ok (Some { rule, ending = Forever, except })

def eventOf (fields: List Text): Result Event Text := match fields with
  | [name, day, hours, ..more] =>
    let title := name.trim
    if title == "" then Err "the event has no title"
    else
      let first <- match wordsOf day with
        | [word] => dateOf word
        | _ => Err "expected one date, not '${day.trim}'"
      let time <- timeOf (wordsOf hours)
      let repeats <- repetitionOf (more.map wordsOf)
      Ok { title, first, time, repeats }
  | _ => Err "expected 'title | date | start to stop'"

def Event.read (line: Text): Result Event Text := eventOf (line.split '|').toList

def isComment (line: Text): Bool := line.trim == "" || line.trim.startsWith "#"

--| Every event of a file, or the first line that is wrong and why.
def readEvents (file: Text): Result (List Event) Text :=
  let numbered := file.lines.withIndex.filter ((_, line) => !isComment line)
  Result.traverse numbered ((index, line) => (Event.read line).mapError (problem => "line ${index + 1}: ${problem}"))

def Rule.fields (rule: Rule): List Text := match rule with
  | Daily every => ["every", every.toText, "days"]
  | Weekly every on => ["every", every.toText, "weeks", "on", ..on.map dayWord]
  | MonthDay every day => ["every", every.toText, "months", "on", "day", day.toText]
  | MonthWeekday every which weekday => ["every", every.toText, "months", "on", which.word, dayWord weekday]

def Ending.fields: Ending → List (List Text)
  | Forever => []
  | Until last => [["until", last.text]]
  | Times count => [[count.toText, "times"]]

def exceptFields: List Date → List (List Text)
  | [] => []
  | dates => [["except", ..dates.map .text]]

def Repetition.fields (repetition: Repetition): List (List Text) :=
  [repetition.rule.fields, ..repetition.ending.fields ++ exceptFields repetition.except]

def Event.fields (event: Event): List (List Text) :=
  let time := [event.time.start.toText, "to", event.time.stop.toText]
  let repeats := match event.repeats with
    | None => []
    | Some repetition => repetition.fields
  [[event.first.text], time, ..repeats]

--| The event as a line of the file.
def Event.line (event: Event): Text := [event.title, ..event.fields.map (words => words.joinWith " ")].joinWith "|"

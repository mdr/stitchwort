-- How an event repeats, and the dates a repetition gives.
namespace Agenda
import Std (Date, Int, List, Nat, Option)
import Std.Date.Weekday (..)

type Which = | First | Second | Third | Fourth | Fifth | Last

--| A pattern of dates, counted from the event's first date. A step of 0 gives
--| the first period only. `MonthDay` skips a month that has no such day: the
--| 31st is not moved to the 30th.
type Rule =
  | Daily (every: Nat)
  | Weekly (every: Nat) (on: List Date.Weekday)
  | MonthDay (every: Nat) (day: Nat)
  | MonthWeekday (every: Nat) (which: Which) (weekday: Date.Weekday)

--| `Times n`: the first `n` dates of the pattern. Dates left out count too.
type Ending = | Forever | Until (last: Date) | Times (count: Nat)

type Repetition = { rule: Rule, ending: Ending, except: List Date }

def weekdays: List Date.Weekday := [Monday, Tuesday, Wednesday, Thursday, Friday, Saturday, Sunday]

--| Weeks start on Monday. Week 0 has 1 January 1970, a Thursday, in it.
def weekOf (date: Date): Int := (date.days + 3) / 7

def monthOf (date: Date): Int := date.year * 12 + date.month.toInt - 1

--| The number of the day, week or month that `date` is in: what `every` counts.
def Rule.periodOf (rule: Rule) (date: Date): Int := match rule with
  | Daily _ => date.days
  | Weekly _ _ => weekOf date
  | MonthDay _ _ | MonthWeekday _ _ _ => monthOf date

def Which.index: Which → Nat
  | First => 0
  | Second => 1
  | Third => 2
  | Fourth => 3
  | Fifth => 4
  | Last => 5

--| 0 for Monday to 6 for Sunday.
def weekdayIndex (weekday: Date.Weekday): Nat := (weekdays.findIndex (== weekday)).getOrElse 0

--| The day of the month the nth or last `weekday` falls on, in a month that
--| starts on `start` and has `length` days.
def Which.dayIn (which: Which) (weekday start: Date.Weekday) (length: Nat): Option Nat :=
  let first := 1 + (weekdayIndex weekday + 7 - weekdayIndex start) % 7
  match which with
    | Last => Some (first + (length - first) / 7 * 7)
    | _ =>
      let day := first + which.index * 7
      if day <= length then Some day else None

--| The dates the rule picks in one period, in order.
def Rule.datesIn (rule: Rule) (period: Int): List Date := match rule with
  | Daily _ => [{ days = period }]
  | Weekly _ on => weekdays.withIndex.filterMap (match some
    | (index, weekday) if on.contains weekday => { days = period * 7 - 3 + index.toInt })
  | MonthDay _ day => (Date.ofCivil (period / 12) ((period % 12).toNat + 1) day).toList
  | MonthWeekday _ which weekday =>
    let year := period / 12
    let month := (period % 12).toNat + 1
    let found :=
      let start <- Date.ofCivil year month 1
      let day <- which.dayIn weekday start.weekday (Date.daysInMonth year month)
      Date.ofCivil year month day
    found.toList

--| The smallest multiple of `step` that is at least `low`; 0 for a step of 0.
def multipleFrom (step low: Nat): Nat := (low + step - 1) / step * step

--| The rule's dates from `from` to `to`, both included, for an event that
--| starts on `first`. It looks only at the periods that count.
def Rule.dates (rule: Rule) (first from to: Date): List Date :=
  let origin := rule.periodOf first
  let low := (rule.periodOf from - origin).toNat
  let high := (rule.periodOf to - origin + 1).toNat
  List.stepRange (multipleFrom rule.every low) high rule.every
    |> .flatMap (offset => rule.datesIn (origin + offset.toInt))
    |> .filter (date => first <= date && from <= date && date <= to)

--| Months repeat after 400 years, so a rule that gives nothing in 4,800 of its
--| periods never does.
def patience: Nat := 4800

def Rule.search (rule: Rule) (first from: Date) (period: Int): (left: Nat) → Option Date
  | Zero => None
  | Succ left =>
    match rule.datesIn period |> .find (date => first <= date && from <= date) with
      | Some date => Some date
      | None => if rule.every = 0 then None else rule.search first from (period + rule.every.toInt) left

--| The rule's first date on or after `from`, or `None` if there never is one.
def Rule.next (rule: Rule) (first from: Date): Option Date :=
  let origin := rule.periodOf first
  let low := (rule.periodOf from - origin).toNat
  rule.search first from (origin + (multipleFrom rule.every low).toInt) patience

--| The last date the file format and the command line can name.
def lastNamed: Date := Date.of 9999 12 31

--| The rule's date number `count`, counted from 1, if it has as many; or its
--| first date after `lastNamed`, if that comes sooner, so that a huge count ends.
def Rule.nth (rule: Rule) (first from: Date): (count: Nat) → Option Date
  | 0 => None
  | 1 => rule.next first from
  | Succ more =>
    let date <- rule.next first from
    if lastNamed < date then Some date else rule.nth first (date.addDays 1) more

-- Events, and the questions asked of a list of them.
namespace Agenda
import Std (Date, Int, List, Nat, Option)

type Event = {
  title: Text,
  first: Date,
  time: Interval,
  repeats: Option Repetition
}

--| One event on one day.
type Occurrence = { date: Date, time: Interval, title: Text }

--| The last date an ending allows, or `None` if it allows them all.
def Ending.lastDate (ending: Ending) (rule: Rule) (first: Date): Option Date := match ending with
  | Forever => None
  | Until last => Some last
  | Times 0 => Some (first.addDays (-1))
  | Times count => rule.nth first first count

def earlier (a b: Date): Date := if a <= b then a else b

def Event.dates (event: Event) (from to: Date): List Date := match event.repeats with
  | None => if from <= event.first && event.first <= to then [event.first] else []
  | Some { rule, ending, except } =>
    let end := match ending.lastDate rule event.first with
      | Some last => earlier last to
      | None => to
    rule.dates event.first from end |> .filter (date => !except.contains date)

def Repetition.search (repetition: Repetition) (first from: Date) (last: Option Date): (left: Nat) → Option Date
  | Zero => None
  | Succ left =>
    let date <- repetition.rule.next first from
    if last.any (end => end < date) then None
    else if repetition.except.contains date then repetition.search first (date.addDays 1) last left
    else Some date

--| The event's first date on or after `from`. Each date left out costs at most
--| one more search.
def Event.next (event: Event) (from: Date): Option Date := match event.repeats with
  | None => if from <= event.first then Some event.first else None
  | Some repetition =>
    let last := repetition.ending.lastDate repetition.rule event.first
    repetition.search event.first from last (repetition.except.length + 1)

def Event.on (event: Event) (date: Date): Occurrence := { date, time = event.time, title = event.title }

def inOrder (occurrences: List Occurrence): List Occurrence :=
  occurrences.sortOn (o => (o.date, o.time.start, o.time.stop, o.title))

def show (events: List Event) (from to: Date): List Occurrence :=
  events.flatMap (event => event.dates from to |> .map event.on) |> inOrder

def next (events: List Event) (from: Date): Option Occurrence :=
  events.filterMap (event => event.next from |> .map event.on) |> inOrder |> .head

--| The occurrence's time in minutes from the start of `date`, a day no later
--| than its own.
def Occurrence.from (o: Occurrence) (date: Date): Interval :=
  let before := (o.date.days - date.days).toNat * 1440
  { start = before + o.time.start, stop = before + o.time.stop }

--| Each occurrence with the later ones it overlaps, for a list in order.
def clashesIn: List Occurrence → List (Occurrence, Occurrence)
  | [] => []
  | [one, ..rest] =>
    let near := rest.takeWhile (other => (other.from one.date).start < one.time.stop)
    near.filter (other => one.time.overlaps (other.from one.date))
      |> .map (other => (one, other))
      |> .append (clashesIn rest)

def clashes (events: List Event) (from to: Date): List (Occurrence, Occurrence) := clashesIn (show events from to)

def dayStart: Nat := 540
def dayEnd: Nat := 1020

--| The times the events take of a day, those of the day before that last over
--| midnight included.
def taken (events: List Event) (date: Date): List Interval :=
  let yesterday := date.addDays (-1)
  (show events date date).map .time ++ (show events yesterday yesterday).map (o => o.time.afterMidnight)

--| The gaps of at least `minutes` between 09:00 and 17:00.
def free (events: List Event) (date: Date) (minutes: Nat): List Interval :=
  Interval.gaps dayStart dayEnd (Interval.merge (taken events date)) |> .filter (gap => minutes <= gap.length)

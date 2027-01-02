namespace Agenda.Tests
import Agenda (..)
import Agenda.Spec (happensOn, picks)
import Std (Date, Int, List, Nat, Option, Result, Text)
import Std.Date.Weekday (..)

def at (start stop: Nat): Interval := { start, stop }

def event (line: Text): Option Event := (Event.read line).toOption

def dates (line from to: Text): Option (List Text) :=
  let event <- event line
  let from <- Date.read from
  let to <- Date.read to
  Some (event.dates from to |> .map .text)

def nextOf (line from: Text): Option Text :=
  let event <- event line
  let from <- Date.read from
  event.next from |> .map .text

test "touching intervals don't overlap" := !(at 0 60).overlaps (at 60 90) && (at 0 61).overlaps (at 60 90)
test "an empty interval overlaps nothing" := !(at 0 60).overlaps (at 30 30) && !(at 30 30).overlaps (at 30 30)
test "merge joins what touches" :=
  Interval.merge [at 60 90, at 0 30, at 30 40, at 70 80, at 95 95, at 100 110] == [at 0 40, at 60 90, at 100 110]
test "gaps" := Interval.gaps 540 1020 [at 0 30, at 500 600, at 1000 1440] == [at 600 1000]
test "an event over midnight is in the next day, and clashes there" :=
  match Result.traverse
    ["Night | 2027-01-04 | 1320 to 2040", "Early | 2027-01-05 | 500 to 590", "Late | 2027-01-05 | 600 to 610"]
    Event.read with
    | Ok events =>
      let (monday, tuesday) := (Date.of 2027 1 4, Date.of 2027 1 5)
      free events tuesday 1 == [at 610 1020]
        && free events monday 1 == [at 540 1020]
        && (clashes events monday tuesday).map ((a, b) => (a.title, b.title)) == [("Night", "Early")]
    | Err _ => False
test "no events, one gap" := Interval.gaps 540 1020 [] == [at 540 1020]

test "every 3 days over the year's end" :=
  dates "a | 2026-12-26 | 0 to 1 | every 3 days" "2026-12-28" "2027-01-05"
    == Some ["2026-12-29", "2027-01-01", "2027-01-04"]
test "every 2 weeks" :=
  dates "a | 2027-01-06 | 0 to 1 | every 2 weeks on Mon Wed Sun" "2027-01-01" "2027-01-31"
    == Some ["2027-01-06", "2027-01-10", "2027-01-18", "2027-01-20", "2027-01-24"]
test "weekdays before 1970" :=
  dates "a | 1969-12-22 | 0 to 1 | every 1 weeks on Wed Sun" "1969-12-20" "1970-01-08"
    == Some ["1969-12-24", "1969-12-28", "1969-12-31", "1970-01-04", "1970-01-07"]
test "the 31st skips short months" :=
  dates "a | 2027-01-31 | 0 to 1 | every 1 months on day 31" "2027-01-01" "2027-07-31"
    == Some ["2027-01-31", "2027-03-31", "2027-05-31", "2027-07-31"]
test "29 February" :=
  dates "a | 2096-02-29 | 0 to 1 | every 12 months on day 29" "2090-01-01" "2108-01-01"
    == Some ["2096-02-29", "2104-02-29"]
test "last Friday, fifth Friday" :=
  dates "a | 2027-01-01 | 0 to 1 | every 1 months on last Fri" "2027-01-01" "2027-03-31"
    == Some ["2027-01-29", "2027-02-26", "2027-03-26"]
    && dates "a | 2027-01-01 | 0 to 1 | every 1 months on fifth Fri" "2027-01-01" "2027-05-31"
      == Some ["2027-01-29", "2027-04-30"]
test "times, and a date left out counts" :=
  dates "a | 2027-01-31 | 0 to 1 | every 1 months on day 31 | 3 times | except 2027-03-31" "2027-01-01" "2028-01-01"
    == Some ["2027-01-31", "2027-05-31"]
test "until is included" :=
  dates "a | 2027-01-01 | 0 to 1 | every 1 days | until 2027-01-03" "2020-01-01" "2028-01-01"
    == Some ["2027-01-01", "2027-01-02", "2027-01-03"]
test "a range back to front is empty" :=
  dates "a | 2027-01-01 | 0 to 1 | every 1 days" "2027-02-02" "2027-02-01" == Some []
test "a range of one day" :=
  dates "a | 2027-01-01 | 0 to 1 | every 1 days" "2027-02-02" "2027-02-02" == Some ["2027-02-02"]

test "next, far ahead" := nextOf "a | 2027-01-01 | 0 to 1 | every 7 days" "9998-12-31" == Some "9999-01-01"
test "next never comes" := nextOf "a | 2027-06-01 | 0 to 1 | every 12 months on day 31" "2027-01-01" == None
test "next skips what is left out" :=
  nextOf "a | 2027-01-01 | 0 to 1 | every 1 days | except 2027-01-02 2027-01-03" "2027-01-02" == Some "2027-01-04"
test "next after the last" := nextOf "a | 2027-01-01 | 0 to 1 | every 1 days | 5 times" "2027-01-06" == None

test "mistakes name the line" :=
  readEvents "# mine\n\na | 2027-01-01 | 0 to 1\nb | 2027-02-29 | 0 to 1\n"
    == Err "line 4: '2027-02-29' is not a date such as 2027-01-31"

-- Random events, from a generator of our own: the library has no property tests.

def random (seed: Nat): Nat := (seed * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

def pick (seed bound: Nat): Nat := seed / 4294967296 % bound

def randomRule (seed: Nat): Rule :=
  let a := random seed
  let b := random a
  let c := random b
  let weekday := (weekdays.get (pick c 7)).getOrElse Monday
  match pick seed 4 with
    | 0 => Daily (1 + pick a 20)
    | 1 => Weekly (1 + pick a 4) [weekday, ..weekdays.everyNth (1 + pick b 6)]
    | 2 => MonthDay (1 + pick a 13) (1 + pick b 31)
    | _ =>
      MonthWeekday
        (1 + pick a 13)
        (([First, Second, Third, Fourth, Fifth, Last].get (pick b 6)).getOrElse First)
        weekday

def randomEvent (seed: Nat): Event :=
  let a := random (seed * 7919 + 1)
  let b := random a
  let c := random b
  let first: Date := { days = (pick a 60000).toInt - 30000 }
  let ending := match pick c 3 with
    | 0 => Forever
    | 1 => Until (first.addDays (pick b 900).toInt)
    | _ => Times (pick b 30)
  let except := [1, 2, 3].map (n => first.addDays ((pick b 40 * n).toInt))
  let start := pick a 1441
  {
    title = "event ${seed}",
    first,
    time = { start, stop = start + pick b (1441 - start) },
    repeats = Some { rule = randomRule b, ending, except }
  }

def agrees (event: Event): Bool :=
  let from := event.first.addDays (-20)
  let to := event.first.addDays 800
  event.dates from to == (from.days ..= to.days |> .map (days => ({ days }: Date)) |> .filter (happensOn event))

test "the dates are those of the specification" := (0 ..< 60).all (seed => agrees (randomEvent seed))

test "next is the first date of the specification" := (0 ..< 60).all (seed =>
  let event := randomEvent seed
  let from := event.first.addDays 35
  let found := (from.days ..= from.days + 800).map (days => ({ days }: Date)) |> .find (happensOn event)
  found.isNone || event.next from == found)

test "a line is read back" := (0 ..< 300).all (seed => Event.read (randomEvent seed).line == Ok (randomEvent seed))

def randomIntervals (seed: Nat): List Interval := (0 ..< 8).map (i =>
  let a := random (seed * 100 + i)
  { start = pick a 30, stop = pick a 30 + pick (random a) 6 })

test "merging keeps the minutes" := (0 ..< 200).all (seed =>
  let busy := randomIntervals seed
  let merged := Interval.merge busy
  (0 ..< 40).all (minute => busy.any (.holds minute) == merged.any (.holds minute)))

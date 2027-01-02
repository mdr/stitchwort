-- Times of day as half-open intervals of minutes, and the two things the
-- agenda does with them: merging busy times, and finding what is left.
namespace Agenda
import Std (List, Nat)

--| The minutes from `start` up to, not including, `stop`. 1440 is midnight at
--| the end of the day. One with `stop` at or before `start` has no minutes.
type Interval = { start: Nat, stop: Nat }

def Interval.holds (interval: Interval) (minute: Nat): Bool := interval.start <= minute && minute < interval.stop

--| What an event that lasts over midnight takes of the next day, in that day's
--| minutes; nothing, for one that doesn't.
def Interval.afterMidnight (interval: Interval): Interval :=
  { start = interval.start - 1440, stop = interval.stop - 1440 }

def Interval.isEmpty (interval: Interval): Bool := interval.stop <= interval.start

def Interval.length (interval: Interval): Nat := interval.stop - interval.start

--| Whether the two share a minute. Intervals that only touch don't, and an
--| interval of no length overlaps nothing, not even one it lies inside.
def Interval.overlaps (a b: Interval): Bool := Nat.max a.start b.start < Nat.min a.stop b.stop

--| Merges `current` with the intervals after it, which are in order of their
--| start. Ones that overlap or touch become one.
def Interval.mergeFrom (current: Interval): List Interval → List Interval
  | [] => [current]
  | [next, ..rest] =>
    if next.start <= current.stop then
      Interval.mergeFrom { start = current.start, stop = Nat.max current.stop next.stop } rest
    else [current, ..Interval.mergeFrom next rest]

--| The same minutes as a sorted list of intervals with a gap between each two.
def Interval.merge (busy: List Interval): List Interval :=
  match busy.filter (interval => !interval.isEmpty) |> .sortOn (.start) with
    | [] => []
    | [first, ..rest] => Interval.mergeFrom first rest

--| What `busy`, a merged list, leaves of the time from `from` up to `until`.
def Interval.gaps (from until: Nat): List Interval → List Interval
  | [] => if from < until then [{ start = from, stop = until }] else []
  | [next, ..rest] =>
    let stop := Nat.min next.start until
    let later := Interval.gaps (Nat.max from next.stop) until rest
    if from < stop then [{ start = from, stop }, ..later] else later

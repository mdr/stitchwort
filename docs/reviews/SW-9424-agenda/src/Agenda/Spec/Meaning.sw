-- What a repetition means, decided for one date at a time. Nothing here is
-- used by the program: it is what the generator in `Rule.sw` is held to.
namespace Agenda.Spec
import Agenda (..)
import Std (Date, Int, List, Nat)

--| Whether `date` counts for an event that repeats every `every` units (days,
--| weeks, months): it is in a unit a multiple of `every` after the first one.
def onStep (every: Nat) (firstUnit unit: Int): Bool := (unit - firstUnit).toNat % every == 0

--| The place of `date` among the days of its month with the same weekday: 0
--| for the first Friday.
def nthInMonth (date: Date): Nat := (date.day - 1) / 7

def isLastInMonth (date: Date): Bool := Date.daysInMonth date.year date.month < date.day + 7

--| Whether the rule of an event that starts on `first` picks `date`.
def picks (rule: Rule) (first date: Date): Bool :=
  first <= date
    && (match rule with
      | Daily every => onStep every first.days date.days
      | Weekly every on => on.contains date.weekday && onStep every (weekOf first) (weekOf date)
      | MonthDay every day => date.day == day && onStep every (monthOf first) (monthOf date)
      | MonthWeekday every which weekday =>
        date.weekday == weekday
          && onStep every (monthOf first) (monthOf date)
          && (if which == Last then isLastInMonth date else nthInMonth date == which.index))

--| How many dates the rule picks from `first` up to and including `date`.
def pickedThrough (rule: Rule) (first date: Date): Nat :=
  (first.days ..= date.days).count (days => picks rule first { days })

--| Whether the event happens on `date`.
def happensOn (event: Event) (date: Date): Bool := match event.repeats with
  | None => date == event.first
  | Some { rule, ending, except } =>
    picks rule event.first date
      && !except.contains date
      && (match ending with
        | Forever => True
        | Until last => date <= last
        | Times count => pickedThrough rule event.first date <= count)

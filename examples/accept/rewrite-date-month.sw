-- expect-warning: W-REWRITE-UNCONFIRMED
-- Facts about a date's year and month, used in a goal about the first day of
-- its month. What that computes to for an unknown date is too large to write
-- out, so the goal is searched as it is shown, with the facts' left sides
-- opened one step to be found there: `firstOfMonth` takes the parts of
-- `date.civil`, which `date.year` is one of (SW-8574). (docs/syntax.md,
-- "Rewriting", "Finding occurrences".)
import Std (Date)

theorem firstOfOneMonth ∀ (date other: Date)
    (year: date.year = other.year)
    (month: date.month = other.month):
    date.firstOfMonth = other.firstOfMonth :=
  rewrite year, month

-- The text of a date computes to half a million nodes of calendar. `cases`
-- takes the two rows apart with each text as the call that it is, so this is no
-- more work than with texts that are variables (SW-9431).
import Std (Date, List, Text)

theorem apart ∀ (one two three four: Date) (dates: List Date) (number: Text) (rest: List (List Text)):
    [["except", one.text, two.text, three.text, four.text, ..dates.map .text]] ≠ [[number, "times"], ..rest] :=
  cases

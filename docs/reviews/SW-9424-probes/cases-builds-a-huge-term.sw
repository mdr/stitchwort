import Std (Date, List, Text)

-- 8 s, about half of it in the kernel, on a term of ten million nodes.
theorem slow ∀ (one two: Date) (dates: List Date) (number: Text) (rest: List (List Text)):
    [["except", one.text, two.text, ..dates.map .text]] ≠ [[number, "times"], ..rest] :=
  cases

-- The same over variables: nothing to measure.
theorem quick ∀ (one two: Text) (texts: List Text) (number: Text) (rest: List (List Text)):
    [["except", one, two, ..texts]] ≠ [[number, "times"], ..rest] :=
  cases

theorem quickToo ∀ (one two: Date) (dates: List Date) (number: Text) (rest: List (List Text)):
    [["except", one.text, two.text, ..dates.map .text]] ≠ [[number, "times"], ..rest] :=
  quick one.text two.text (dates.map .text) number rest

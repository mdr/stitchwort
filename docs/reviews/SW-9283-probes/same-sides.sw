-- The message gives both sides as the same text.
import Std (Date, List, Text)
theorem regroup ∀ (date: Date) (texts rest: List Text):
    ["${date.text} x", ..texts ++ [""]] ++ rest = ["${date.text} x", ..texts ++ ["", ..rest]] :=
  byComputing

-- expect-error: E-REFL
-- Both sides are shown as the same list, and the date's text in it is too large
-- to compute for a message: the message still says where the two differ
-- (SW-9291).
import Std (Date, List, Text)

theorem regroup ∀ (date: Date) (texts rest: List Text):
    ["${date.text} x", ..texts ++ [""]] ++ rest = ["${date.text} x", ..texts ++ ["", ..rest]] :=
  byComputing

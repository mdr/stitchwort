-- expect-error: E-NONEXHAUSTIVE
-- A column of characters with no catch-all and constructors left out in
-- another column are all missing: the error lists the cases of both, the
-- row `_, _` (the characters no arm lists) after the rows it would cover,
-- so that pasting them in order adds no warning.
type Color = | Red | Green | Blue

def pick: Char → Color → Bool
  | 'a', Red => True
  | 'b', Green => True

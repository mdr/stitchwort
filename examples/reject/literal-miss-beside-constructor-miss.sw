-- expect-error: E-NONEXHAUSTIVE
-- A column of characters with no catch-all and a constructor left out in
-- another column are both missing: the error lists the cases of both
-- (`_` is the characters no arm lists), rather than the characters alone
-- hiding `Blue`.
type Color = | Red | Green | Blue

def pick: Color → Char → Bool
  | Red, 'a' => True
  | Green, 'b' => True

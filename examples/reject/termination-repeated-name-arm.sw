-- expect-error: E-TERMINATION
-- A name written twice in an arm means the two are equal, and the body's
-- name is the first one, so the call on a list rebuilt from it isn't seen as
-- smaller than `xs`. The error says to name the later one and recurse on it
-- (accept/ has the guard form).
def dedupe (xs: List Nat): List Nat := match xs with
  | [a, a, ..rest] => dedupe [a, ..rest]
  | [a, ..rest] => [a, ..dedupe rest]
  | [] => []

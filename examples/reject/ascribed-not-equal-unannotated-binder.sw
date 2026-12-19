-- expect-error: E-INSTANCE-UNKNOWN-TYPE
-- The parameter `xs` has no annotation and nothing fixes its type, so the
-- `DecEq` an ascribed `!=` needs can't be chosen. This is an error, not a
-- panic (SW-7136).
def firstOr (fallback: Nat): Nat :=
  let first := (xs) (nonEmpty: ((xs != []): Bool) = True) => 1
  0

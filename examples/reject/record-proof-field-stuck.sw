-- expect-error: E-AUTO-STUCK
-- A proof field left out whose goal still has an unknown in it is looked
-- for with the declaration's other `[auto]` proofs; here the unknown
-- becomes `m`, and nothing says `m > 0`.

type Tagged (n: Nat) = | Tag { above: n > 0 }

def tagged (m: Nat): Tagged m :=
  let tag := Tag {}
  tag

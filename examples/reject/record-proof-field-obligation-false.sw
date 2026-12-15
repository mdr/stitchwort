-- expect-error: E-AUTO-FALSE
-- A proof field left out whose goal still had an unknown in it is found
-- later, with the declaration's other `[auto]` proofs; when it turns out
-- false, the error names the field, as it does for a goal known at once.

type Tagged (n: Nat) = | Tag { above: n > 0 }

def tagged: Tagged 0 :=
  let tag := Tag {}
  tag

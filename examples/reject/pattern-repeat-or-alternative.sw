-- expect-error: E-PATTERN-REPEAT
-- A repeat inside one alternative of an or-pattern is refused for now: an
-- arm has one condition, and the hidden second `a` would exist in only one
-- alternative (docs/proposals/equality-patterns.md §2.5).
import Std (Nat, Option)

def pick: Option (Nat, Nat) → Nat
  | Some ((a, a) | (a, _)) => a
  | None => 0

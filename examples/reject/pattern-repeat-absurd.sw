-- expect-error: E-PATTERN-REPEAT
-- An arm with `()` has no body and can't have a condition, so a repeat in
-- it would test nothing (docs/proposals/equality-patterns.md §2.8).
import Std (Nat)

type Never: Type

def first: (Nat, Nat, Never) → Nat
  | (a, a, ())

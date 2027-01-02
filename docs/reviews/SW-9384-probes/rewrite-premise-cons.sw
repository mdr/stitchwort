-- The premise `[b, ..rest] ≠ []` of a rule.
namespace Probe

import Std (auto, List, Text)

theorem leftOff ∀ (a b sep: Text) (rest: List Text):
    Text.joinWith [a, b, ..rest] sep = a ++ sep ++ Text.joinWith [b, ..rest] sep :=
  rewrite Text.joinWithConsNonEmpty a [b, ..rest] sep

theorem given ∀ (a b sep: Text) (rest: List Text):
    Text.joinWith [a, b, ..rest] sep = a ++ sep ++ Text.joinWith [b, ..rest] sep :=
  rewrite Text.joinWithConsNonEmpty a [b, ..rest] sep auto

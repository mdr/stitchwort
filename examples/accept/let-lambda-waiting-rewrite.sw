-- A `rewrite` rule that uses a `let`-bound lambda whose parameter's type
-- only a use says: the `let`'s `e.snd` waits for that type, and isn't one
-- of the rule's own checks, so settling the rule doesn't resume it. When
-- the rewrite fails while the rule still depends on such a check, it is
-- run again with those checks resumed in the rule, once what they wait for
-- is known (SW-5239), so the rule's equation is the one the `let`
-- annotated in full would give.

import Std (List)

-- The rule's own argument fixes the parameter's type.
theorem countsByRule ∀ (xs: List (Nat, Nat)): (xs.filter (e => e.snd > 1)).length = xs.count (e => e.snd > 1) :=
  let big := e => e.snd > 1
  rewrite List.lengthFilter xs (e => big e)

-- The result written `Bool`, the parameter's type from the rule.
theorem countsBoolByRule ∀ (entries: List (Text, Nat)):
    (entries.filter (e => e.snd > 1)).length = entries.count (e => e.snd > 1) :=
  let overOne := e => (e.snd > 1: Bool)
  rewrite List.lengthFilter entries overOne

-- An earlier use on its own fixes it.
theorem countsAfterUse ∀ (xs: List (Nat, Nat)): (xs.filter (e => e.snd > 1)).length = xs.count (e => e.snd > 1) :=
  let big := e => (e.snd > 1: Bool)
  let kept := xs.filter big
  rewrite List.lengthFilter xs big

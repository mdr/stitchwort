-- A `rewrite` rule that uses a `let`-bound lambda whose parameter's type
-- only a use says: the `let`'s `e.snd` waits for that type. An application
-- that uses the `let` (`big e`, or `List.lengthFilter xs big` itself)
-- resumes it once the type is known, as it would with the lambda written
-- there (D3819), so the rule's equation is the one the `let` annotated in
-- full would give.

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

-- Another `let` waiting beside it is resumed by its own uses, not by the
-- rule's.
theorem countsBeside ∀ (xs: List (Nat, Nat)) (i: Int):
    (xs.filter (e => e.snd > 1)).length = xs.count (e => e.snd > 1) :=
  let other := v => v.fst + 1
  let big := e => e.snd > 1
  let used := other (i, 0)
  let again: Int := other (i, 0)
  rewrite List.lengthFilter xs (e => big e)

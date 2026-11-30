-- A `calc` step whose proof uses a `let`-bound lambda whose parameter's
-- type only that use says: the rule's application `List.lengthFilter xs
-- big` resumes the `e.snd` the `let`'s value left waiting (D3819), so the
-- step proves what the chain writes, `e.snd > 1` and not a placeholder.

import Std (List)

theorem countsByCalc ∀ (xs: List (Nat, Nat)): (xs.filter (e => e.snd > 1)).length = xs.count (e => e.snd > 1) :=
  let big := e => (e.snd > 1: Bool)
  calc (xs.filter (e => e.snd > 1)).length
    _ = xs.count big := List.lengthFilter xs big

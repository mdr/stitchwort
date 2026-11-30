-- expect-error: E-REWRITE-NOTHING
-- A `rewrite` whose rule uses a `let` with a part waiting for its
-- parameter's type sees that part settled by the rule's use of the `let`
-- (D3819); a rule that still matches nothing (here the goal filters by
-- `> 2`, the rule by `> 1`) is refused, naming the settled pattern.
import Std (List)

theorem countsOther ∀ (xs: List (Nat, Nat)): (xs.filter (e => e.snd > 2)).length = xs.count (e => e.snd > 2) :=
  let big := e => e.snd > 1
  rewrite List.lengthFilter xs (e => big e)

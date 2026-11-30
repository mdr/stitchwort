-- expect-error: E-REWRITE-NOTHING
-- A `rewrite` whose rule uses a `let` with a part waiting for its
-- parameter's type is run again with that part settled (SW-5239); if it
-- still finds nothing (here the goal filters by `> 2`, the rule by `> 1`),
-- the error is the first run's, as without the second.
import Std (List)

theorem countsOther ∀ (xs: List (Nat, Nat)): (xs.filter (e => e.snd > 2)).length = xs.count (e => e.snd > 2) :=
  let big := e => e.snd > 1
  rewrite List.lengthFilter xs (e => big e)

import Std (List)

-- An unrelated waiting check beside the retried rewrite: does the retry
-- change how it is read? `other`'s literal waits for `v`'s type, which the
-- first `let used` fixes as Int.
theorem beside ∀ (xs: List (Nat, Nat)) (i: Int): (xs.filter (e => e.snd > 1)).length = xs.count (e => e.snd > 1) :=
  let other := v => v.fst + 1
  let big := e => e.snd > 1
  let used := other (i, 0)
  let again: Int := other (i, 0)
  rewrite List.lengthFilter xs (e => big e)

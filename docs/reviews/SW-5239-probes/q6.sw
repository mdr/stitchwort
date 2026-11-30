import Std (List)

type Holder (p: Prop) = { fact: p, tag: Nat }

-- Main: the type-kept reading fails at the rewrite (final), so the update is
-- read with a fresh parameter; there `fact` is a different, simpler proof?
def viaUpdate (xs: List (Nat, Nat)) (h: Holder (1 = 1)): Nat :=
  let big := e => e.snd > 1
  let h2 := { h |
    fact = (rewrite List.lengthFilter xs (e => big e) then byComputing: (xs.filter (e => e.snd > 1)).length
      = xs.count (e => e.snd > 1))
  }
  h2.tag

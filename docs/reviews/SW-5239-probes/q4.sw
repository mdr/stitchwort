import Std (List)

type Holder (p: Prop) = { fact: p, tag: Nat }

-- A rewrite inside a record update: the update is checked with its type
-- kept first, then with a fresh parameter.
def viaUpdate (xs: List (Nat, Nat))
    (h: Holder ((xs.filter (e => e.snd > 1)).length = xs.count (e => e.snd > 1))):
    Nat :=
  let big := e => e.snd > 1
  let h2 := { h | fact = rewrite List.lengthFilter xs (e => big e) }
  h2.tag

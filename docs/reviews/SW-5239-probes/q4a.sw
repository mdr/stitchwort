import Std (List)

type Holder (p: Prop) = { fact: p, tag: Nat }

def viaUpdate (xs: List (Nat, Nat))
    (h: Holder ((xs.filter (e => e.snd > 1)).length = xs.count (e => e.snd > 1))):
    Nat :=
  let big := (e: (Nat, Nat)) => e.snd > 1
  let h2 := { h | fact = rewrite List.lengthFilter xs (e => big e) }
  h2.tag

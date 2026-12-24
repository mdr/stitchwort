import Std (Nat)

type Tagged (n: Nat) (pos: 0 < n): Type = | MkTagged (v: Nat)

interface Base (k: Type) = { zero: k }

interface Over (d k: Type) [auto base: Base k] = { lift: k → d }

instance instBase [n: Nat] [pos: 0 < n]: Base (Tagged n pos) := { zero = MkTagged 0 }

-- another proof of `0 < n`, stuck on `m`
theorem again ∀ [n: Nat] (pos: 0 < n) (m: Nat): 0 < n := match m with
  | 0 => pos
  | Succ _ => pos

type Other (n: Nat) (pos: 0 < n): Type = | MkOther (v: Nat)

-- control: the dictionary argument left out
instance instOver [n: Nat] [pos: 0 < n]: Over (Tagged n pos) (Tagged n pos) := { lift = t => t }

-- the dictionary written with another proof of `0 < n`: the same instance, by rule I
instance instOverOther [n: Nat]
    [pos: 0 < n]:
    Over (Other n pos) (Tagged n pos) [base := instBase [pos := again pos n]] :=
  { lift = t => MkOther 0 }

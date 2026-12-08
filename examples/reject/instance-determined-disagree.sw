-- expect-error: E-TYPE-MISMATCH
-- A pair scales as its halves do, by the scalars the first half's instance
-- gives (docs/proposals/multi-parameter-interfaces.md R3). Here the halves
-- disagree: `Int` scales by `Int` and `Nat` by `Nat`, so `(Int, Nat)` has
-- no one scalar type.

interface Origin (k: Type) = { origin: k }

instance Origin.instInt: Origin Int := { origin = 0 }

instance Origin.instNat: Origin Nat := { origin = 0 }

interface Scaling (d k: Type) [auto origin: Origin k] = { scale: k → d → d }

instance Scaling.instInt: Scaling Int Int := { scale = p x => p * x }

instance Scaling.instNat: Scaling Nat Nat := { scale = p x => p * x }

instance Scaling.instPair [auto origin: Origin k] [auto first: Scaling a k] [auto second: Scaling b k]:
    Scaling (a, b) k :=
  { scale = p xy => (Scaling.scale p xy.fst, Scaling.scale p xy.snd) }

def doubled: (Int, Nat) := Scaling.scale 2 ((1: Int), (2: Nat))

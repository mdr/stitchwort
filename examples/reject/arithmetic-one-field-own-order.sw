-- expect-error: E-ARITHMETIC
-- A type of one number whose order is its own, not the number's, isn't read
-- as it: the smaller rank comes last here, so `a < b` says `b.place < a.place`.
import Std (Nat, Ord)

type Rank = { place: Nat }

def Rank.compare (a b: Rank): Ordering := Nat.compare b.place a.place

instance Rank.instOrd: Ord Rank :=
  Ord.fromCompare Rank.compare
    (x y h => Rank.ext x y (Nat.compareEqual y.place x.place h).flipped)
    (x y => Nat.compareFlip y.place x.place)
    (x y z xy yz => Nat.compareTrans z.place y.place x.place yz xy)

theorem wrongWay ∀ (a b: Rank) (h: a < b): a.place < b.place := arithmetic

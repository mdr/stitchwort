-- `DecEq.byKey` (SW-7713): an abstract type gets no derived `==`, and its
-- home declares one in a line, from a key that tells its values apart, as
-- `Ord.byKey` declares the order from the same key and proof.
namespace Registry
import Std (DecEq, Eq, Nat, Ord)

--| A voter's number.
abstract type Voter = new Nat

def Voter.numbered (n: Nat): Voter := Voter n

instance Voter.instDecEq: DecEq Voter := DecEq.byKey (.value) Voter.ext

instance Voter.instOrd: Ord Voter := Ord.byKey (.value) Voter.ext

test "voters are compared by number" :=
  Voter.numbered 3 == Voter.numbered 3 ∧ Voter.numbered 3 != Voter.numbered 4 ∧ Voter.numbered 3 < Voter.numbered 4

-- The test is the key's own: `==` on voters computes to `==` on their numbers.
theorem Voter.sameIsNumbers ∀ (a b: Voter): (a == b) = (a.value == b.value) := byComputing

--| Votes for and against.
abstract type Tally = { yes: Nat, no: Nat }

def Tally.counted (yes no: Nat): Tally := { yes, no }

-- A key needn't be one field: any function with a proof that it tells
-- values apart, here both counts as a pair.
instance Tally.instDecEq: DecEq Tally :=
  DecEq.byKey (tally => (tally.yes, tally.no)) (x y same => Tally.ext x y (Eq.cong (.fst) same) (Eq.cong (.snd) same))

test "tallies by both counts" := Tally.counted 2 1 == Tally.counted 2 1 ∧ Tally.counted 2 1 != Tally.counted 2 3

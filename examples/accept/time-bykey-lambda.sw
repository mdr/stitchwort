-- A time function through an order built by `Ord.byKey` from a lambda key:
-- the instance's comparison applies the lambda to each side, and the cost
-- the time function passes for it is a term the kernel checks (SW-5848).
import Std (Nat, Ord, Set)

type Hand = { n: Nat }

theorem Hand.inj ∀ (x y: Hand) (h: x.n = y.n): x = y := match x, y with | { n = a }, { n = b } => rewrite h

instance Hand.instOrd: Ord Hand := Ord.byKey ((h: Hand) => h.n) Hand.inj

def holds (hands: Set Hand) (hand: Hand): Bool := hand ∈ hands

theorem holdsTime ∀ (hands: Set Hand) (hand: Hand):
    holds.time hands hand = Set.contains.time hands hand Ord.compare.cost + 1 :=
  byComputing

-- The method's cost on its own, passed on unapplied and applied.
theorem lookupCost ∀ (hands: Set Hand) (hand: Hand):
    Set.contains.time hands hand Ord.compare.cost = Set.contains.time hands hand (a b => Ord.compare.cost a b) :=
  byComputing

def handCost: Hand → Hand → Nat := Ord.compare.cost

-- One comparison costs the keys' comparison and a constant number of calls.
theorem handCostIs ∀ (a b: Hand): handCost a b = Nat.compare.time a.n b.n + 3 := byComputing

-- `Ord.compare.cost` is what one comparison costs at a key type's `Ord`
-- instance, whichever kind it is: the cost a time function passes for
-- `compare` where it calls `Set.contains` and the like, so a cost proof
-- about a record key can name it (SW-5820).
import Std (Eq, Int, List, Nat, Ord, Ordering, Pair, Set)

type Spot = { x: Int, y: Int }

def has (set: Set Spot) (at: Spot): Bool := at ∈ set

-- It is the very term `has.time` passes.
theorem hasTime ∀ (set: Set Spot) (at: Spot): has.time set at = Set.contains.time set at Ord.compare.cost + 1 :=
  byComputing

-- A derived order compares the fields in turn: two method calls, the two
-- comparisons and `andThen`.
theorem Spot.compareCostIs ∀ (a b: Spot):
    Ord.compare.cost a b
      = Int.compare.time a.x b.x
        + Int.compare.time a.y b.y
        + Ordering.andThen.time (a.x.compare b.x) (a.y.compare b.y)
        + 2 :=
  byComputing

theorem Spot.compareCostAtMost ∀ (a b: Spot): Ord.compare.cost a b ≤ 11 :=
  arithmetic [
    Int.compareTimeAtMost a.x b.x,
    Int.compareTimeAtMost a.y b.y,
    Std.Ordering.andThenTimeIs (a.x.compare b.x) (a.y.compare b.y)
  ]

theorem hasAtMost ∀ (set: Set Spot) (at: Spot):
    Set.contains.time set at Ord.compare.cost ≤ (3 * Nat.log2 (set.size + 1) + 3) * 13 + 7 :=
  Set.containsTimeAtMost set at _ 11 (other => Spot.compareCostAtMost at other)

-- A type's parameter: its field's cost is filled in from the instance at
-- that type.
type Tagged (a: Type) = { tag: a, weight: Int }

theorem Tagged.compareCostIs ∀ (a b: Tagged Nat):
    Ord.compare.cost a b
      = Nat.compare.time a.tag b.tag
        + Int.compare.time a.weight b.weight
        + Ordering.andThen.time (a.tag.compare b.tag) (a.weight.compare b.weight)
        + 2 :=
  byComputing

-- Std's instances: a named comparison, a pair's and a list's.
theorem intCost ∀ (a b: Int): Ord.compare.cost a b = Int.compare.time a b := byComputing

theorem pairCost ∀ (p q: (Int, Nat)):
    Ord.compare.cost p q = Pair.compareWith.time Int.compare Nat.compare p q Int.compare.time Nat.compare.time :=
  byComputing

theorem listCost ∀ (xs ys: List Nat):
    Ord.compare.cost xs ys = List.compareLex.time Nat.compare xs ys Nat.compare.time :=
  byComputing

-- An instance declared by hand.
type Item = { name: Text, price: Nat }

theorem Item.byPriceInjective ∀ (x y: Item) (h: (x.price, x.name) = (y.price, y.name)): x = y := match x, y with
  | { name = n1, price = p1 }, { name = n2, price = p2 } => rewrite Eq.cong Pair.fst h, Eq.cong Pair.snd h

instance Item.instOrd: Ord Item := Ord.byKey ((i: Item) => (i.price, i.name)) Item.byPriceInjective

def tea: Item := { name = "tea", price = 3 }
def jam: Item := { name = "jam", price = 4 }

theorem itemCostCounts: (Ord.compare.cost tea jam == 0) = False := byComputing

-- Without arguments, where its type is known.
def spotCost: Spot → Spot → Nat := Ord.compare.cost

test "a comparison of two spots" := spotCost { x = 1, y = 2 } { x = 1, y = 3 } != 0

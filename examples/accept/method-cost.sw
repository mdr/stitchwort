-- `Ord.compare.cost` is what one comparison costs at a key type's `Ord`
-- instance, whichever kind it is: the cost a time function passes for
-- `compare` where it calls `Set.contains` and the like, so a cost proof
-- about a record key can name it (SW-5820).
import Std (Add, Eq, Int, List, Mod, Nat, Ord, Ordering, Pair, Set, Show)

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

-- An instance declared by hand from a named comparison: its cost is that
-- comparison's time, and a lookup's time passes it.
type Hand = { rank: Nat }

def Hand.cmp (a b: Hand): Ordering := Nat.compare a.rank b.rank

theorem Hand.cmpEqual ∀ (a b: Hand) (h: Hand.cmp a b = Equal): a = b := match a, b with
  | { rank = m }, { rank = n } => rewrite Nat.compareEqual m n h

instance Hand.instOrd: Ord Hand :=
  Ord.fromCompare Hand.cmp Hand.cmpEqual (a b => Nat.compareFlip a.rank b.rank) (a b c =>
    Nat.compareTrans a.rank b.rank c.rank)

theorem Hand.compareCostIs ∀ (a b: Hand): Ord.compare.cost a b = Hand.cmp.time a b := byComputing

def holds (hands: Set Hand) (hand: Hand): Bool := hand ∈ hands

theorem holdsTime ∀ (hands: Set Hand) (hand: Hand):
    holds.time hands hand = Set.contains.time hands hand Ord.compare.cost + 1 :=
  byComputing

-- An order built by `Ord.byKey` from a lambda: its cost is computed out,
-- since the comparison as built isn't a term the kernel can check. Both
-- with arguments and passed on as a cost.
type Item = { name: Text, price: Nat }

theorem Item.priceInjective ∀ (x y: Item) (h: (x.price, x.name) = (y.price, y.name)): x = y := match x, y with
  | { name = n1, price = p1 }, { name = n2, price = p2 } => rewrite Eq.cong Pair.fst h, Eq.cong Pair.snd h

instance Item.instOrd: Ord Item := Ord.byKey ((item: Item) => (item.price, item.name)) Item.priceInjective

def tea: Item := { name = "tea", price = 3 }
def jam: Item := { name = "jam", price = 4 }

theorem itemCostCounts: (Ord.compare.cost tea jam == 0) = False := byComputing

theorem itemLookup ∀ (items: Set Item) (item: Item):
    Set.contains.time items item Ord.compare.cost = Set.contains.time items item (a b => Ord.compare.cost a b) :=
  byComputing

-- Found late: the function it is passed to says the type, under binders.
theorem late ∀ (count: Nat) (xs ys: List Spot):
    (f => f xs ys) Ord.compare.cost = List.compareLex.time Ord.compare xs ys Ord.compare.cost :=
  byComputing

-- An instance with a parameter that is a variable here.
theorem modCost ∀ (n: Nat) (a b: Mod n): Ord.compare.cost a b = Ord.compare.cost a b := byComputing

-- Other interfaces' methods.
theorem addCost ∀ (a b: Nat): Add.add.cost a b = 1 := byComputing

theorem showCost ∀ (n: Nat): Show.toText.cost n = Nat.toText.time n := byComputing

-- Without arguments, where its type is known.
def spotCost: Spot → Spot → Nat := Ord.compare.cost

test "a comparison of two spots" := spotCost { x = 1, y = 2 } { x = 1, y = 3 } != 0

-- In a test, at a type whose cost nothing above has named.
type Peg = { hole: Nat }

test "a comparison of two pegs" := Ord.compare.cost ({ hole = 1 }: Peg) { hole = 2 } != 0

-- Passed to a lemma whose bound on it is a constant, where nothing says
-- the lemma's type first (a `let` or a fact): the bound's `≤` takes the
-- comparison's own `+ 2` off both sides, so the two `≤` calls differ
-- until the cost is filled in, and wait for it (SW-5851). Through a type
-- alias for the key too.
type Spots = List Spot
type Place = Spot

theorem fromListAtMost ∀ (spots: Spots):
    Set.fromList.time spots Ord.compare.cost
      ≤ ((3 * Nat.log2 (spots.length + 1) + 3) * (11 + 35) + 8) * spots.length + 6 :=
  let bound := Set.fromListTimeAtMostLength spots Ord.compare.cost 11 (a b => Spot.compareCostAtMost a b)
  bound

theorem placesAtMost ∀ (places: List Place):
    Set.fromList.time places Ord.compare.cost
      ≤ ((3 * Nat.log2 (places.length + 1) + 3) * (11 + 35) + 8) * places.length + 6 :=
  arithmetic [Set.fromListTimeAtMostLength places Ord.compare.cost 11 (a b => Spot.compareCostAtMost a b)]

theorem placesAtMostApplied ∀ (places: List Place):
    Set.fromList.time places (a b => Ord.compare.cost a b)
      ≤ ((3 * Nat.log2 (places.length + 1) + 3) * (11 + 35) + 8) * places.length + 6 :=
  arithmetic [Set.fromListTimeAtMostLength places (a b => Ord.compare.cost a b) 11 (a b => Spot.compareCostAtMost a b)]

theorem placesAtMostBare ∀ (places: List Place):
    Set.fromList.time places Ord.compare.cost
      ≤ ((3 * Nat.log2 (places.length + 1) + 3) * (11 + 35) + 8) * places.length + 6 :=
  arithmetic [Set.fromListTimeAtMostLength places Ord.compare.cost 11 Spot.compareCostAtMost]

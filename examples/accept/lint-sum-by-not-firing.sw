-- `sum-by` fires only for the library's `map` straight into the library's
-- `sum`: a `Set`'s `map` collapses duplicates, so it is a different sum; a
-- user's own `map` or `sum`, a mapped list that is named, and `sumBy`
-- already written are left alone.
import Std (List, Nat, Set)

def setMap (s: Set Nat): Nat := (s.map (x => x / 2)).sum

type Bag = { items: List Nat }

def Bag.map (bag: Bag) (f: Nat → Nat): List Nat := bag.items.map f

def Bag.sum (xs: List Nat): Nat := xs.length

def ownMap (bag: Bag): Nat := (bag.map (x => x + 1)).sum

def ownSum (xs: List Nat): Nat := Bag.sum (xs.map (x => x + 1))

def named (xs: List Nat): Nat :=
  let ys := xs.map (x => x + 1)
  ys.sum + ys.length

def written (xs: List Nat): Nat := xs.sumBy (x => x + 1)

def plain (xs: List Nat): Nat := xs.sum

def twoStages (xs: List Nat): List Nat := xs.map (x => x + 1) |> .map (x => x * 2)

@[allow "sum-by"]
def allowed (xs: List Nat): Nat := (xs.map (x => x + 1)).sum

def ownSumApplied (xs: List Nat): Nat := Bag.sum (xs.map (x => x + 1))

def sumApplied (xs: List Nat): Nat := List.sum xs

-- A theorem and a `Prop`-valued definition state the form, they don't run it.
def Total (xs: List Nat) (total: Nat): Prop := total = List.sum (xs.map (x => x + 1))

theorem totalIsSumBy ∀ (xs: List Nat): List.sum (xs.map (x => x + 1)) = xs.sumBy (x => x + 1) :=
  List.sumMap xs (x => x + 1)

theorem totalTwice ∀ (xs: List Nat): (xs.map (x => x + 1)).sum = xs.sumBy (x => x + 1) := List.sumMap xs (x => x + 1)

def ownPrefix (bag: Bag): Nat := List.sum (Bag.map bag (x => x + 1))

-- Chapter 11: keeping a derived value instead of rebuilding it.

import Std (List, Map, Text)

-- begin slow
type PriceList = { entries: List (Text, Nat) }

-- slow: builds the whole map on every lookup
def PriceList.lookup (prices: PriceList) (item: Text): Option Nat := (Map.fromList prices.entries).get item

type Order = { items: List Text }

-- slow: one lookup per item, so the map is rebuilt for every item
def Order.total (order: Order) (prices: PriceList): Nat := order.items.filterMap (item => prices.lookup item) |> .sum
-- end slow

-- begin let
-- fast: build the map once, then pass it in to the walk over the items
def Order.totalWith (order: Order) (table: Map Text Nat): Nat := order.items.filterMap (item => table.get item) |> .sum

def Order.totalFast (order: Order) (prices: PriceList): Nat :=
  let table := Map.fromList prices.entries
  order.totalWith table
-- end let

-- begin constructor
-- The map is stored in the record, and only the constructor fills it in.
type IndexedPrices = { entries: List (Text, Nat), byName: Map Text Nat }

def IndexedPrices.of (entries: List (Text, Nat)): IndexedPrices := { entries, byName = Map.fromList entries }

-- fast: a read of the stored map
def IndexedPrices.lookup (prices: IndexedPrices) (item: Text): Option Nat := prices.byName.get item
-- end constructor

def sample: PriceList := { entries = [("tea", 250), ("cake", 400)] }
def sampleOrder: Order := { items = ["tea", "cake", "tea", "unknown"] }

test "the slow total" := sampleOrder.total sample == 900
test "the fast total agrees" := sampleOrder.totalFast sample == 900
test "the stored map agrees" :=
  let indexed := IndexedPrices.of sample.entries
  indexed.lookup "cake" == Some 400 && (sampleOrder.items.filterMap (item => indexed.lookup item) |> .sum) == 900

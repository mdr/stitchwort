-- expect-warning: W-ARRAY-COPY
-- A call whose result is a record field of its argument (`bag.itemsOf`)
-- relies on that field, not on the whole record: a definition that
-- changes the array it returns does it in place, reading another field
-- afterwards (`bag.count`) copies nothing, and a caller using the field
-- again pays the copy of that array at the call, `size + 1`.
import Std (Array, Nat)

def hundred: Array Nat := Array.replicate (count := 100) 0

type Bag = { items: Array Nat, count: Nat }

def Bag.itemsOf (bag: Bag): Array Nat := bag.items

def grow (bag: Bag): Array Nat := bag.itemsOf.push 1

def growAndCount (bag: Bag): Nat := (grow bag).size + bag.count

theorem growAndCountInPlace ∀ (a: Array Nat) (n: Nat): growAndCount.time { items = a, count = n } = 8 := byComputing

def growAndKeep (bag: Bag): Nat := (grow bag).size + bag.items.size

theorem growAndKeepCopies: growAndKeep.time { items = hundred, count = 0 } = 110 := byComputing

def growFresh (count: Nat): Nat := (grow { items = Array.replicate count 0, count = 0 }).size

theorem growFreshInPlace ∀ (count: Nat): growFresh.time count = count + 7 := byComputing

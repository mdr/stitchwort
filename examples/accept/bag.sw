-- `Bag k`: a multiset, items with how many of each. A count of 0 can't be
-- stored, so bags with the same counts are equal, and `isEmpty` and `size`
-- mean what they say.
import Std (IO, List, Bag)

def orders: List Text := ["tea", "coffee", "tea", "water", "tea", "coffee"]

test "counting" := orders.toBag.count "tea" == 3 && orders.toBag.count "juice" == 0
test "the size is the number of orders" := orders.toBag.size == 6
test "the most common" := orders.toBag.mostCommon == Some "tea"
test "the same counts, the same bag" := orders.toBag == ["coffee", "water", "coffee", "tea", "tea", "tea"].toBag

-- Serve the most common drink first, one at a time, until none are left. The
-- loop ends because each step takes a drink the bag holds.
def serve (waiting: Bag Text): List Text
    decreasing waiting.size
:=
  match next: waiting.mostCommon with
    | None => []
    | Some drink => [drink, ..serve (waiting.take drink) [decreasing := waiting.sizeTakeMostCommon drink next]]

test "serving" := serve orders.toBag == ["tea", "coffee", "tea", "coffee", "tea", "water"]

-- Taking the last of a drink removes it: a bag taken down to nothing is the
-- empty bag, not a bag holding a count of 0. `Bag` is abstract, so an equation
-- between bags is proved with its lemmas, not by computing.
theorem drained: ["tea"].toBag.take "tea" = Bag.empty :=
  rewrite Bag.toBagCons "tea" [], Bag.toBagNil then Bag.takeAdd Bag.empty "tea"
test "drained" := (["tea"].toBag.take "tea").isEmpty

-- Every order is served, whatever the orders.
theorem serveAll ∀ (waiting: Bag Text): (serve waiting).length = waiting.size
    decreasing waiting.size
:=
  rewrite serve.unfold waiting then
    match next: waiting.mostCommon with
      | None => rewrite (Bag.mostCommonNone waiting).forward next
      | Some drink =>
        let rest := serveAll (waiting.take drink) [decreasing := waiting.sizeTakeMostCommon drink next]
        let fewer := Bag.sizeTake waiting drink (Bag.mostCommonPresent waiting drink next)
        arithmetic

-- A list's bag counts as `List.count` does, and holds the list's items.
theorem counted ∀ (xs: List Text) (drink: Text): xs.toBag.count drink = xs.count (== drink) :=
  Bag.countFromList xs drink
theorem sameItems ∀ (xs: List Text): List.Perm xs.toBag.toList xs := Bag.toListPerm xs

def main(): {IO} () := IO.print "${orders.toBag}: serve ${serve orders.toBag}"

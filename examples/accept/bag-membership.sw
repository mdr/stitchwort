-- `x ∈ bag` on a `Bag` is `bag.contains x = True`, as it is on a set or a
-- map, and `bag.contains x` reads as the count being at least 1.
import Std (Bag, List)

def cart: Bag Text := ["bread", "milk", "bread"].toBag

-- Where a `Bool` is expected, `item ∈ cart` is the test itself.
def pay (item: Text): Text := if item ∈ cart then "paid" else "none"

test "paying for what the bag holds" := pay "bread" == "paid" && pay "eggs" == "none"

-- In a statement, `item ∈ cart` is the proposition the test reads as, so the
-- theorem takes it as a proof that the bag holds at least one `item`.
theorem inCartPresent ∀ (item: Text) (there: item ∈ cart): 0 < cart.count item :=
  (Bag.containsReads cart item).forward there

-- The other way: a count of at least one is membership.
theorem presentInCart ∀ (item: Text) (more: 0 < cart.count item): item ∈ cart :=
  (Bag.containsReads cart item).backward more

theorem breadInCart: "bread" ∈ cart := (Bag.containsReads cart "bread").backward (byComputing)

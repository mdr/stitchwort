-- The order of a record with one data field is that field's, by computing, as
-- a `new` type's is (omega-new-types.sw): a fact about two of them is the fact
-- about their fields, and the other way round. A proof beside the field makes no
-- difference, and nor does a type parameter. (docs/syntax.md, "Deriving".)
import Std (Bool, List, Nat, Ord, Text)

type Seconds = { value: Nat }
type Small = { size: Nat, ok: size < 100 }
type Box (a: Type) = { item: a }
type Name = { text: Text }

theorem less ∀ (a b: Seconds) (h: a < b): a.value < b.value := h
theorem atMost ∀ (a b: Seconds) (h: a ≤ b): a.value ≤ b.value := h
theorem built ∀ (a b: Seconds) (h: a.value < b.value): a < b := h

theorem smaller ∀ (a b: Small) (h: a < b): a.size < b.size := h
theorem smallerPlusOne ∀ (a b: Small) (h: a < b): a.size + 1 ≤ b.size := arithmetic
theorem inBoxes ∀ (a b: Box Nat) (h: a < b): a.item < b.item := h
theorem anyBox ∀ [auto Ord a] (x y: Box a) (h: x < y): x.item < y.item := h
theorem named ∀ (a b: Name) (h: a < b): a.text < b.text := h

-- The order is the one there always was: the field's.
def seconds (values: List Nat): List Seconds := values.map (value => { value })

test "a list is sorted by the field" := (seconds [30, 7, 100, 7]).sort == seconds [7, 7, 30, 100]

test "each comparison is the field's" :=
  let three: Seconds := { value = 3 }
  let four: Seconds := { value = 4 }
  Ord.compare three four == Less ∧ Ord.compare four three == Greater ∧ Ord.compare three three == Equal

test "texts by their characters" :=
  let ann: Name := { text = "Ann" }
  let bob: Name := { text = "Bob" }
  ann < bob ∧ ¬(bob ≤ ann)

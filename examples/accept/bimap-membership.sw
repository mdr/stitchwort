-- `key ∈ bimap` is `bimap.contains key = True`, as it is on a set or a map,
-- so `value ∈ bimap.inverse` is `bimap.containsValue value`. `!in` is the
-- negation, and a bounded binder `∀ (key ∈ bimap)` ranges over the keys.
import Std (BiMap, Bool, Nat, Text)

def seats: BiMap Text Nat := (BiMap.fromList [("ada", 1), ("grace", 2)]).getOrElse BiMap.empty

-- Where a `Bool` is expected, `seat ∈ seats.inverse` is the test itself.
def occupant (seat: Nat): Text := if seat ∈ seats.inverse then "taken" else "free"

test "which seats are taken" := occupant 1 == "taken" && occupant 7 == "free" && "zoe" !in seats

-- A key in: `contains` reads as `get` finding something.
theorem adaSeated: "ada" ∈ seats := byComputing

-- No such key. `containsFalseOfNone` gives the test `False`, which refutes
-- the membership's `contains = True`.
theorem zoeAbsent: "zoe" ∉ seats := member =>
  Bool.falseNotTrue (rewrite BiMap.containsFalseOfNone seats "zoe" (byComputing) at member)

-- A value is a key of the inverse, in the same way.
theorem seatOne: 1 ∈ seats.inverse := byComputing

-- A bounded binder ranges over the keys, as over a map's.
def Below (m: BiMap Nat Text) (n: Nat): Prop := ∀ (key ∈ m) => key < n

theorem under ∀ (m: BiMap Nat Text) (n: Nat) (below: Below m n) (key: Nat) (there: key ∈ m): key < n := below key there

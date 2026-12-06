-- `all` and `any` test every pair of a bimap with a function of key and
-- value, as a map's do; `allReads` and `anyReads` say what they mean in
-- terms of `get`.
import Std (BiMap, Bool, Nat, Text)

def seats: BiMap Text Nat := (BiMap.fromList [("ada", 1), ("grace", 2)]).getOrElse BiMap.empty

test "all and any over pairs" :=
  seats.all (name seat => seat > 0) && seats.any (name seat => name == "grace") && !(seats.all (name seat => seat > 1))

-- A property of every pair, read as a fact about `get`.
theorem seatsPositive ∀ (key: Text) (seat: Nat) (found: seats.get key = Some seat): seat > 0 :=
  (BiMap.allReads seats (name n => n > 0)).forward byComputing key seat found

-- Some pair has the property, and `get` finds it.
theorem someoneInTwo: ∃ (key: Text) (seat: Nat) => seats.get key = Some seat ∧ (seat == 2) = True :=
  (BiMap.anyReads seats (name n => n == 2)).forward byComputing

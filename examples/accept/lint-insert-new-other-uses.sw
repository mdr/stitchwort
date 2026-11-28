-- `insert-new` is left out where the new set isn't the only set the
-- `else` branch uses (`seen.size` is the old one's), where the key
-- inserted isn't the key looked up, and where the `then` branch inserts
-- too.
import Std (List, Nat, Set)

def sizeAfter (seen: Set Nat) (x: Nat): Nat := if seen.contains x then 0 else seen.size + (seen.insert x).size

def otherKey (seen: Set Nat) (x: Nat): Set Nat := if seen.contains x then seen else seen.insert (x + 1)

def bothInsert (seen: Set Nat) (x: Nat): Set Nat := if seen.contains x then seen.insert x else seen.insert x

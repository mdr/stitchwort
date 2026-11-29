-- `insert-new` needs the library's `Set`: a `Set` of this file's own, the
-- key inserted not being the key looked up, the set used in the other
-- branch beyond the insert, or an insert in the branch where the key is
-- there, are not `Set.insertNew`.
import Std (List, Nat)

type Set = | Items (items: List Nat)

@[allow "membership-list"]
def Set.contains (set: Set) (key: Nat): Bool := set.items.contains key

def Set.insert (set: Set) (key: Nat): Set := Items [key, ..set.items]

def ownSet (seen: Set) (x: Nat): Set := if Set.contains seen x then seen else Set.insert seen x

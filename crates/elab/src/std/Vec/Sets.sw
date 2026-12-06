--| `Vec k n` as a `Set k`: the distinct elements, in order.
-- Its own file because Set/Set.sw needs Map/Map.sw, which Vec/Vec.sw comes before (as NonEmptyList/Sets.sw).

import Std (Eq)

--| The distinct elements as a `Set` ([`Vec.toSetToList`]).
def Vec.toSet [auto ord: Ord k] (v: Vec k n): Set k := List.toSet v.toList

theorem Vec.toSetToList ∀ [auto ord: Ord k] (v: Vec k n): v.toSet = List.toSet v.toList := byComputing

-- expect-warning: L-MEMBERSHIP
-- Membership written the long way is `x ∈ c`: `List.Mem x xs` (and `¬ List.Mem
-- x xs`, `x ∉ xs`), a set's, a map's, a bag's or a bimap's `s.contains x = True`, and a
-- `Bool` test `s.contains x` on a set, a map, a bag or a bimap (and `!s.contains x`).
-- The lint `membership` (a hint) says so, and its fix writes it, as the same
-- term. An operand that binds more loosely than `∈`, and the whole where a
-- tighter operator is next to it, get brackets.
import Std (List, Nat, Bool, Set, Map, Bag, BiMap, Text, Option)

theorem inList ∀ (x: Nat) (xs: List Nat) (h: List.Mem x xs): List.Mem x xs := h

theorem inPairs ∀ (i x: Nat) (xs: List (Nat, Nat)) (h: List.Mem (i, x) xs): List.Mem (i, x) xs := h

theorem notInList ∀ (x: Nat) (xs: List Nat) (h: ¬List.Mem x xs): ¬List.Mem x xs := h

theorem inSet ∀ (x: Nat) (s: Set Nat) (h: s.contains x = True): s.contains x = True := h

theorem notInSet ∀ (x: Nat) (s: Set Nat) (h: !(s.contains x = True)): !(s.contains x = True) := h

theorem inMap ∀ (k: Nat) (m: Map Nat Text) (h: Map.contains m k = True): m.contains k = True := h

theorem inBag ∀ (x: Nat) (b: Bag Nat) (h: b.contains x = True): b.contains x = True := h

theorem inBimap ∀ (k: Nat) (m: BiMap Nat Text) (h: m.contains k = True): m.contains k = True := h

theorem notInBag ∀ (x: Nat) (b: Bag Nat) (h: !(b.contains x = True)): !(b.contains x = True) := h

theorem appended ∀ (x: Nat) (xs ys: List Nat) (h: List.Mem x (xs ++ ys)): List.Mem x (xs ++ ys) := h

def seenSet (x: Nat) (s: Set Nat): Bool := s.contains x

def freshSet (x: Nat) (s: Set Nat): Bool := !s.contains x

def seenBag (x: Nat) (b: Bag Nat): Bool := b.contains x

def seenBimap (k: Nat) (m: BiMap Nat Text): Bool := m.contains k

def freshBag (x: Nat) (b: Bag Nat): Bool := !b.contains x

def calledBag (x: Nat) (b: Bag Nat): Bool := Bag.contains b x

def either (x y: Nat) (s: Set Nat): Bool := s.contains x || !s.contains y

def branch (x: Nat) (s: Set Nat): Nat := if s.contains x then 1 else 0

def keep (s: Set Nat) (xs: List Nat): List Nat := xs.filter (x => s.contains x)

def keys (m: Map Nat Text) (xs: List Nat): List Nat := xs.filter (x => !m.contains x)

def called (x: Nat) (s: Set Nat): Bool := Set.contains s x

def shifted (x: Nat) (s: Set Nat): Bool := s.contains (x + 1)

def optional (x: Nat) (s: Set Nat): Option Bool := Some (s.contains x)

def both [a b: Type] (f g: b → a) (x: b): a := f x

def typedParameter (y: Nat) (s: Set Nat): Bool := both ((t: Set Nat) => y == 0 || t.contains y) (_ => False) s

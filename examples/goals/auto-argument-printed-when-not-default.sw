-- A type's `auto` argument is printed only when it isn't the one instance
-- search finds: `Set Nat` for the usual ordering, `Set Nat [ord :=
-- descending]` for another, `[ord := o]` for a variable.
import Std (Eq, Map, Nat, Ord, Set)

def descending: Ord Nat :=
  Ord.fromCompare
    (x y => Nat.compare y x)
    (x y h => Eq.flipped (Nat.compareEqual y x h))
    (x y => Nat.compareFlip y x)
    (x y z h1 h2 => Nat.compareTrans z y x h2 h1)

theorem usual ∀ (a: Set Nat) (m: Map Nat Text): a = a := ?

theorem custom ∀ (a: Set Nat [ord := descending]): a = a := ?

theorem generic ∀ (a: Set k [ord := o]): a = a := ?

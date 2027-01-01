-- A comparison on or inside a side of `=` is the `Bool` it decides where the
-- other side is made of `Bool`s, whether or not there is a number in it. Each
-- theorem says that the form on the left means the one on the right, which
-- writes the `Bool` out. (SW-9319, SW-9320)
import Std (List, Nat)

-- The comparison is a side.
theorem plain ∀ (xs ys: List Nat): ((xs != ys) = True) = (((xs != ys): Bool) = True) := byComputing
theorem empty ∀ (xs: List Nat): ((xs != []) = True) = (((xs != []): Bool) = True) := byComputing
theorem number ∀ (xs: List Nat): ((xs != [1]) = True) = (((xs != [1]): Bool) = True) := byComputing
theorem isFalse ∀ (xs ys: List Nat): ((xs != ys) = False) = (((xs != ys): Bool) = False) := byComputing
theorem onTheRight ∀ (xs ys: List Nat): (True = (xs != ys)) = (True = ((xs != ys): Bool)) := byComputing
theorem equal ∀ (x y: Nat): ((x = y) = True) = (((x = y): Bool) = True) := byComputing
theorem member ∀ (x: Nat) (xs: List Nat): ((x ∈ xs) = True) = (((x ∈ xs): Bool) = True) := byComputing
theorem tested ∀ (x y: Nat): ((x != y) == True) = (((x != y): Bool) == True) := byComputing

-- It is inside a constructor, a list or a pair.
theorem some ∀ (xs ys: List Nat): (Some (xs != ys) = Some True) = (Some ((xs != ys): Bool) = Some True) := byComputing
theorem someNumber ∀ (x: Nat): (Some (x != 3) = Some True) = (Some ((x != 3): Bool) = Some True) := byComputing
theorem someFalse ∀ (xs: List Nat): (Some (xs != []) = Some False) = (Some ((xs != []): Bool) = Some False) :=
  byComputing
theorem someRight ∀ (xs: List Nat): (Some True = Some (xs != [])) = (Some True = Some ((xs != []): Bool)) := byComputing
theorem someLess ∀ (x y: Nat): (Some (x < y) = Some True) = (Some ((x < y): Bool) = Some True) := byComputing
theorem someEqual ∀ (x y: Nat): (Some (x = y) = Some True) = (Some ((x = y): Bool) = Some True) := byComputing
theorem someMember ∀ (x: Nat) (xs: List Nat): (Some (x ∈ xs) = Some True) = (Some ((x ∈ xs): Bool) = Some True) :=
  byComputing
theorem someOther ∀ (x y: Nat): (Some (x != 3) = Some (y == 4)) = (Some ((x != 3): Bool) = Some (y == 4)) := byComputing
theorem listed ∀ (x y: Nat): ([x != y] = [True]) = ([((x != y): Bool)] = [True]) := byComputing
theorem paired ∀ (x y: Nat): ((x != y, x) = (True, y)) = ((((x != y): Bool), x) = (True, y)) := byComputing

-- Where nothing says `Bool`, it is a proposition.
theorem twoOrders ∀ (a b c d: Nat): ((a < b) = (c < d)) = (((a < b): Prop) = ((c < d): Prop)) := byComputing
theorem besideProp ∀ (a b: Nat) (p: Prop): (Some (a < b) = Some p) = (Some ((a < b): Prop) = Some p) := byComputing
theorem twoInside ∀ (a b c d: Nat): (Some (a < b) = Some (c < d)) = (Some ((a < b): Prop) = Some ((c < d): Prop)) :=
  byComputing
-- Nor where nothing decides it: this is as it was written.
@[allow "bool-false-prop"]
theorem undecided ∀ (f: Nat → Nat): (Some (f = f) = Some True) = (Some ((f = f): Prop) = Some (True: Prop)) :=
  byComputing

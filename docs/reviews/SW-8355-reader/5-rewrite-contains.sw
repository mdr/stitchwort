-- Finding 5. `rewrite` between `if n ∈ s` in a function and `if s.contains n`
-- in a statement, either way round, on every kind of collection.
import Std (Bool, List, Map, Nat, Set, Text)

def onSet (n: Nat) (s: Set Nat): Nat := if n ∈ s then 1 else 2

theorem setTo ∀ (n: Nat) (s: Set Nat) (h: onSet n s = 7): (if s.contains n then 1 else 2) = 7 := rewrite h

theorem setFrom ∀ (n: Nat) (s: Set Nat) (h: (if s.contains n then 1 else 2) = 7): onSet n s = 7 := rewrite h

def onList (n: Nat) (s: List Nat): Nat := if n ∈ s then 1 else 2

theorem listTo ∀ (n: Nat) (s: List Nat) (h: onList n s = 7): (if s.contains n then 1 else 2) = 7 := rewrite h

def onMap (n: Nat) (s: Map Nat Text): Nat := if n ∈ s then 1 else 2

theorem mapTo ∀ (n: Nat) (s: Map Nat Text) (h: onMap n s = 7): (if s.contains n then 1 else 2) = 7 := rewrite h

def onRange (n: Nat): Nat := if n ∈ 3 ..< 9 then 1 else 2

theorem rangeTo ∀ (n: Nat) (h: onRange n = 7): (if List.inRange n 3 9 then 1 else 2) = 7 := rewrite h

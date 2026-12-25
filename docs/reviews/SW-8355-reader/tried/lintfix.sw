-- Files that check today, for the lint `membership-list` to fix: do they still check?
import Std (Bool, Eq, List, Map, Nat, Set)

def size (n: Nat) (s: Set Nat): Nat := if s.contains n then 1 else 2

theorem sizeBack ∀ (n: Nat) (s: Set Nat) (h: size n s = 7): (if s.contains n then 1 else 2) = 7 := rewrite h

def pick (s: List Nat): Nat → Nat
  | n if s.contains n => n
  | _ => 0

theorem pickIn ∀ (s: List Nat) (n: Nat) (h: s.contains n = True): pick s n = n := pick.eq1 s n h

theorem pickOut ∀ (s: List Nat) (n: Nat) (h: s.contains n = False): pick s n = 0 := pick.eq2 s n h

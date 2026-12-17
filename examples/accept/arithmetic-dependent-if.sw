-- `arithmetic` reads and proves an `if h: c then … else False` (and `if h: c
-- then False else …`) whose branch uses its proof `h`: the branch is given
-- the proof the test gives it, as a split by `cases` would (SW-2816).

import Std (Fin)

def below (n: Nat) (h: n < 5): Bool := n < 4

def atLeast (n: Nat) (r: ¬(n < 5)): Bool := n ≥ 7

theorem testOfThen ∀ (n: Nat) (g: (if h: n < 5 then (Fin.ofNatLt 5 n h).toNat < 7 else False) = True): n < 5 :=
  arithmetic

theorem branchOfThen ∀ (n: Nat) (g: (if h: n < 5 then below n h else False) = True): n < 4 := arithmetic

theorem branchOfElse ∀ (n: Nat) (g: (if h: n < 5 then False else atLeast n h) = True): n ≥ 7 := arithmetic

theorem proveThen ∀ (n: Nat) (lt: n < 3): (if h: n < 5 then below n h else False) = True := arithmetic

theorem proveElse ∀ (n: Nat) (ge: 9 ≤ n): (if h: n < 5 then False else atLeast n h) = True := arithmetic

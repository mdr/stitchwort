namespace Probe.Main

import Std (Bool, Nat, List)

def tri: Nat → Nat
  | 0 => 0
  | Succ n => tri n + n + 1

def half: Nat → Nat
  | 0 => 0
  | Succ n => n

type Pt = { x: Nat, y: Nat }

def mk (n: Nat): Pt := match n with
  | 0 => { x = 0, y = 0 }
  | Succ m => { x = m, y = 1 }

theorem recursive ∀ (u w: Nat → Nat) (lem: ∀ (n: Nat) => u (tri n) ≤ w n) (lem2: ∀ (j: Nat) => 7 ≤ u j): 7 ≤ w 6 :=
  arithmetic [lem _, lem2 (tri 6)]

theorem numCase ∀ (u w: Nat → Nat) (lem: ∀ (n: Nat) => u (half n) ≤ w n) (lem2: ∀ (j: Nat) => 7 ≤ u j): 7 ≤ w 6 :=
  arithmetic [lem _, lem2 (half 6)]

theorem times ∀ (u w: Nat → Nat) (k: Nat) (lem: ∀ (n: Nat) => u (n * k) ≤ w n) (lem2: ∀ (j: Nat) => 7 ≤ u j): 7 ≤ w 6 :=
  arithmetic [lem _, lem2 (6 * k)]

theorem divided ∀ (u w: Nat → Nat) (lem: ∀ (n: Nat) => u (n / 2) ≤ w n) (lem2: ∀ (j: Nat) => 7 ≤ u j): 7 ≤ w 6 :=
  arithmetic [lem _, lem2 (6 / 2)]

theorem remainder ∀ (u w: Nat → Nat) (lem: ∀ (n: Nat) => u (n % 4) ≤ w n) (lem2: ∀ (j: Nat) => 7 ≤ u j): 7 ≤ w 6 :=
  arithmetic [lem _, lem2 (6 % 4)]

theorem minus ∀ (u w: Nat → Nat) (lem: ∀ (n: Nat) => u (n - 1) ≤ w n) (lem2: ∀ (j: Nat) => 7 ≤ u j): 7 ≤ w 6 :=
  arithmetic [lem _, lem2 (6 - 1)]

theorem ifTest ∀ (u w: Nat → Nat)
    (lem: ∀ (n: Nat) => u (if n == 6 then 1 else 2) ≤ w n)
    (lem2: ∀ (j: Nat) => 7 ≤ u j):
    7 ≤ w 6 :=
  arithmetic [lem _, lem2 1]

theorem length ∀ (u w: Nat → Nat)
    (lem: ∀ (n: Nat) => u (List.range 0 n).length ≤ w n)
    (lem2: ∀ (j: Nat) => 7 ≤ u j):
    7 ≤ w 6 :=
  arithmetic [lem _, lem2 (List.range 0 6).length]

theorem field ∀ (u w: Nat → Nat) (lem: ∀ (n: Nat) => u (mk n).x ≤ w n) (lem2: ∀ (j: Nat) => 7 ≤ u j): 7 ≤ w 6 :=
  arithmetic [lem _, lem2 (mk 6).x]

theorem function ∀ (u: (Nat → Nat) → Nat) (w: Nat → Nat)
    (lem: ∀ (n: Nat) => u (x => half n + x) ≤ w n)
    (lem2: ∀ (f: Nat → Nat) => 7 ≤ u f):
    7 ≤ w 6 :=
  arithmetic [lem _, lem2 (x => 5 + x)]

theorem sameHead ∀ (w: Nat → Nat)
    (lem: ∀ (n: Nat) => tri (half n) ≤ w n)
    (lem2: ∀ (j: Nat) => 7 ≤ tri j + j):
    7 ≤ w 6 + 5 :=
  arithmetic [lem _, lem2 (half 6)]

theorem list ∀ (u: List Nat → Nat) (w: Nat → Nat)
    (lem: ∀ (n: Nat) => u (List.range 0 n) ≤ w n)
    (lem2: ∀ (xs: List Nat) => 7 ≤ u xs):
    7 ≤ w 3 :=
  arithmetic [lem _, lem2 [0, 1, 2]]

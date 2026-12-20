namespace Probe

import Std (Eq, Exists)

def two (n: Nat): Nat := n + 2

theorem t: two 2 = 4 := byComputing

theorem neq: (3 == 4) = False := byComputing

def lam: Nat -> Nat := n => n + 1

def lam2: Nat -> Nat := (n: Nat) => n + 1

theorem conj ∀ (p q: Prop) (hp: p) (hq: q): p ∧ q := Both hp hq

theorem conjLeft ∀ (p q: Prop) (h: p ∧ q): p := h.left

theorem ex: ∃ (x: Nat) => x = 1 := Witness 1 byComputing

theorem flip ∀ (a b: Nat) (h: a = b): b = a := h.flipped

theorem flip2 ∀ (a b: Nat) (h: a = b): b = a := Eq.flipped h

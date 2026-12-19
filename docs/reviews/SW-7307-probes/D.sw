namespace D

import Std (List, Nat)

def pos8 (a b c d e f g h: Nat): List Nat := [a, b, c, d, e, f, g, h]

def slow (n: Nat): Nat := n + n * 2

opaque def sec (a b c: Nat): Nat := a * 100 + b * 10 + c

def twice (f: Nat → {e} Nat) (x: Nat): {e} Nat := f (f x)

def thrice (f: Nat → {e} Nat) (g: Nat → Nat) (x: Nat): {e} Nat := f (g (f (g (f x))))

-- Good: partial applications of `List.map`, a map of maps, a row-polymorphic
-- helper at the pure row with a stuck argument.
theorem g1 ∀ (n: Nat): [[n], [slow n, 2]].map (xs => xs.map (x => x + n)) = [[n + n], [slow n + n, 2 + n]] :=
  byComputing

theorem g2 ∀ (n: Nat): twice (x => x + slow n) 1 = 1 + slow n + slow n := byComputing

theorem g3 ∀ (n m: Nat): thrice (x => x + n) (y => (pos8 y (slow m) 3 4 5 6 7 8).length) 0 = 8 + n := byComputing

theorem g4 ∀ (n: Nat): [n, 2].map (twice (x => x + 1)) = [n + 2, 4] := byComputing

theorem g5 ∀ (n: Nat): sec (slow n) 2 (slow 1) = sec (n + n * 2) 2 3 := byComputing

-- Bad: each must be refused.
theorem h1 ∀ (n: Nat): sec (slow 1) 2 3 = 323 := byComputing

theorem h2 ∀ (n: Nat): sec (slow n) 2 3 = sec (slow n) 3 2 := byComputing

theorem h3 ∀ (n: Nat): [[n], [slow n, 2]].map (xs => xs.map (x => x + n)) = [[n + n], [slow n + n, 2]] := byComputing

theorem h4 ∀ (n m: Nat): twice (x => x + slow n) m = twice (x => x + slow m) n := byComputing

theorem h5 ∀ (n m: Nat): thrice (x => x + n) (y => (pos8 y (slow m) 3 4 5 6 7 8).length) 0 = 8 + m := byComputing

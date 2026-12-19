namespace B

import Std (List, Nat)

-- Every theorem here is false and must be refused.

def pos8 (a b c d e f g h: Nat): List Nat := [a, b, c, d, e, f, g, h]

def slow (n: Nat): Nat := n + n * 2

def P: Type := Pair (List (List Nat)) (List (Pair Nat Nat))

def pickT [t: Type]: t → t → Nat → t
  | x, y, 0 => x
  | x, y, _ => y

-- Arguments swapped across the non-quick one.
theorem b1 ∀ (n m: Nat): pos8 (slow n) 2 3 4 5 m 7 8 = pos8 (slow n) 2 3 4 5 7 m 8 := byComputing

theorem b2 ∀ (n m: Nat): pos8 m 2 3 (slow n) 5 6 7 8 = pos8 (slow n) 2 3 m 5 6 7 8 := byComputing

-- The trailing lambda reads the environment: two different environments.
theorem b3 ∀ (n m: Nat): [slow n].map (x => x + n) = [slow n].map (x => x + m) := byComputing

-- Pure-row map results differing only at a leaf.
theorem b4 ∀ (n: Nat):
    [n, slow n].map (x => pos8 x n 1 1 1 1 1 (slow x)) = [n, slow n].map (x => pos8 x n 1 1 1 1 1 (slow n)) :=
  byComputing

-- Type values sharing their arguments, differing at one leaf.
def castBad (x: Pair P (Pair P (List (Pair Nat Bool)))): Pair P (Pair P (List (Pair Nat Nat))) := x

def castBad2 (x: Pair P P): Pair P (Pair (List (List Nat)) (List (Pair Nat Bool))) := x

theorem b5 ∀ (n: Nat): pickT P (List Nat) n = pickT P (List Nat) (slow n + 1) := byComputing

theorem b6: pickT P (List Nat) (slow 0) = pickT P (List Nat) (slow 1) := byComputing

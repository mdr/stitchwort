namespace A

import Std (List, Nat)

def pos9 (a b c d e f g h i: Nat): List Nat := [a, b, c, d, e, f, g, h, i]

def pos8 (a b c d e f g h: Nat): List Nat := [a, b, c, d, e, f, g, h]

def slow (n: Nat): Nat := n + n * 2

def withProof (a: Nat) (p: a = a) (b: Nat) (k: Nat -> Nat): Nat := k (a * 10 + b)

def pick3 [t: Type]: t -> t -> t -> Nat -> t
  | x, y, z, 0 => x
  | x, y, z, 1 => y
  | x, y, z, _ => z

def r1: List Nat := pos8 (slow 1) 2 3 4 5 6 7 8

def r2: List Nat := pos8 1 2 3 (slow 4) 5 (slow 6) 7 8

def r3: List Nat := pos9 (slow 1) 2 3 4 5 6 7 8 (slow 9)

def r4 (y: Nat): Nat := withProof (slow 1) byComputing (slow 2) (z => z + y)

def r5: List Nat :=
  let f := pos8 (slow 1) 2 3
  f 4 5 6 7 (slow 8)

def r6: Nat := pick3 (x => x + 1) (x => x * 2) (x => 0) (slow 0) 10

def r7: Nat := pick3 (x => x + 1) (x => x * 2) (x => 0) (slow 1) 10

def r8: List (List Nat) := [1, 2, 3].map (x => pos8 x (slow x) 3 4 5 6 7 (slow (x + 1)))

def r9: List Nat := ([1, 2].map (x => (y: Nat) => pos8 y x y x y x y (slow x))).map (f => (f 10).length + (f 3).sum)

def r10 (n: Nat): List Nat := [n, slow n].map (x => withProof (slow x) byComputing x (z => z + n))

theorem t1: r1 = [3, 2, 3, 4, 5, 6, 7, 8] := byComputing
theorem t2: r2 = [1, 2, 3, 12, 5, 18, 7, 8] := byComputing
theorem t3: r3 = [3, 2, 3, 4, 5, 6, 7, 8, 27] := byComputing
theorem t4: r4 7 = 43 := byComputing
theorem t5: r5 = [3, 2, 3, 4, 5, 6, 7, 24] := byComputing
theorem t6: r6 = 11 := byComputing
theorem t7: r7 = 0 := byComputing
theorem t8: r8 = [[1, 3, 3, 4, 5, 6, 7, 6], [2, 6, 3, 4, 5, 6, 7, 9], [3, 9, 3, 4, 5, 6, 7, 12]] := byComputing
theorem t10: r10 2 = [64, 188] := byComputing
theorem s1 ∀ (n m: Nat): pos8 (slow n) 2 3 4 5 m 7 8 = [slow n, 2, 3, 4, 5, m, 7, 8] := byComputing
theorem s2 ∀ (n m: Nat): pos9 (slow n) 2 3 4 5 m 7 8 (slow m) = [slow n, 2, 3, 4, 5, m, 7, 8, slow m] := byComputing
theorem s3 ∀ (xs: List Nat) (n: Nat):
    [n, slow n].map (x => pos8 x n 1 1 1 1 1 (slow x))
      = [pos8 n n 1 1 1 1 1 (slow n), pos8 (slow n) n 1 1 1 1 1 (slow (slow n))] :=
  byComputing

def main(): {IO} () :=
  IO.print "${r1}"
  IO.print "${r2}"
  IO.print "${r3}"
  IO.print "${r4 7}"
  IO.print "${r5}"
  IO.print "${r6} ${r7}"
  IO.print "${r8}"
  IO.print "${r9}"
  IO.print "${r10 2}"

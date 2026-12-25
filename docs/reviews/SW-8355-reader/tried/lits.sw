-- `cases` in a branch under a membership in a written list.
import Std (Bool, Char, List, Nat, Set, Text)
def v (c: Char): Nat := if c ∈ ['a', 'e', 'i', 'o', 'u', 'y', 'w', 'h', 'k', 'l', 'm', 'n'] then 1 else 0
theorem vLe ∀ (c: Char): v c ≤ 1 :=
  if c ∈ ['a', 'e', 'i', 'o', 'u', 'y', 'w', 'h', 'k', 'l', 'm', 'n'] then cases else cases
def d (n: Nat): Nat := if n ∈ [1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] then n else 0
theorem dLe ∀ (n: Nat): d n ≤ n := if n ∈ [1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] then cases else cases
theorem dLt ∀ (n: Nat): d n < 40 :=
  if n ∈ [1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] then (cases then arithmetic) else cases
theorem dLtC ∀ (n: Nat): d n < 40 := cases then arithmetic
def w (t: Text): Nat := if t ∈ ["ann", "bob", "cat", "dog", "eel", "fox"] then 1 else 0
theorem wLe ∀ (t: Text): w t ≤ 1 := if t ∈ ["ann", "bob", "cat", "dog", "eel", "fox"] then cases else cases
def ws (t: Text): Nat := if t ∈ ["ann", "bob", "cat"].toSet then 1 else 0
theorem wsLe ∀ (t: Text): ws t ≤ 1 := if t ∈ ["ann", "bob", "cat"].toSet then cases else cases
theorem three ∀ (n: Nat) (s: Set Nat): (if n ∈ s then 1 else 0) + (if n + 1 ∈ s then 1 else 0) ≤ 2 :=
  if n ∈ s then (if n + 1 ∈ s then cases else cases) else cases

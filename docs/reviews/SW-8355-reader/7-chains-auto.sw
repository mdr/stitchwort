-- Finding 7. A chain of `&&` or `||` whose parts ask `auto` for a proof, no brackets:
-- the check grows about 4.6 times for each pair, was about 2.3.
import Std (Bool, Nat, Set)

def small (n: Nat) [auto h: n ≤ 5]: Nat := n

def chain2 (n: Nat) (s: Set Nat) (h: n ≤ 5): Bool := n + 0 ∈ s && small n < 6 && n + 1 ∈ s && small n < 7

def either2 (n: Nat) (s: Set Nat) (h: n ≤ 5): Bool := n + 0 ∈ s || small n < 0 || n + 1 ∈ s || small n < 1

def chain3 (n: Nat) (s: Set Nat) (h: n ≤ 5): Bool :=
  n + 0 ∈ s && small n < 6 && n + 1 ∈ s && small n < 7 && n + 2 ∈ s && small n < 8

def either3 (n: Nat) (s: Set Nat) (h: n ≤ 5): Bool :=
  n + 0 ∈ s || small n < 0 || n + 1 ∈ s || small n < 1 || n + 2 ∈ s || small n < 2

def chain4 (n: Nat) (s: Set Nat) (h: n ≤ 5): Bool :=
  n + 0 ∈ s && small n < 6 && n + 1 ∈ s && small n < 7 && n + 2 ∈ s && small n < 8 && n + 3 ∈ s && small n < 9

def either4 (n: Nat) (s: Set Nat) (h: n ≤ 5): Bool :=
  n + 0 ∈ s || small n < 0 || n + 1 ∈ s || small n < 1 || n + 2 ∈ s || small n < 2 || n + 3 ∈ s || small n < 3

def chain5 (n: Nat) (s: Set Nat) (h: n ≤ 5): Bool :=
  n + 0 ∈ s
    && small n < 6
    && n + 1 ∈ s
    && small n < 7
    && n + 2 ∈ s
    && small n < 8
    && n + 3 ∈ s
    && small n < 9
    && n + 4 ∈ s
    && small n < 10

def either5 (n: Nat) (s: Set Nat) (h: n ≤ 5): Bool :=
  n + 0 ∈ s
    || small n < 0
    || n + 1 ∈ s
    || small n < 1
    || n + 2 ∈ s
    || small n < 2
    || n + 3 ∈ s
    || small n < 3
    || n + 4 ∈ s
    || small n < 4

def chain6 (n: Nat) (s: Set Nat) (h: n ≤ 5): Bool :=
  n + 0 ∈ s
    && small n < 6
    && n + 1 ∈ s
    && small n < 7
    && n + 2 ∈ s
    && small n < 8
    && n + 3 ∈ s
    && small n < 9
    && n + 4 ∈ s
    && small n < 10
    && n + 5 ∈ s
    && small n < 11

def either6 (n: Nat) (s: Set Nat) (h: n ≤ 5): Bool :=
  n + 0 ∈ s
    || small n < 0
    || n + 1 ∈ s
    || small n < 1
    || n + 2 ∈ s
    || small n < 2
    || n + 3 ∈ s
    || small n < 3
    || n + 4 ∈ s
    || small n < 4
    || n + 5 ∈ s
    || small n < 5

-- `auto` arguments under a membership: what succeeded without the fact must still, and find the same.
import Std (Bool, Eq, Fin, List, Map, Nat, NonEmptyList, Option, Set, Text, auto)
def at (xs: List Nat) (i: Nat): Nat := if i ∈ 0 ..< xs.length then xs.getLt i else 0
def atAnd (xs: List Nat) (i: Nat): Bool := i ∈ 0 ..< xs.length && xs.getLt i == 3
def atOr (xs: List Nat) (i: Nat): Bool := i ∉ 0 ..< xs.length || xs.getLt i == 3
def atIn (xs: List Nat) (s: Set Nat) (i: Nat) (h: i < xs.length): Nat := if i ∈ s then xs.getLt i else 0
def atInAnd (xs: List Nat) (s: Set Nat) (i: Nat) (h: i < xs.length): Bool := i ∈ s && xs.getLt i == 3
def atInAnd2 (xs: List Nat) (s: Set Nat) (i: Nat): Bool := i ∈ s && i < xs.length && xs.getLt i == 3
def atInAnd3 (xs: List Nat) (s: Set Nat) (i: Nat): Bool := i < xs.length && i ∈ s && xs.getLt i == 3
def atInAnd4 (xs: List Nat) (s: Set Nat) (i: Nat): Bool := (i < xs.length && i ∈ s) && xs.getLt i == 3
def atMany (xs: List Nat) (s: Set Nat) (i: Nat): Bool :=
  i < xs.length
    && i ∈ s
    && i + 1 ∈ s
    && i + 2 ∈ s
    && i + 3 ∈ s
    && i + 4 ∈ s
    && i + 5 ∈ s
    && i + 6 ∈ s
    && i + 7 ∈ s
    && i + 8 ∈ s
    && xs.getLt i == 3
def atRight (xs: List Nat) (s: Set Nat) (i: Nat): Bool :=
  i < xs.length
    && (i ∈ s
      && (i + 1 ∈ s && (i + 2 ∈ s && (i + 3 ∈ s && (i + 4 ∈ s && (i + 5 ∈ s && (i + 6 ∈ s && xs.getLt i == 3)))))))
def nest (xs: List Nat) (s: Set Nat) (i: Nat): Nat :=
  if i < xs.length then
    (if i ∈ s then (if i + 1 ∈ s then (if i + 2 ∈ s then (if i + 3 ∈ s then xs.getLt i else 1) else 2) else 3) else 4)
  else 5
def divs (n: Nat) (s: Set Nat): Nat := if n ∉ s && n != 0 then 5 % n else 0
def divs2 (n: Nat) (s: Set Nat): Nat := if n != 0 && n ∉ s then 5 % n else 0
def pickE (n: Nat) (s: Set Nat) [auto ok: n ∈ s ∨ n = 0]: Nat := n
def usePick (n: Nat) (s: Set Nat) (h: n = 0): Nat := if n ∈ s then pickE n s else pickE n s
def usePick2 (n: Nat) (s: Set Nat) (h: n = 0): Bool := n ∈ s && pickE n s == 3
type Held (s: List Nat) = { value: Nat, ok: value ∈ s }
def held (n m: Nat) (s: List Nat) [auto ok: n ∈ s]: Held s := { value = n, ok }
def heldBy (n m: Nat) (s: List Nat) (h: n ∈ s): Option (Held s) := if n ∈ s then Some (held n m s) else None
theorem heldSame ∀ (n m: Nat) (s: List Nat) (h: n ∈ s): heldBy n m s = Some { value = n, ok = h } := cases
def someOf [n: Nat] (s: Set Nat) [auto ok: n ∈ s]: Nat := n
def rowN [n: Nat] [auto ok: n ∈ 0 ..< 9]: Nat := n
def two (n m: Nat) (s: Set Nat) [auto a: n ∈ s] [auto b: m ∈ s]: Nat := n + m
def twoIf (n m: Nat) (s: Set Nat): Nat := if n ∈ s && m ∈ s then two n m s else 0
def twoIf2 (n m: Nat) (s: Set Nat): Nat := if n ∉ s || m ∉ s then 0 else two n m s
def twoGuard (n m: Nat) (s: Set Nat): Nat := match n, m with
  | a, b if a ∉ s => 0
  | a, b if b ∉ s => 0
  | a, b => two a b s
def sub (n: Nat) (s t: Set Nat) (h: ∀ (x: Nat) => x ∈ s → x ∈ t): Nat := if n ∈ s then someOf (n := n) t else 0
def getIt (n: Nat) (m: Map Nat Text): Text := if n ∈ m then m.getMem n else ""
def firstOf (n: Nat) (xs: List Nat): Nat := if n ∈ xs then xs.headOr 0 else 0
def nonE (n: Nat) (xs: List Nat) [auto ok: xs ≠ []]: Nat := n
def viaMem (n: Nat) (xs: List Nat): Nat := if n ∈ xs then nonE n xs else 0
def allOf (xs: List Nat) (s: Set Nat): List Nat :=
  xs.map (x => if x ∈ s && x ∉ 3 ..< 5 && x < 10 then (if x + 1 ∈ s then 20 % (x + 1) else x) else 0)
theorem ar ∀ (n m: Nat) (s: Set Nat) (h: n < m): (if n ∈ s then n else 0) < m := cases then arithmetic
theorem ar2 ∀ (n m: Nat) (s: Set Nat) (h: n < m): (if n ∈ s then n else 0) < m := arithmetic
theorem ar3 ∀ (n m: Nat) (h: n < m): (if n ∈ 2 ..< m then n else 0) < m := cases then arithmetic
theorem ar4 ∀ (n m: Nat) (h: n < m): (if n ∈ 2 ..< m then n else 0) < m := arithmetic

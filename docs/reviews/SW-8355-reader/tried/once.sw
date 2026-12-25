import Std (Bool, Decidable, byDecision, Eq, List, Nat, Set)
def once [a: Type] (t: Bool) (yes: t = True → a) (no: ¬(t = True) → a): a := Decidable.elim (Bool.decTrue t) yes no
def f (n: Nat) (s: Set Nat): Nat := once (s.contains n) (h => 1) (h => 2)
def g (n: Nat) (s: Set Nat): Nat :=
  once (s.contains n) (h => (n + 1)) (h => (once (s.contains (n + 1)) (h => 5) (h => 6)))
def loop (fuel n: Nat) (s: Set Nat): Nat := match fuel with
  | 0 => n
  | Succ k => once (s.contains n) (h => (loop k (n + 1) s)) (h => n)
def keep (xs: List Nat) (s: Set Nat): List Nat := match xs with
  | [] => []
  | [x, ..rest] => once (s.contains x) (h => (keep rest s)) (h => [x, ..keep rest s])
def down (n: Nat) (s: Set Nat): Nat
    decreasing n
:=
  once (s.contains n) (h => (if h2: n ≠ 0 then down (n - 1) s else 0)) (h => n)
def marks (xs: List Nat) (s: Set Nat): List Nat := xs.map (x => once (s.contains x) (h => (x + 0)) (h => (0 + x)))
theorem c1 ∀ (n: Nat) (s: Set Nat): f n s ≤ 2 := cases
theorem c2 ∀ (n: Nat) (s: Set Nat): g n s ≤ n + 6 := cases then arithmetic
theorem c3 ∀ (n: Nat) (s: Set Nat) (h: n ∈ s): f n s = 1 := rewrite h
theorem c4 ∀ (n: Nat) (s: Set Nat) (h: s.contains n = False): f n s = 2 := rewrite h
theorem c5 ∀ (n: Nat) (s: Set Nat) (h: f n s = 1): n ∈ s := cases
theorem c6 ∀ (n: Nat) (s: Set Nat): f n s ≤ 2 := if n ∈ s then cases else cases
theorem c7 ∀ (n: Nat) (s: Set Nat): f n s ≤ 2 := match n ∈ s with
  | True => byComputing
  | False => byComputing
theorem c8 ∀ (n: Nat) (s: Set Nat) (h: f n s = 7): (if n ∈ s then 1 else 2) = 7 := rewrite h
theorem c9 ∀ (n: Nat) (s: Set Nat) (h: (if n ∈ s then 1 else 2) = 7): f n s = 7 := rewrite h
theorem c10 ∀ (n: Nat) (s: Set Nat) (h: f n s = 7): (if s.contains n then 1 else 2) = 7 := rewrite h
theorem c11 ∀ (n: Nat) (s: Set Nat) (h: (if k: n ∈ s then 1 else 2) = 7): f n s = 7 := rewrite h
theorem c12 ∀ (n: Nat) (s: Set Nat): f n s = Decidable.elim (Bool.decTrue (s.contains n)) (_ => 1) (_ => 2) :=
  byComputing
theorem m1 ∀ (xs: List Nat) (s: Set Nat): marks xs s = xs.map (x => x) := calc marks xs s
  _ = xs.map (x => once (s.contains x) (h => x) (h => (0 + x))) := byComputing
  _ = xs.map (x => once (s.contains x) (h => x) (h => x)) := rewrite Nat.zeroAdd
  _ = xs.map (x => x) := List.mapCong (x => cases)
theorem m2 ∀ (n m: Nat) (s: Set Nat):
    (once (s.contains n) (h => (n + m)) (h => 0)) = (once (s.contains n) (h => (m + n)) (h => 0)) :=
  rewrite Nat.addComm n m
theorem m3 ∀ (n m: Nat) (s: Set Nat)
    (e: n = m):
    (once (s.contains n) (h => n) (h => 0)) = (once (s.contains n) (h => m) (h => 0)) :=
  rewrite e
theorem m4 ∀ (n m: Nat) (s: Set Nat) (e: n = m): f n s = f m s := rewrite e
theorem i1 ∀ (xs: List Nat) (s: Set Nat): (keep xs s).length ≤ xs.length := match induct (keep xs s) with
  | eq1 => byComputing
  | eq2 x rest ih => cases then arithmetic
theorem i2 ∀ (xs: List Nat) (s: Set Nat): (keep xs s).length ≤ xs.length := match xs with
  | [] => byComputing
  | [x, ..rest] =>
    let ih := i2 rest s
    cases then arithmetic
theorem i3 ∀ (k n: Nat) (s: Set Nat): n ≤ loop k n s := match k with
  | 0 => arithmetic
  | Succ j =>
    let ih := i3 j (n + 1) s
    cases then arithmetic
theorem i4 ∀ (n: Nat) (s: Set Nat): down n s ≤ n := match induct (down n s) with | eq1 n s ih => cases then arithmetic
theorem u1 ∀ (n: Nat) (s: Set Nat): f n s = f n s + 0 := byComputing
theorem d1: f 1 [1].toSet = 1 := byDecision

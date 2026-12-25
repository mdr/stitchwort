-- One use of the fact in each way, unnamed; named.sh makes the named twin.
import Std (Bag, BiMap, Bool, Eq, Exists, Iff, Int, List, Map, Nat, NonEmptyList, Option, Set, Text, auto)
def f (n: Nat) (s: List Nat): Nat := if n ∈ s then 1 else 2
def fS (n: Nat) (s: Set Nat): Nat := if n ∈ s then 1 else 2
def r (n: Nat): Nat := if n ∈ 3 ..< 9 then 1 else 2
theorem lemL ∀ (n: Nat) (s: List Nat) (h: n ∈ s): f n s = 1 := rewrite (List.memContains n s).forward h
theorem lemS ∀ (n: Nat) (s: Set Nat) (h: n ∈ s): fS n s = 1 := rewrite h
theorem lemR ∀ (n: Nat) (h: 3 ≤ n < 9): r n = 1 := cases
theorem hyp1 ∀ (n: Nat) (s: List Nat) (k: f n s = 5): 1 = 2 := if h: n ∈ s then cases else cases
theorem hyp2 ∀ (n: Nat) (s: Set Nat) (k: fS n s = 5): 1 = 2 := if h: n ∈ s then cases else cases
theorem hyp3 ∀ (n: Nat) (k: r n = 5): 1 = 2 := if h: n ∈ 3 ..< 9 then cases else cases
theorem prem1 ∀ (n: Nat) (s: Set Nat) (o: 1 = 2): fS n s + 1 = 2 ∨ 1 = 2 :=
  if h: n ∈ s then Inl (rewrite lemS) else Inr o
theorem prem2 ∀ (n: Nat) (o: 1 = 2): r n + 1 = 2 ∨ 1 = 2 := if h: n ∈ 3 ..< 9 then Inl (rewrite lemR) else Inr o
theorem contra1 ∀ (n: Nat) (s: List Nat) (no: n ∉ s): 1 = 2 ∨ 3 = 3 := if h: n ∈ s then Inl cases else Inr byComputing
theorem contra2 ∀ (n: Nat) (s: Set Nat) (no: n ∉ s): 1 = 2 ∨ 3 = 3 := if h: n ∈ s then Inl cases else Inr byComputing
theorem contra3 ∀ (n: Nat) (no: n ∉ 3 ..< 9): 1 = 2 ∨ 3 = 3 := if h: n ∈ 3 ..< 9 then Inl cases else Inr byComputing
theorem contra4 ∀ (n: Nat) (no: 9 ≤ n): 1 = 2 ∨ 3 = 3 := if h: n ∈ 3 ..< 9 then Inl cases else Inr byComputing
theorem contra5 ∀ (n: Nat) (no: 9 ≤ n): 1 = 2 ∨ 3 = 3 := if h: n ∈ 3 ..< 9 then Inl arithmetic else Inr byComputing
theorem goalM ∀ (n: Nat) (s: Set Nat): n ∈ s ∨ n ∉ s := if h: n ∈ s then byFacts else byFacts
theorem goalL ∀ (n: Nat) (s: List Nat): n ∈ s ∨ n ∉ s := if h: n ∈ s then byFacts else byFacts
theorem goalR ∀ (n: Nat): n ∈ 3 ..< 9 ∨ n ∉ 3 ..< 9 := if h: n ∈ 3 ..< 9 then byFacts else byFacts
theorem goalC ∀ (n: Nat) (s: List Nat): s.contains n ∨ ¬(s.contains n) := if h: n ∈ s then byFacts else byFacts
theorem goalCS ∀ (n: Nat) (s: Set Nat): s.contains n ∨ ¬(s.contains n) := if h: n ∈ s then byFacts else byFacts
theorem iffL ∀ (n: Nat) (s: List Nat): s.contains n ↔ n ∈ s := if h: n ∈ s then byFacts else byFacts
theorem notM ∀ (n: Nat) (s: Set Nat): n ∈ s ∨ n ∉ s := if h: n ∉ s then byFacts else byFacts
theorem notL ∀ (n: Nat) (s: List Nat): n ∈ s ∨ n ∉ s := if h: n ∉ s then byFacts else byFacts
theorem notR ∀ (n: Nat): n ∈ 3 ..< 9 ∨ n ∉ 3 ..< 9 := if h: n ∉ 3 ..< 9 then byFacts else byFacts
theorem notHyp ∀ (n: Nat) (s: Set Nat) (k: fS n s = 5): 1 = 2 := if h: n ∉ s then cases else cases
theorem notHypL ∀ (n: Nat) (s: List Nat) (k: f n s = 5): 1 = 2 := if h: n ∉ s then cases else cases
theorem impl ∀ (n: Nat) (s t: Set Nat) (sub: n ∈ s → n ∈ t): n ∉ s ∨ n ∈ t := if h: n ∈ s then byFacts else byFacts
theorem implL ∀ (n: Nat) (s t: List Nat) (sub: ∀ (x ∈ s) => x ∈ t): n ∉ s ∨ n ∈ t :=
  if h: n ∈ s then byFacts else byFacts
theorem listed ∀ (n: Nat) (s: List Nat): n ∈ [n, ..s] := if h: n ∈ s then byFacts else byFacts
theorem app ∀ (n: Nat) (s t: List Nat): n ∈ s → n ∈ s ++ t := k =>
  if h: n ∈ t then byFacts [List.memAppendRight] else byFacts [List.memAppendLeft]
theorem ne ∀ (n m: Nat) (s: Set Nat) (o: m ∈ s): n ≠ m ∨ n ∈ s := if h: n ∈ s then byFacts else Inl (same => cases)
theorem cong ∀ (n m: Nat) (s: Set Nat) (e: n = m): n ∉ s ∨ m ∈ s :=
  if h: n ∈ s then (rewrite e at _ then byFacts) else byFacts
theorem mapB ∀ (n: Nat) (m: Map Nat Text) (h: m.get n = None): 1 = 2 ∨ 3 = 3 :=
  if h: n ∈ m then Inl cases else Inr byComputing
theorem bag ∀ (n: Nat) (m: Bag Nat): n ∈ m ∨ n ∉ m := if h: n ∈ m then byFacts else byFacts
theorem bim ∀ (n: Nat) (m: BiMap Nat Text): n ∈ m ∨ n ∉ m := if h: n ∈ m then byFacts else byFacts
theorem nel ∀ (n: Nat) (m: NonEmptyList Nat): n ∈ m ∨ n ∉ m := if h: n ∈ m then byFacts else byFacts
theorem intR ∀ (n: Int): n ∈ -3 ..< 9 ∨ n ∉ -3 ..< 9 := if h: n ∈ -3 ..< 9 then byFacts else byFacts
theorem intB ∀ (n: Int) (h: n < -3): 1 = 2 ∨ 3 = 3 := if h: n ∈ -3 ..< 9 then Inl arithmetic else Inr byComputing
theorem intC ∀ (n: Int) (h: n < -3): 1 = 2 ∨ 3 = 3 := if h: n ∈ -3 ..< 9 then Inl cases else Inr byComputing

-- Proofs about a list that split on the membership, unnamed.
import Std (Bool, Eq, List, Nat, NonEmptyList, auto)
def f (n: Nat) (s: List Nat): Nat := if n ∈ s then 1 else 2
def fr (n: Nat) (s: List Nat): Nat := if s.contains n then 1 else 2
def ins (n: Nat) (s: List Nat): List Nat := if n ∈ s then s else [n, ..s]
theorem elseCases ∀ (n: Nat) (s: List Nat) (h: f n s = 1): n ∈ s := if n ∈ s then byFacts else cases
theorem thenCases ∀ (n: Nat) (s: List Nat) (h: f n s = 2): n ∉ s := if n ∈ s then cases else byFacts
theorem elseCasesB ∀ (n: Nat) (s: List Nat) (h: fr n s = 1): n ∈ s := if n ∈ s then byFacts else cases
theorem thenCasesB ∀ (n: Nat) (s: List Nat) (h: fr n s = 2): n ∉ s := if n ∈ s then cases else byFacts
theorem insLen ∀ (n: Nat) (s: List Nat): s.length ≤ (ins n s).length := if n ∈ s then cases else cases
theorem insLenA ∀ (n: Nat) (s: List Nat): s.length ≤ (ins n s).length := if n ∈ s then arithmetic else arithmetic
theorem insMem ∀ (n: Nat) (s: List Nat): n ∈ ins n s := if n ∈ s then cases else cases
theorem insMemF ∀ (n: Nat) (s: List Nat): n ∈ ins n s := if n ∈ s then (cases then byFacts) else (cases then byFacts)
theorem insMemC ∀ (n: Nat) (s: List Nat): n ∈ ins n s := cases
theorem insMemM ∀ (n: Nat) (s: List Nat): n ∈ ins n s := match n with
  | k if n ∈ s => byFacts
  | _ => byComputing
theorem one ∀ (n: Nat) (s: List Nat) (there: f n s = 1): f n s + 1 = 2 := if n ∈ s then cases else cases
theorem oneMore ∀ (n: Nat) (s: List Nat): f n s + 1 ≤ 3 := if n ∈ s then cases else cases
theorem hypC ∀ (n: Nat) (s: List Nat) (h: s.contains n): f n s = 1 := if n ∈ s then cases else cases
theorem hypD ∀ (n: Nat) (s: List Nat) (h: s.contains n): fr n s = 1 := if n ∈ s then cases else cases
theorem toMem ∀ (n: Nat) (s: List Nat) (h: s.contains n): n ∈ s := if n ∈ s then byFacts else cases
theorem toMemN ∀ (n: Nat) (s: List Nat) (h: s.contains n = False): n ∉ s := if n ∈ s then cases else byFacts
theorem ofMem ∀ (n: Nat) (s: List Nat) (h: n ∈ s): s.contains n := if n ∈ s then byFacts else cases
theorem ofMem2 ∀ (n: Nat) (s: List Nat) (h: n ∈ s): s.contains n := if n ∈ s then byComputing else cases
theorem rwBy ∀ (n: Nat) (s: List Nat): fr n s ≤ 2 := if n ∈ s then (rewrite (byFacts: s.contains n = True)) else cases
theorem both ∀ (n: Nat) (s: List Nat): f n s = fr n s := if n ∈ s then cases else cases
theorem bothN ∀ (n: Nat) (s: NonEmptyList Nat) (h: (if n ∈ s then 1 else 2) = 1): n ∈ s :=
  if n ∈ s then byFacts else cases
theorem two ∀ (n m: Nat) (s: List Nat) (h: f n s = 1) (k: f m s = 1): n ∈ s ∧ m ∈ s :=
  if n ∈ s then (if m ∈ s then byFacts else cases) else cases
theorem andC ∀ (n m: Nat) (s: List Nat) (h: f n s = 1) (k: f m s = 1): n ∈ s ∧ m ∈ s :=
  if n ∈ s && m ∈ s then byFacts else cases
theorem named ∀ (n: Nat) (s: List Nat) (h: f n s = 1): n ∈ s := if k: n ∈ s then k else cases
theorem byMatch ∀ (n: Nat) (s: List Nat) (h: f n s = 1): n ∈ s := match n ∈ s with
  | True => byFacts
  | False => cases

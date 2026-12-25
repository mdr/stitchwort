import Std (Bag, BiMap, Bool, Eq, Int, List, Map, Nat, NonEmptyList, Set, Text)

def fM (n: Nat) (s: Map Nat Text): Nat := if n ∈ s then 1 else 2
def gM (n: Nat) (s: Map Nat Text): Nat := if n ∉ s then 1 else 2
def bM (n: Nat) (s: Map Nat Text): Bool := n ∈ s && n <= 5
def oM (n: Nat) (s: Map Nat Text): Bool := n ∈ s || n <= 5
def wM (n: Nat) (s: Map Nat Text): Nat := match n with
  | 0 => 0
  | k if n ∈ s => 1
  | _ => 2
theorem casesIfM ∀ (n: Nat) (s: Map Nat Text): fM n s ≤ 2 := if n ∈ s then cases else cases
theorem casesIfNM ∀ (n: Nat) (s: Map Nat Text): fM n s ≤ 2 := if n ∉ s then cases else cases
theorem casesOnlyM ∀ (n: Nat) (s: Map Nat Text): fM n s ≤ 2 := cases
theorem casesGM ∀ (n: Nat) (s: Map Nat Text): gM n s ≤ 2 := cases
theorem casesNeM ∀ (n: Nat) (s: Map Nat Text): fM n s ≠ gM n s := cases
theorem arithM ∀ (n: Nat) (s: Map Nat Text): fM n s ≤ 2 := arithmetic
theorem arithSumM ∀ (n: Nat) (s: Map Nat Text): fM n s + gM n s = 3 := arithmetic
theorem casesSumM ∀ (n: Nat) (s: Map Nat Text): fM n s + gM n s = 3 := cases
theorem fromEqM ∀ (n: Nat) (s: Map Nat Text) (h: fM n s = 1): n ∈ s := cases
theorem fromEqNM ∀ (n: Nat) (s: Map Nat Text) (h: fM n s = 2): n ∉ s := cases
theorem fromEqIfM ∀ (n: Nat) (s: Map Nat Text) (h: fM n s = 1): n ∈ s := if n ∈ s then byFacts else cases
theorem fromGM ∀ (n: Nat) (s: Map Nat Text) (h: gM n s = 1): n ∉ s := cases
theorem withHM ∀ (n: Nat) (s: Map Nat Text) (h: n ∈ s): fM n s = 1 := cases
theorem withHNM ∀ (n: Nat) (s: Map Nat Text) (h: n ∉ s): fM n s = 2 := cases
theorem withHGM ∀ (n: Nat) (s: Map Nat Text) (h: n ∈ s): gM n s = 2 := cases
theorem withRM ∀ (n: Nat) (s: Map Nat Text) (h: n ∈ s): fM n s = 1 := rewrite h
theorem withRNM ∀ (n: Nat) (s: Map Nat Text) (h: n ∉ s): fM n s = 2 := rewrite h
theorem withRGM ∀ (n: Nat) (s: Map Nat Text) (h: n ∈ s): gM n s = 2 := rewrite h
theorem withBM ∀ (n: Nat) (s: Map Nat Text) (h: s.contains n = True): fM n s = 1 := rewrite h
theorem withBFM ∀ (n: Nat) (s: Map Nat Text) (h: s.contains n = False): fM n s = 2 := rewrite h
theorem withBGM ∀ (n: Nat) (s: Map Nat Text) (h: s.contains n = False): gM n s = 1 := rewrite h
theorem withBCM ∀ (n: Nat) (s: Map Nat Text) (h: s.contains n = False): fM n s = 2 := cases
theorem matchBM ∀ (n: Nat) (s: Map Nat Text): fM n s ≤ 2 := match s.contains n with
  | True => byComputing
  | False => byComputing
theorem matchEM ∀ (n: Nat) (s: Map Nat Text): fM n s ≤ 2 := match e: s.contains n with
  | True => byComputing
  | False => byComputing
theorem matchMM ∀ (n: Nat) (s: Map Nat Text): fM n s ≤ 2 := match n ∈ s with
  | True => byComputing
  | False => byComputing
theorem matchMeM ∀ (n: Nat) (s: Map Nat Text): fM n s ≤ 2 := match e: n ∈ s with
  | True => byComputing
  | False => byComputing
theorem matchMgM ∀ (n: Nat) (s: Map Nat Text): gM n s ≤ 2 := match n ∈ s with
  | True => byComputing
  | False => byComputing
theorem matchNgM ∀ (n: Nat) (s: Map Nat Text): gM n s ≤ 2 := match n ∉ s with
  | True => byComputing
  | False => byComputing
theorem eqCompM ∀ (n: Nat) (s: Map Nat Text): fM n s = (if s.contains n then 1 else 2) := byComputing
theorem eqCompHM ∀ (n: Nat) (s: Map Nat Text): fM n s = (if h: n ∈ s then 1 else 2) := byComputing
theorem eqElimM ∀ (n: Nat) (s: Map Nat Text): fM n s = Bool.ifThenElse (s.contains n) 1 2 := byComputing
theorem eqMatchM ∀ (n: Nat) (s: Map Nat Text):
    fM n s
      = (match s.contains n with
        | True => 1
        | False => 2) :=
  byComputing
theorem eqMatchMM ∀ (n: Nat) (s: Map Nat Text):
    fM n s
      = (match n ∈ s with
        | True => 1
        | False => 2) :=
  byComputing
theorem eqGM ∀ (n: Nat) (s: Map Nat Text): gM n s = (if n ∈ s then 2 else 1) := cases
theorem eqGcM ∀ (n: Nat) (s: Map Nat Text): gM n s = (if n ∈ s then 2 else 1) := byComputing
theorem bLeftM ∀ (n: Nat) (s: Map Nat Text) (h: bM n s): n ∈ s := h.left
theorem bLeftRM ∀ (n: Nat) (s: Map Nat Text) (h: bM n s): n ∈ s := h.left.read
theorem bFactsM ∀ (n: Nat) (s: Map Nat Text) (h: bM n s): n ∈ s := byFacts
theorem bCasesM ∀ (n: Nat) (s: Map Nat Text) (h: bM n s): n ∈ s := cases
theorem bArithM ∀ (n: Nat) (s: Map Nat Text) (h: bM n s): n ≤ 5 := arithmetic
theorem bMakeM ∀ (n: Nat) (s: Map Nat Text) (h: n ∈ s) (k: n ≤ 5): bM n s := Both h k
theorem bMakeCM ∀ (n: Nat) (s: Map Nat Text) (h: n ∈ s) (k: n ≤ 5): bM n s := cases
theorem oCasesM ∀ (n: Nat) (s: Map Nat Text) (h: oM n s) (k: 5 < n): n ∈ s := cases
theorem oFactsM ∀ (n: Nat) (s: Map Nat Text) (h: n ∈ s): oM n s := byFacts
theorem congTM ∀ (n: Nat) (s: Map Nat Text) (h: s.contains n = True): fM n s = 1 := Eq.cong (t => if t then 1 else 2) h
theorem calcM ∀ (n: Nat) (s: Map Nat Text) (h: s.contains n = True): fM n s = 1 := calc fM n s
  _ = (if s.contains n then 1 else 2) := byComputing
  _ = (if True then 1 else 2) := rewrite h
  _ = 1 := byComputing
theorem mulM ∀ (n k: Nat) (s: Map Nat Text): (if n ∈ s then k else 2 * k) = k * (if n ∈ s then 1 else 2) :=
  cases then algebra
theorem wCasesM ∀ (n: Nat) (s: Map Nat Text): wM n s ≤ 2 := cases
theorem wCasesNM ∀ (n: Nat) (s: Map Nat Text): wM n s ≤ 2 := cases n
theorem wMatchM ∀ (n: Nat) (s: Map Nat Text): wM n s ≤ 2 := match n with
  | 0 => byComputing
  | Succ k => cases
theorem wArithM ∀ (n: Nat) (s: Map Nat Text): wM n s ≤ 2 := arithmetic
theorem unfM ∀ (n: Nat) (s: Map Nat Text) (h: n ∈ s): fM n s = 1 := rewrite fM, h
theorem hAtM ∀ (n: Nat) (s: Map Nat Text) (h: n ∈ s) (k: fM n s = 2): Void := rewrite h at k then cases
theorem hAtBM ∀ (n: Nat) (s: Map Nat Text) (h: s.contains n = True) (k: fM n s = 2): Void := rewrite h at k then cases
theorem lhsIfM ∀ (n: Nat) (s: Map Nat Text) (h: (if s.contains n then 1 else 2) = 7): fM n s = 7 := rewrite h
theorem lhsIfEM ∀ (n: Nat) (s: Map Nat Text) (h: (if s.contains n then 1 else 2) = 7): fM n s = 7 := h
theorem lhsBackM ∀ (n: Nat) (s: Map Nat Text) (h: fM n s = 7): (if s.contains n then 1 else 2) = 7 := rewrite h
theorem lhsBackFM ∀ (n: Nat) (s: Map Nat Text) (h: fM n s = 7): (if s.contains n then 1 else 2) = 7 := byFacts
theorem symBM ∀ (n: Nat) (s: Map Nat Text) (h: bM n s = False): (s.contains n && n <= 5) = False := byFacts
theorem symBrM ∀ (n: Nat) (s: Map Nat Text) (h: bM n s = False): (s.contains n && n <= 5) = False := rewrite h

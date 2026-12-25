import Std (Bag, BiMap, Bool, Eq, Int, List, Map, Nat, NonEmptyList, Set, Text)

def fL (n: Nat) (s: List Nat): Nat := if n ∈ s then 1 else 2
def gL (n: Nat) (s: List Nat): Nat := if n ∉ s then 1 else 2
def bL (n: Nat) (s: List Nat): Bool := n ∈ s && n <= 5
def oL (n: Nat) (s: List Nat): Bool := n ∈ s || n <= 5
def wL (n: Nat) (s: List Nat): Nat := match n with
  | 0 => 0
  | k if n ∈ s => 1
  | _ => 2
theorem casesIfL ∀ (n: Nat) (s: List Nat): fL n s ≤ 2 := if n ∈ s then cases else cases
theorem casesIfNL ∀ (n: Nat) (s: List Nat): fL n s ≤ 2 := if n ∉ s then cases else cases
theorem casesOnlyL ∀ (n: Nat) (s: List Nat): fL n s ≤ 2 := cases
theorem casesGL ∀ (n: Nat) (s: List Nat): gL n s ≤ 2 := cases
theorem casesNeL ∀ (n: Nat) (s: List Nat): fL n s ≠ gL n s := cases
theorem arithL ∀ (n: Nat) (s: List Nat): fL n s ≤ 2 := arithmetic
theorem arithSumL ∀ (n: Nat) (s: List Nat): fL n s + gL n s = 3 := arithmetic
theorem casesSumL ∀ (n: Nat) (s: List Nat): fL n s + gL n s = 3 := cases
theorem fromEqL ∀ (n: Nat) (s: List Nat) (h: fL n s = 1): n ∈ s := cases
theorem fromEqNL ∀ (n: Nat) (s: List Nat) (h: fL n s = 2): n ∉ s := cases
theorem fromEqIfL ∀ (n: Nat) (s: List Nat) (h: fL n s = 1): n ∈ s := if n ∈ s then byFacts else cases
theorem fromGL ∀ (n: Nat) (s: List Nat) (h: gL n s = 1): n ∉ s := cases
theorem withHL ∀ (n: Nat) (s: List Nat) (h: n ∈ s): fL n s = 1 := cases
theorem withHNL ∀ (n: Nat) (s: List Nat) (h: n ∉ s): fL n s = 2 := cases
theorem withHGL ∀ (n: Nat) (s: List Nat) (h: n ∈ s): gL n s = 2 := cases
theorem withRL ∀ (n: Nat) (s: List Nat) (h: n ∈ s): fL n s = 1 := rewrite h
theorem withRNL ∀ (n: Nat) (s: List Nat) (h: n ∉ s): fL n s = 2 := rewrite h
theorem withRGL ∀ (n: Nat) (s: List Nat) (h: n ∈ s): gL n s = 2 := rewrite h
theorem withBL ∀ (n: Nat) (s: List Nat) (h: s.contains n = True): fL n s = 1 := rewrite h
theorem withBFL ∀ (n: Nat) (s: List Nat) (h: s.contains n = False): fL n s = 2 := rewrite h
theorem withBGL ∀ (n: Nat) (s: List Nat) (h: s.contains n = False): gL n s = 1 := rewrite h
theorem withBCL ∀ (n: Nat) (s: List Nat) (h: s.contains n = False): fL n s = 2 := cases
theorem matchBL ∀ (n: Nat) (s: List Nat): fL n s ≤ 2 := match s.contains n with
  | True => byComputing
  | False => byComputing
theorem matchEL ∀ (n: Nat) (s: List Nat): fL n s ≤ 2 := match e: s.contains n with
  | True => byComputing
  | False => byComputing
theorem matchML ∀ (n: Nat) (s: List Nat): fL n s ≤ 2 := match n ∈ s with
  | True => byComputing
  | False => byComputing
theorem matchMeL ∀ (n: Nat) (s: List Nat): fL n s ≤ 2 := match e: n ∈ s with
  | True => byComputing
  | False => byComputing
theorem matchMgL ∀ (n: Nat) (s: List Nat): gL n s ≤ 2 := match n ∈ s with
  | True => byComputing
  | False => byComputing
theorem matchNgL ∀ (n: Nat) (s: List Nat): gL n s ≤ 2 := match n ∉ s with
  | True => byComputing
  | False => byComputing
theorem eqCompL ∀ (n: Nat) (s: List Nat): fL n s = (if s.contains n then 1 else 2) := byComputing
theorem eqCompHL ∀ (n: Nat) (s: List Nat): fL n s = (if h: n ∈ s then 1 else 2) := byComputing
theorem eqElimL ∀ (n: Nat) (s: List Nat): fL n s = Bool.ifThenElse (s.contains n) 1 2 := byComputing
theorem eqMatchL ∀ (n: Nat) (s: List Nat):
    fL n s
      = (match s.contains n with
        | True => 1
        | False => 2) :=
  byComputing
theorem eqMatchML ∀ (n: Nat) (s: List Nat):
    fL n s
      = (match n ∈ s with
        | True => 1
        | False => 2) :=
  byComputing
theorem eqGL ∀ (n: Nat) (s: List Nat): gL n s = (if n ∈ s then 2 else 1) := cases
theorem eqGcL ∀ (n: Nat) (s: List Nat): gL n s = (if n ∈ s then 2 else 1) := byComputing
theorem bLeftL ∀ (n: Nat) (s: List Nat) (h: bL n s): n ∈ s := h.left
theorem bLeftRL ∀ (n: Nat) (s: List Nat) (h: bL n s): n ∈ s := h.left.read
theorem bFactsL ∀ (n: Nat) (s: List Nat) (h: bL n s): n ∈ s := byFacts
theorem bCasesL ∀ (n: Nat) (s: List Nat) (h: bL n s): n ∈ s := cases
theorem bArithL ∀ (n: Nat) (s: List Nat) (h: bL n s): n ≤ 5 := arithmetic
theorem bMakeL ∀ (n: Nat) (s: List Nat) (h: n ∈ s) (k: n ≤ 5): bL n s := Both h k
theorem bMakeCL ∀ (n: Nat) (s: List Nat) (h: n ∈ s) (k: n ≤ 5): bL n s := cases
theorem oCasesL ∀ (n: Nat) (s: List Nat) (h: oL n s) (k: 5 < n): n ∈ s := cases
theorem oFactsL ∀ (n: Nat) (s: List Nat) (h: n ∈ s): oL n s := byFacts
theorem congTL ∀ (n: Nat) (s: List Nat) (h: s.contains n = True): fL n s = 1 := Eq.cong (t => if t then 1 else 2) h
theorem calcL ∀ (n: Nat) (s: List Nat) (h: s.contains n = True): fL n s = 1 := calc fL n s
  _ = (if s.contains n then 1 else 2) := byComputing
  _ = (if True then 1 else 2) := rewrite h
  _ = 1 := byComputing
theorem mulL ∀ (n k: Nat) (s: List Nat): (if n ∈ s then k else 2 * k) = k * (if n ∈ s then 1 else 2) :=
  cases then algebra
theorem wCasesL ∀ (n: Nat) (s: List Nat): wL n s ≤ 2 := cases
theorem wCasesNL ∀ (n: Nat) (s: List Nat): wL n s ≤ 2 := cases n
theorem wMatchL ∀ (n: Nat) (s: List Nat): wL n s ≤ 2 := match n with
  | 0 => byComputing
  | Succ k => cases
theorem wArithL ∀ (n: Nat) (s: List Nat): wL n s ≤ 2 := arithmetic
theorem unfL ∀ (n: Nat) (s: List Nat) (h: n ∈ s): fL n s = 1 := rewrite fL, h
theorem hAtL ∀ (n: Nat) (s: List Nat) (h: n ∈ s) (k: fL n s = 2): Void := rewrite h at k then cases
theorem hAtBL ∀ (n: Nat) (s: List Nat) (h: s.contains n = True) (k: fL n s = 2): Void := rewrite h at k then cases
theorem lhsIfL ∀ (n: Nat) (s: List Nat) (h: (if s.contains n then 1 else 2) = 7): fL n s = 7 := rewrite h
theorem lhsIfEL ∀ (n: Nat) (s: List Nat) (h: (if s.contains n then 1 else 2) = 7): fL n s = 7 := h
theorem lhsBackL ∀ (n: Nat) (s: List Nat) (h: fL n s = 7): (if s.contains n then 1 else 2) = 7 := rewrite h
theorem lhsBackFL ∀ (n: Nat) (s: List Nat) (h: fL n s = 7): (if s.contains n then 1 else 2) = 7 := byFacts
theorem symBL ∀ (n: Nat) (s: List Nat) (h: bL n s = False): (s.contains n && n <= 5) = False := byFacts
theorem symBrL ∀ (n: Nat) (s: List Nat) (h: bL n s = False): (s.contains n && n <= 5) = False := rewrite h

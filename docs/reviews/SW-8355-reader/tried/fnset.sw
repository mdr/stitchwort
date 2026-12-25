import Std (Bag, BiMap, Bool, Eq, Int, List, Map, Nat, NonEmptyList, Set, Text)

def fS (n: Nat) (s: Set Nat): Nat := if n ∈ s then 1 else 2
def gS (n: Nat) (s: Set Nat): Nat := if n ∉ s then 1 else 2
def bS (n: Nat) (s: Set Nat): Bool := n ∈ s && n <= 5
def oS (n: Nat) (s: Set Nat): Bool := n ∈ s || n <= 5
def wS (n: Nat) (s: Set Nat): Nat := match n with
  | 0 => 0
  | k if n ∈ s => 1
  | _ => 2
theorem casesIfS ∀ (n: Nat) (s: Set Nat): fS n s ≤ 2 := if n ∈ s then cases else cases
theorem casesIfNS ∀ (n: Nat) (s: Set Nat): fS n s ≤ 2 := if n ∉ s then cases else cases
theorem casesOnlyS ∀ (n: Nat) (s: Set Nat): fS n s ≤ 2 := cases
theorem casesGS ∀ (n: Nat) (s: Set Nat): gS n s ≤ 2 := cases
theorem casesNeS ∀ (n: Nat) (s: Set Nat): fS n s ≠ gS n s := cases
theorem arithS ∀ (n: Nat) (s: Set Nat): fS n s ≤ 2 := arithmetic
theorem arithSumS ∀ (n: Nat) (s: Set Nat): fS n s + gS n s = 3 := arithmetic
theorem casesSumS ∀ (n: Nat) (s: Set Nat): fS n s + gS n s = 3 := cases
theorem fromEqS ∀ (n: Nat) (s: Set Nat) (h: fS n s = 1): n ∈ s := cases
theorem fromEqNS ∀ (n: Nat) (s: Set Nat) (h: fS n s = 2): n ∉ s := cases
theorem fromEqIfS ∀ (n: Nat) (s: Set Nat) (h: fS n s = 1): n ∈ s := if n ∈ s then byFacts else cases
theorem fromGS ∀ (n: Nat) (s: Set Nat) (h: gS n s = 1): n ∉ s := cases
theorem withHS ∀ (n: Nat) (s: Set Nat) (h: n ∈ s): fS n s = 1 := cases
theorem withHNS ∀ (n: Nat) (s: Set Nat) (h: n ∉ s): fS n s = 2 := cases
theorem withHGS ∀ (n: Nat) (s: Set Nat) (h: n ∈ s): gS n s = 2 := cases
theorem withRS ∀ (n: Nat) (s: Set Nat) (h: n ∈ s): fS n s = 1 := rewrite h
theorem withRNS ∀ (n: Nat) (s: Set Nat) (h: n ∉ s): fS n s = 2 := rewrite h
theorem withRGS ∀ (n: Nat) (s: Set Nat) (h: n ∈ s): gS n s = 2 := rewrite h
theorem withBS ∀ (n: Nat) (s: Set Nat) (h: s.contains n = True): fS n s = 1 := rewrite h
theorem withBFS ∀ (n: Nat) (s: Set Nat) (h: s.contains n = False): fS n s = 2 := rewrite h
theorem withBGS ∀ (n: Nat) (s: Set Nat) (h: s.contains n = False): gS n s = 1 := rewrite h
theorem withBCS ∀ (n: Nat) (s: Set Nat) (h: s.contains n = False): fS n s = 2 := cases
theorem matchBS ∀ (n: Nat) (s: Set Nat): fS n s ≤ 2 := match s.contains n with
  | True => byComputing
  | False => byComputing
theorem matchES ∀ (n: Nat) (s: Set Nat): fS n s ≤ 2 := match e: s.contains n with
  | True => byComputing
  | False => byComputing
theorem matchMS ∀ (n: Nat) (s: Set Nat): fS n s ≤ 2 := match n ∈ s with
  | True => byComputing
  | False => byComputing
theorem matchMeS ∀ (n: Nat) (s: Set Nat): fS n s ≤ 2 := match e: n ∈ s with
  | True => byComputing
  | False => byComputing
theorem matchMgS ∀ (n: Nat) (s: Set Nat): gS n s ≤ 2 := match n ∈ s with
  | True => byComputing
  | False => byComputing
theorem matchNgS ∀ (n: Nat) (s: Set Nat): gS n s ≤ 2 := match n ∉ s with
  | True => byComputing
  | False => byComputing
theorem eqCompS ∀ (n: Nat) (s: Set Nat): fS n s = (if s.contains n then 1 else 2) := byComputing
theorem eqCompHS ∀ (n: Nat) (s: Set Nat): fS n s = (if h: n ∈ s then 1 else 2) := byComputing
theorem eqElimS ∀ (n: Nat) (s: Set Nat): fS n s = Bool.ifThenElse (s.contains n) 1 2 := byComputing
theorem eqMatchS ∀ (n: Nat) (s: Set Nat):
    fS n s
      = (match s.contains n with
        | True => 1
        | False => 2) :=
  byComputing
theorem eqMatchMS ∀ (n: Nat) (s: Set Nat):
    fS n s
      = (match n ∈ s with
        | True => 1
        | False => 2) :=
  byComputing
theorem eqGS ∀ (n: Nat) (s: Set Nat): gS n s = (if n ∈ s then 2 else 1) := cases
theorem eqGcS ∀ (n: Nat) (s: Set Nat): gS n s = (if n ∈ s then 2 else 1) := byComputing
theorem bLeftS ∀ (n: Nat) (s: Set Nat) (h: bS n s): n ∈ s := h.left
theorem bLeftRS ∀ (n: Nat) (s: Set Nat) (h: bS n s): n ∈ s := h.left.read
theorem bFactsS ∀ (n: Nat) (s: Set Nat) (h: bS n s): n ∈ s := byFacts
theorem bCasesS ∀ (n: Nat) (s: Set Nat) (h: bS n s): n ∈ s := cases
theorem bArithS ∀ (n: Nat) (s: Set Nat) (h: bS n s): n ≤ 5 := arithmetic
theorem bMakeS ∀ (n: Nat) (s: Set Nat) (h: n ∈ s) (k: n ≤ 5): bS n s := Both h k
theorem bMakeCS ∀ (n: Nat) (s: Set Nat) (h: n ∈ s) (k: n ≤ 5): bS n s := cases
theorem oCasesS ∀ (n: Nat) (s: Set Nat) (h: oS n s) (k: 5 < n): n ∈ s := cases
theorem oFactsS ∀ (n: Nat) (s: Set Nat) (h: n ∈ s): oS n s := byFacts
theorem congTS ∀ (n: Nat) (s: Set Nat) (h: s.contains n = True): fS n s = 1 := Eq.cong (t => if t then 1 else 2) h
theorem calcS ∀ (n: Nat) (s: Set Nat) (h: s.contains n = True): fS n s = 1 := calc fS n s
  _ = (if s.contains n then 1 else 2) := byComputing
  _ = (if True then 1 else 2) := rewrite h
  _ = 1 := byComputing
theorem mulS ∀ (n k: Nat) (s: Set Nat): (if n ∈ s then k else 2 * k) = k * (if n ∈ s then 1 else 2) :=
  cases then algebra
theorem wCasesS ∀ (n: Nat) (s: Set Nat): wS n s ≤ 2 := cases
theorem wCasesNS ∀ (n: Nat) (s: Set Nat): wS n s ≤ 2 := cases n
theorem wMatchS ∀ (n: Nat) (s: Set Nat): wS n s ≤ 2 := match n with
  | 0 => byComputing
  | Succ k => cases
theorem wArithS ∀ (n: Nat) (s: Set Nat): wS n s ≤ 2 := arithmetic
theorem unfS ∀ (n: Nat) (s: Set Nat) (h: n ∈ s): fS n s = 1 := rewrite fS, h
theorem hAtS ∀ (n: Nat) (s: Set Nat) (h: n ∈ s) (k: fS n s = 2): Void := rewrite h at k then cases
theorem hAtBS ∀ (n: Nat) (s: Set Nat) (h: s.contains n = True) (k: fS n s = 2): Void := rewrite h at k then cases
theorem lhsIfS ∀ (n: Nat) (s: Set Nat) (h: (if s.contains n then 1 else 2) = 7): fS n s = 7 := rewrite h
theorem lhsIfES ∀ (n: Nat) (s: Set Nat) (h: (if s.contains n then 1 else 2) = 7): fS n s = 7 := h
theorem lhsBackS ∀ (n: Nat) (s: Set Nat) (h: fS n s = 7): (if s.contains n then 1 else 2) = 7 := rewrite h
theorem lhsBackFS ∀ (n: Nat) (s: Set Nat) (h: fS n s = 7): (if s.contains n then 1 else 2) = 7 := byFacts
theorem symBS ∀ (n: Nat) (s: Set Nat) (h: bS n s = False): (s.contains n && n <= 5) = False := byFacts
theorem symBrS ∀ (n: Nat) (s: Set Nat) (h: bS n s = False): (s.contains n && n <= 5) = False := rewrite h

import Std (Bag, BiMap, Bool, Eq, Int, List, Map, Nat, NonEmptyList, Set, Text)

def fN (n: Nat) (s: NonEmptyList Nat): Nat := if n ∈ s then 1 else 2
def gN (n: Nat) (s: NonEmptyList Nat): Nat := if n ∉ s then 1 else 2
def bN (n: Nat) (s: NonEmptyList Nat): Bool := n ∈ s && n <= 5
def oN (n: Nat) (s: NonEmptyList Nat): Bool := n ∈ s || n <= 5
def wN (n: Nat) (s: NonEmptyList Nat): Nat := match n with
  | 0 => 0
  | k if n ∈ s => 1
  | _ => 2
theorem casesIfN ∀ (n: Nat) (s: NonEmptyList Nat): fN n s ≤ 2 := if n ∈ s then cases else cases
theorem casesIfNN ∀ (n: Nat) (s: NonEmptyList Nat): fN n s ≤ 2 := if n ∉ s then cases else cases
theorem casesOnlyN ∀ (n: Nat) (s: NonEmptyList Nat): fN n s ≤ 2 := cases
theorem casesGN ∀ (n: Nat) (s: NonEmptyList Nat): gN n s ≤ 2 := cases
theorem casesNeN ∀ (n: Nat) (s: NonEmptyList Nat): fN n s ≠ gN n s := cases
theorem arithN ∀ (n: Nat) (s: NonEmptyList Nat): fN n s ≤ 2 := arithmetic
theorem arithSumN ∀ (n: Nat) (s: NonEmptyList Nat): fN n s + gN n s = 3 := arithmetic
theorem casesSumN ∀ (n: Nat) (s: NonEmptyList Nat): fN n s + gN n s = 3 := cases
theorem fromEqN ∀ (n: Nat) (s: NonEmptyList Nat) (h: fN n s = 1): n ∈ s := cases
theorem fromEqNN ∀ (n: Nat) (s: NonEmptyList Nat) (h: fN n s = 2): n ∉ s := cases
theorem fromEqIfN ∀ (n: Nat) (s: NonEmptyList Nat) (h: fN n s = 1): n ∈ s := if n ∈ s then byFacts else cases
theorem fromGN ∀ (n: Nat) (s: NonEmptyList Nat) (h: gN n s = 1): n ∉ s := cases
theorem withHN ∀ (n: Nat) (s: NonEmptyList Nat) (h: n ∈ s): fN n s = 1 := cases
theorem withHNN ∀ (n: Nat) (s: NonEmptyList Nat) (h: n ∉ s): fN n s = 2 := cases
theorem withHGN ∀ (n: Nat) (s: NonEmptyList Nat) (h: n ∈ s): gN n s = 2 := cases
theorem withRN ∀ (n: Nat) (s: NonEmptyList Nat) (h: n ∈ s): fN n s = 1 := rewrite h
theorem withRNN ∀ (n: Nat) (s: NonEmptyList Nat) (h: n ∉ s): fN n s = 2 := rewrite h
theorem withRGN ∀ (n: Nat) (s: NonEmptyList Nat) (h: n ∈ s): gN n s = 2 := rewrite h
theorem withBN ∀ (n: Nat) (s: NonEmptyList Nat) (h: s.toList.contains n = True): fN n s = 1 := rewrite h
theorem withBFN ∀ (n: Nat) (s: NonEmptyList Nat) (h: s.toList.contains n = False): fN n s = 2 := rewrite h
theorem withBGN ∀ (n: Nat) (s: NonEmptyList Nat) (h: s.toList.contains n = False): gN n s = 1 := rewrite h
theorem withBCN ∀ (n: Nat) (s: NonEmptyList Nat) (h: s.toList.contains n = False): fN n s = 2 := cases
theorem matchBN ∀ (n: Nat) (s: NonEmptyList Nat): fN n s ≤ 2 := match s.toList.contains n with
  | True => byComputing
  | False => byComputing
theorem matchEN ∀ (n: Nat) (s: NonEmptyList Nat): fN n s ≤ 2 := match e: s.toList.contains n with
  | True => byComputing
  | False => byComputing
theorem matchMN ∀ (n: Nat) (s: NonEmptyList Nat): fN n s ≤ 2 := match n ∈ s with
  | True => byComputing
  | False => byComputing
theorem matchMeN ∀ (n: Nat) (s: NonEmptyList Nat): fN n s ≤ 2 := match e: n ∈ s with
  | True => byComputing
  | False => byComputing
theorem matchMgN ∀ (n: Nat) (s: NonEmptyList Nat): gN n s ≤ 2 := match n ∈ s with
  | True => byComputing
  | False => byComputing
theorem matchNgN ∀ (n: Nat) (s: NonEmptyList Nat): gN n s ≤ 2 := match n ∉ s with
  | True => byComputing
  | False => byComputing
theorem eqCompN ∀ (n: Nat) (s: NonEmptyList Nat): fN n s = (if s.toList.contains n then 1 else 2) := byComputing
theorem eqCompHN ∀ (n: Nat) (s: NonEmptyList Nat): fN n s = (if h: n ∈ s then 1 else 2) := byComputing
theorem eqElimN ∀ (n: Nat) (s: NonEmptyList Nat): fN n s = Bool.ifThenElse (s.toList.contains n) 1 2 := byComputing
theorem eqMatchN ∀ (n: Nat) (s: NonEmptyList Nat):
    fN n s
      = (match s.toList.contains n with
        | True => 1
        | False => 2) :=
  byComputing
theorem eqMatchMN ∀ (n: Nat) (s: NonEmptyList Nat):
    fN n s
      = (match n ∈ s with
        | True => 1
        | False => 2) :=
  byComputing
theorem eqGN ∀ (n: Nat) (s: NonEmptyList Nat): gN n s = (if n ∈ s then 2 else 1) := cases
theorem eqGcN ∀ (n: Nat) (s: NonEmptyList Nat): gN n s = (if n ∈ s then 2 else 1) := byComputing
theorem bLeftN ∀ (n: Nat) (s: NonEmptyList Nat) (h: bN n s): n ∈ s := h.left
theorem bLeftRN ∀ (n: Nat) (s: NonEmptyList Nat) (h: bN n s): n ∈ s := h.left.read
theorem bFactsN ∀ (n: Nat) (s: NonEmptyList Nat) (h: bN n s): n ∈ s := byFacts
theorem bCasesN ∀ (n: Nat) (s: NonEmptyList Nat) (h: bN n s): n ∈ s := cases
theorem bArithN ∀ (n: Nat) (s: NonEmptyList Nat) (h: bN n s): n ≤ 5 := arithmetic
theorem bMakeN ∀ (n: Nat) (s: NonEmptyList Nat) (h: n ∈ s) (k: n ≤ 5): bN n s := Both h k
theorem bMakeCN ∀ (n: Nat) (s: NonEmptyList Nat) (h: n ∈ s) (k: n ≤ 5): bN n s := cases
theorem oCasesN ∀ (n: Nat) (s: NonEmptyList Nat) (h: oN n s) (k: 5 < n): n ∈ s := cases
theorem oFactsN ∀ (n: Nat) (s: NonEmptyList Nat) (h: n ∈ s): oN n s := byFacts
theorem congTN ∀ (n: Nat) (s: NonEmptyList Nat) (h: s.toList.contains n = True): fN n s = 1 :=
  Eq.cong (t => if t then 1 else 2) h
theorem calcN ∀ (n: Nat) (s: NonEmptyList Nat) (h: s.toList.contains n = True): fN n s = 1 := calc fN n s
  _ = (if s.toList.contains n then 1 else 2) := byComputing
  _ = (if True then 1 else 2) := rewrite h
  _ = 1 := byComputing
theorem mulN ∀ (n k: Nat) (s: NonEmptyList Nat): (if n ∈ s then k else 2 * k) = k * (if n ∈ s then 1 else 2) :=
  cases then algebra
theorem wCasesN ∀ (n: Nat) (s: NonEmptyList Nat): wN n s ≤ 2 := cases
theorem wCasesNN ∀ (n: Nat) (s: NonEmptyList Nat): wN n s ≤ 2 := cases n
theorem wMatchN ∀ (n: Nat) (s: NonEmptyList Nat): wN n s ≤ 2 := match n with
  | 0 => byComputing
  | Succ k => cases
theorem wArithN ∀ (n: Nat) (s: NonEmptyList Nat): wN n s ≤ 2 := arithmetic
theorem unfN ∀ (n: Nat) (s: NonEmptyList Nat) (h: n ∈ s): fN n s = 1 := rewrite fN, h
theorem hAtN ∀ (n: Nat) (s: NonEmptyList Nat) (h: n ∈ s) (k: fN n s = 2): Void := rewrite h at k then cases
theorem hAtBN ∀ (n: Nat) (s: NonEmptyList Nat) (h: s.toList.contains n = True) (k: fN n s = 2): Void :=
  rewrite h at k then cases
theorem lhsIfN ∀ (n: Nat) (s: NonEmptyList Nat) (h: (if s.toList.contains n then 1 else 2) = 7): fN n s = 7 := rewrite h
theorem lhsIfEN ∀ (n: Nat) (s: NonEmptyList Nat) (h: (if s.toList.contains n then 1 else 2) = 7): fN n s = 7 := h
theorem lhsBackN ∀ (n: Nat) (s: NonEmptyList Nat) (h: fN n s = 7): (if s.toList.contains n then 1 else 2) = 7 :=
  rewrite h
theorem lhsBackFN ∀ (n: Nat) (s: NonEmptyList Nat) (h: fN n s = 7): (if s.toList.contains n then 1 else 2) = 7 :=
  byFacts
theorem symBN ∀ (n: Nat) (s: NonEmptyList Nat) (h: bN n s = False): (s.toList.contains n && n <= 5) = False := byFacts
theorem symBrN ∀ (n: Nat) (s: NonEmptyList Nat) (h: bN n s = False): (s.toList.contains n && n <= 5) = False :=
  rewrite h

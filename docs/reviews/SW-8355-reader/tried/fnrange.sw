import Std (Bag, BiMap, Bool, Eq, Int, List, Map, Nat, NonEmptyList, Set, Text)

def fR (n s: Nat): Nat := if n ∈ 3 ..< s then 1 else 2
def gR (n s: Nat): Nat := if n ∉ 3 ..< s then 1 else 2
def bR (n s: Nat): Bool := n ∈ 3 ..< s && n <= 5
def oR (n s: Nat): Bool := n ∈ 3 ..< s || n <= 5
def wR (n s: Nat): Nat := match n with
  | 0 => 0
  | k if n ∈ 3 ..< s => 1
  | _ => 2
theorem casesIfR ∀ (n s: Nat): fR n s ≤ 2 := if n ∈ 3 ..< s then cases else cases
theorem casesIfNR ∀ (n s: Nat): fR n s ≤ 2 := if n ∉ 3 ..< s then cases else cases
theorem casesOnlyR ∀ (n s: Nat): fR n s ≤ 2 := cases
theorem casesGR ∀ (n s: Nat): gR n s ≤ 2 := cases
theorem casesNeR ∀ (n s: Nat): fR n s ≠ gR n s := cases
theorem arithR ∀ (n s: Nat): fR n s ≤ 2 := arithmetic
theorem arithSumR ∀ (n s: Nat): fR n s + gR n s = 3 := arithmetic
theorem casesSumR ∀ (n s: Nat): fR n s + gR n s = 3 := cases
theorem fromEqR ∀ (n s: Nat) (h: fR n s = 1): n ∈ 3 ..< s := cases
theorem fromEqNR ∀ (n s: Nat) (h: fR n s = 2): n ∉ 3 ..< s := cases
theorem fromEqIfR ∀ (n s: Nat) (h: fR n s = 1): n ∈ 3 ..< s := if n ∈ 3 ..< s then byFacts else cases
theorem fromGR ∀ (n s: Nat) (h: gR n s = 1): n ∉ 3 ..< s := cases
theorem withHR ∀ (n s: Nat) (h: n ∈ 3 ..< s): fR n s = 1 := cases
theorem withHNR ∀ (n s: Nat) (h: n ∉ 3 ..< s): fR n s = 2 := cases
theorem withHGR ∀ (n s: Nat) (h: n ∈ 3 ..< s): gR n s = 2 := cases
theorem withRR ∀ (n s: Nat) (h: n ∈ 3 ..< s): fR n s = 1 := rewrite h
theorem withRNR ∀ (n s: Nat) (h: n ∉ 3 ..< s): fR n s = 2 := rewrite h
theorem withRGR ∀ (n s: Nat) (h: n ∈ 3 ..< s): gR n s = 2 := rewrite h
theorem withBR ∀ (n s: Nat) (h: List.inRange n 3 s = True): fR n s = 1 := rewrite h
theorem withBFR ∀ (n s: Nat) (h: List.inRange n 3 s = False): fR n s = 2 := rewrite h
theorem withBGR ∀ (n s: Nat) (h: List.inRange n 3 s = False): gR n s = 1 := rewrite h
theorem withBCR ∀ (n s: Nat) (h: List.inRange n 3 s = False): fR n s = 2 := cases
theorem matchBR ∀ (n s: Nat): fR n s ≤ 2 := match List.inRange n 3 s with
  | True => byComputing
  | False => byComputing
theorem matchER ∀ (n s: Nat): fR n s ≤ 2 := match e: List.inRange n 3 s with
  | True => byComputing
  | False => byComputing
theorem matchMR ∀ (n s: Nat): fR n s ≤ 2 := match n ∈ 3 ..< s with
  | True => byComputing
  | False => byComputing
theorem matchMeR ∀ (n s: Nat): fR n s ≤ 2 := match e: n ∈ 3 ..< s with
  | True => byComputing
  | False => byComputing
theorem matchMgR ∀ (n s: Nat): gR n s ≤ 2 := match n ∈ 3 ..< s with
  | True => byComputing
  | False => byComputing
theorem matchNgR ∀ (n s: Nat): gR n s ≤ 2 := match n ∉ 3 ..< s with
  | True => byComputing
  | False => byComputing
theorem eqCompR ∀ (n s: Nat): fR n s = (if List.inRange n 3 s then 1 else 2) := byComputing
theorem eqCompHR ∀ (n s: Nat): fR n s = (if h: n ∈ 3 ..< s then 1 else 2) := byComputing
theorem eqElimR ∀ (n s: Nat): fR n s = Bool.ifThenElse (List.inRange n 3 s) 1 2 := byComputing
theorem eqMatchR ∀ (n s: Nat):
    fR n s
      = (match List.inRange n 3 s with
        | True => 1
        | False => 2) :=
  byComputing
theorem eqMatchMR ∀ (n s: Nat):
    fR n s
      = (match n ∈ 3 ..< s with
        | True => 1
        | False => 2) :=
  byComputing
theorem eqGR ∀ (n s: Nat): gR n s = (if n ∈ 3 ..< s then 2 else 1) := cases
theorem eqGcR ∀ (n s: Nat): gR n s = (if n ∈ 3 ..< s then 2 else 1) := byComputing
theorem bLeftR ∀ (n s: Nat) (h: bR n s): n ∈ 3 ..< s := h.left
theorem bLeftRR ∀ (n s: Nat) (h: bR n s): n ∈ 3 ..< s := h.left.read
theorem bFactsR ∀ (n s: Nat) (h: bR n s): n ∈ 3 ..< s := byFacts
theorem bCasesR ∀ (n s: Nat) (h: bR n s): n ∈ 3 ..< s := cases
theorem bArithR ∀ (n s: Nat) (h: bR n s): n ≤ 5 := arithmetic
theorem bMakeR ∀ (n s: Nat) (h: n ∈ 3 ..< s) (k: n ≤ 5): bR n s := Both h k
theorem bMakeCR ∀ (n s: Nat) (h: n ∈ 3 ..< s) (k: n ≤ 5): bR n s := cases
theorem oCasesR ∀ (n s: Nat) (h: oR n s) (k: 5 < n): n ∈ 3 ..< s := cases
theorem oFactsR ∀ (n s: Nat) (h: n ∈ 3 ..< s): oR n s := byFacts
theorem congTR ∀ (n s: Nat) (h: List.inRange n 3 s = True): fR n s = 1 := Eq.cong (t => if t then 1 else 2) h
theorem calcR ∀ (n s: Nat) (h: List.inRange n 3 s = True): fR n s = 1 := calc fR n s
  _ = (if List.inRange n 3 s then 1 else 2) := byComputing
  _ = (if True then 1 else 2) := rewrite h
  _ = 1 := byComputing
theorem mulR ∀ (n k s: Nat): (if n ∈ 3 ..< s then k else 2 * k) = k * (if n ∈ 3 ..< s then 1 else 2) :=
  cases then algebra
theorem wCasesR ∀ (n s: Nat): wR n s ≤ 2 := cases
theorem wCasesNR ∀ (n s: Nat): wR n s ≤ 2 := cases n
theorem wMatchR ∀ (n s: Nat): wR n s ≤ 2 := match n with
  | 0 => byComputing
  | Succ k => cases
theorem wArithR ∀ (n s: Nat): wR n s ≤ 2 := arithmetic
theorem unfR ∀ (n s: Nat) (h: n ∈ 3 ..< s): fR n s = 1 := rewrite fR, h
theorem hAtR ∀ (n s: Nat) (h: n ∈ 3 ..< s) (k: fR n s = 2): Void := rewrite h at k then cases
theorem hAtBR ∀ (n s: Nat) (h: List.inRange n 3 s = True) (k: fR n s = 2): Void := rewrite h at k then cases
theorem lhsIfR ∀ (n s: Nat) (h: (if List.inRange n 3 s then 1 else 2) = 7): fR n s = 7 := rewrite h
theorem lhsIfER ∀ (n s: Nat) (h: (if List.inRange n 3 s then 1 else 2) = 7): fR n s = 7 := h
theorem lhsBackR ∀ (n s: Nat) (h: fR n s = 7): (if List.inRange n 3 s then 1 else 2) = 7 := rewrite h
theorem lhsBackFR ∀ (n s: Nat) (h: fR n s = 7): (if List.inRange n 3 s then 1 else 2) = 7 := byFacts
theorem symBR ∀ (n s: Nat) (h: bR n s = False): (List.inRange n 3 s && n <= 5) = False := byFacts
theorem symBrR ∀ (n s: Nat) (h: bR n s = False): (List.inRange n 3 s && n <= 5) = False := rewrite h

-- Proofs whose own `if` or guard is a membership: the fact they had was the test's equation.
import Std (Bag, Bool, Eq, Iff, Int, List, Map, Nat, NonEmptyList, Set, Text)

theorem setTrue ∀ (n: Nat) (s: Set Nat) (use: s.contains n = True → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ s then use (byFacts) else no
theorem setFalse ∀ (n: Nat) (s: Set Nat) (use: s.contains n = False → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ s then no else use (byFacts)
theorem setNotFalse ∀ (n: Nat) (s: Set Nat) (use: s.contains n = False → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∉ s then use (byFacts) else no
theorem setNotTrue ∀ (n: Nat) (s: Set Nat) (use: s.contains n = True → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∉ s then no else use (byFacts)
theorem setNotBool ∀ (n: Nat) (s: Set Nat) (use: (!s.contains n) = True → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∉ s then use (byFacts) else no
theorem listTrue ∀ (n: Nat) (s: List Nat) (use: s.contains n = True → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ s then use (byFacts) else no
theorem listFalse ∀ (n: Nat) (s: List Nat) (use: s.contains n = False → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ s then no else use (byFacts)
theorem listNotFalse ∀ (n: Nat) (s: List Nat) (use: s.contains n = False → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∉ s then use (byFacts) else no
theorem listNotTrue ∀ (n: Nat) (s: List Nat) (use: s.contains n = True → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∉ s then no else use (byFacts)
theorem rangeTrue ∀ (n: Nat) (use: List.inRange n 3 9 = True → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ 3 ..< 9 then use (byFacts) else no
theorem rangeFalse ∀ (n: Nat) (use: List.inRange n 3 9 = False → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ 3 ..< 9 then no else use (byFacts)
theorem rangeNotFalse ∀ (n: Nat) (use: List.inRange n 3 9 = False → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∉ 3 ..< 9 then use (byFacts) else no
theorem rangeAnd ∀ (n: Nat) (use: 3 ≤ n → 1 = 2) (no: 1 = 2): 1 = 2 := if n ∈ 3 ..< 9 then use (byFacts) else no
theorem rangeHi ∀ (n: Nat) (use: n < 9 → 1 = 2) (no: 1 = 2): 1 = 2 := if n ∈ 3 ..< 9 then use (byFacts) else no
theorem rangeAuto ∀ (n: Nat) (use: 3 ≤ n → 1 = 2) (no: 1 = 2): 1 = 2 := if n ∈ 3 ..< 9 then use (auto) else no
theorem rangeAnyLo ∀ (n a b: Nat) (use: a ≤ n → 1 = 2) (no: 1 = 2): 1 = 2 := if n ∈ a ..< b then use (auto) else no
theorem rangeAnyArith ∀ (n a b: Nat) (use: a ≤ n → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ a ..< b then use (arithmetic) else no
theorem intLo ∀ (n: Int) (use: 3 ≤ n → 1 = 2) (no: 1 = 2): 1 = 2 := if n ∈ 3 ..< 9 then use (arithmetic) else no
theorem intOut ∀ (n: Int) (use: n < 3 ∨ 9 ≤ n → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ 3 ..< 9 then no else use (arithmetic)
theorem intAny ∀ (n a b: Int) (use: a ≤ n → 1 = 2) (no: 1 = 2): 1 = 2 := if n ∈ a ..< b then use (arithmetic) else no
theorem intAnyOut ∀ (n a b: Int) (use: n < a ∨ b ≤ n → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ a ..< b then no else use (arithmetic)
theorem mapTrue ∀ (n: Nat) (s: Map Nat Text) (use: s.contains n = True → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ s then use (byFacts) else no
theorem nonEmpty ∀ (n: Nat) (s: NonEmptyList Nat) (use: n ∈ s.toList → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ s then use (byFacts) else no

def size (n: Nat) (s: Set Nat): Nat := if n ∈ s then 1 else 2
def sizeL (n: Nat) (s: List Nat): Nat := if n ∈ s then 1 else 2
def sizeR (n: Nat): Nat := if n ∈ 3 ..< 9 then 1 else 2
def sizeN (n: Nat) (s: Set Nat): Nat := if n ∉ s then 1 else 2
def sizeNL (n: Nat) (s: List Nat): Nat := if n ∉ s then 1 else 2

theorem gSet ∀ (n: Nat) (s: Set Nat): size n s ≤ 2 := if n ∈ s then byComputing else byComputing
theorem gList ∀ (n: Nat) (s: List Nat): sizeL n s ≤ 2 := if n ∈ s then byComputing else byComputing
theorem gSetR ∀ (n: Nat) (s: Set Nat): size n s ≤ 2 :=
  if n ∈ s then (rewrite (byFacts: s.contains n = True)) else (rewrite (byFacts: s.contains n = False))
theorem gGuard ∀ (n: Nat) (s: Set Nat): size n s ≤ 2 := match n with
  | k if n ∈ s => byComputing
  | _ => byComputing
theorem gGuardK ∀ (n: Nat) (s: Set Nat): size n s ≤ 2 := match n with
  | k if k ∈ s => byComputing
  | _ => byComputing
theorem gGuardL ∀ (n: Nat) (s: List Nat): sizeL n s ≤ 2 := match n with
  | k if k ∈ s => byComputing
  | _ => byComputing
theorem gGuardR ∀ (n: Nat): sizeR n ≤ 2 := match n with
  | k if k ∈ 3 ..< 9 => byComputing
  | _ => byComputing
theorem gGuardN ∀ (n: Nat) (s: Set Nat): sizeN n s ≤ 2 := match n with
  | k if k ∉ s => byComputing
  | _ => byComputing
theorem gGuardNL ∀ (n: Nat) (s: List Nat): sizeNL n s ≤ 2 := match n with
  | k if k ∉ s => byComputing
  | _ => byComputing
theorem gGuardCross ∀ (n: Nat) (s: Set Nat): size n s ≤ 2 := match n with
  | k if k ∉ s => byComputing
  | _ => byComputing
theorem gGuardCrossL ∀ (n: Nat) (s: List Nat): sizeL n s ≤ 2 := match n with
  | k if k ∉ s => byComputing
  | _ => byComputing
theorem gGuardEqT ∀ (n: Nat) (s: List Nat) (use: s.contains n = True → 1 = 2) (no: 1 = 2): 1 = 2 := match n with
  | k if n ∈ s => use (byFacts)
  | _ => no
theorem gGuardEqF ∀ (n: Nat) (s: List Nat) (use: s.contains n = False → 1 = 2) (no: 1 = 2): 1 = 2 := match n with
  | k if n ∈ s => no
  | _ => use (byFacts)
theorem gGuardRF ∀ (n: Nat) (use: List.inRange n 3 9 = False → 1 = 2) (no: 1 = 2): 1 = 2 := match n with
  | k if n ∈ 3 ..< 9 => no
  | _ => use (byFacts)
theorem gGuardRT ∀ (n: Nat) (use: List.inRange n 3 9 = True → 1 = 2) (no: 1 = 2): 1 = 2 := match n with
  | k if n ∈ 3 ..< 9 => use (byFacts)
  | _ => no
theorem gGuardSNF ∀ (n: Nat) (s: Set Nat) (use: (!s.contains n) = False → 1 = 2) (no: 1 = 2): 1 = 2 := match n with
  | k if n ∉ s => no
  | _ => use (byFacts)
theorem gGuardSNT ∀ (n: Nat) (s: Set Nat) (use: (!s.contains n) = True → 1 = 2) (no: 1 = 2): 1 = 2 := match n with
  | k if n ∉ s => use (byFacts)
  | _ => no
theorem gGuardAnd ∀ (n: Nat) (s: Set Nat) (use: (s.contains n && n <= 5) = True → 1 = 2) (no: 1 = 2): 1 = 2 :=
  match n with
    | k if n ∈ s && n <= 5 => use (byFacts)
    | _ => no
theorem ifAnd ∀ (n: Nat) (s: Set Nat) (use: (s.contains n && n <= 5) = True → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ s && n <= 5 then use (byFacts) else no
theorem ifAndNo ∀ (n: Nat) (s: Set Nat) (use: (s.contains n && n <= 5) = False → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ s && n <= 5 then no else use (byFacts)
theorem ifAndL ∀ (n: Nat) (s: Set Nat) (use: s.contains n = True → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ s && n <= 5 then use (byFacts) else no
theorem ifOr ∀ (n: Nat) (s: Set Nat) (use: s.contains n = False → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ s || n <= 5 then no else use (byFacts)
theorem ifOrL ∀ (n: Nat) (s: List Nat) (use: n ∉ s → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ s || n <= 5 then no else use (byFacts)

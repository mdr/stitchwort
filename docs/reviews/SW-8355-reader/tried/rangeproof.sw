import Std (Bool, Eq, Int, List, Nat, auto)
def f (n a b: Nat): Nat := if n ∈ a ..< b then 1 else 2
def g (n: Int): Nat := if n ∈ -3 ..< 9 then 1 else 2
def c (n: Nat): Nat := if n ∈ 3 ..< 9 then n else 3
theorem elseCases ∀ (n a b: Nat) (h: f n a b = 1): n ∈ a ..< b := if n ∈ a ..< b then byFacts else cases
theorem elseCasesB ∀ (n a b: Nat) (h: f n a b = 1): a ≤ n < b := if n ∈ a ..< b then arithmetic else cases
theorem elseArith ∀ (n a b: Nat) (h: f n a b = 1): a ≤ n < b := if n ∈ a ..< b then arithmetic else arithmetic
theorem elseCasesI ∀ (n: Int) (h: g n = 1): -3 ≤ n < 9 := if n ∈ -3 ..< 9 then arithmetic else cases
theorem elseCasesIm ∀ (n: Int) (h: g n = 1): n ∈ -3 ..< 9 := if n ∈ -3 ..< 9 then byFacts else cases
theorem bounds ∀ (n: Nat): 3 ≤ c n := if n ∈ 3 ..< 9 then cases else cases
theorem boundsHi ∀ (n: Nat): c n < 9 := if n ∈ 3 ..< 9 then cases else cases
theorem boundsA ∀ (n: Nat): 3 ≤ c n < 9 := if n ∈ 3 ..< 9 then (cases then arithmetic) else (cases then arithmetic)
theorem boundsC ∀ (n: Nat): 3 ≤ c n < 9 := cases then arithmetic
theorem boundsR ∀ (n: Nat): 3 ≤ c n < 9 :=
  if n ∈ 3 ..< 9 then (rewrite (byFacts: List.inRange n 3 9 = True) then arithmetic) else cases then arithmetic
theorem boundsG ∀ (n: Nat): c n < 9 := match n with
  | k if n ∈ 3 ..< 9 => arithmetic
  | _ => byComputing
theorem boundsGk ∀ (n: Nat): c n < 9 := match n with
  | k if k ∈ 3 ..< 9 => arithmetic
  | _ => arithmetic
theorem boundsNo ∀ (n: Nat) (h: 9 ≤ n): c n = 3 := if n ∈ 3 ..< 9 then cases else cases
theorem boundsNoA ∀ (n: Nat) (h: 9 ≤ n): c n = 3 := if n ∈ 3 ..< 9 then arithmetic else cases
theorem yes ∀ (n: Nat) (h: 3 ≤ n) (k: n ≤ 8): c n = n := if n ∈ 3 ..< 9 then cases else arithmetic
theorem yesC ∀ (n: Nat) (h: 3 ≤ n) (k: n ≤ 8): c n = n := cases
theorem halves ∀ (n: Nat): n ∈ 0 ..< 10 → n < 10 := h => if n ∈ 0 ..< 5 then arithmetic else arithmetic
theorem through ∀ (n: Nat): 3 ≤ n → n ≤ 8 → (if n ∈ 3 ..= 8 then True else False) = True := h k =>
  if n ∈ 3 ..= 8 then cases else arithmetic
theorem nested ∀ (n: Nat) (use: n < 3 ∨ 9 ≤ n → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ 3 ..< 9 then no
  else if n ∈ 4 ..< 7 then arithmetic
  else use (arithmetic)
theorem computed ∀ (n m: Nat) (use: n + m < 9 → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n + m ∈ 3 ..< 9 then use (arithmetic) else no
theorem ends ∀ (n m k: Nat) (use: n < m * k → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ m ..< m * k then use (arithmetic) else no
theorem lits ∀ (n: Nat) (use: n = 3 → 1 = 2) (no: 1 = 2): 1 = 2 := if n ∈ 3 ..< 4 then use (arithmetic) else no
theorem casesOnR ∀ (n: Nat) (use: n = 3 ∨ n = 4 → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ 3 ..< 5 then use (arithmetic) else no
theorem leftOpen ∀ (n: Nat) (use: n < 9 → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ 3 ..< 9 ∧ n != 4 then use (arithmetic) else no
theorem orR ∀ (n: Nat) (use: n < 3 → 1 = 2) (no: 1 = 2): 1 = 2 := if n ∈ 3 ..< 9 || 9 <= n then no else use (arithmetic)

-- Proofs and auto arguments under a range with large literal ends.
import Std (Bool, Int, List, Nat, Set, auto)
def needs (k: Nat) [auto h: k < 1000]: Nat := k
def pos (k: Nat) [auto h: k ≠ 0]: Nat := k
def useAuto (k: Nat): Nat := if k ∈ 0 ..< 1000 then needs k else 0
def useAutoR (k: Nat): Bool := k ∈ 0 ..< 1000 && needs k == 3
def usePos (k: Nat) (h: k ≠ 0): Nat := if k ∈ 0 ..< 1000 then pos k else 0
def useMod (k: Nat): Nat := if k ∈ 1 ..< 1000 then 5 % k else 0
theorem pCases ∀ (k: Nat) (h: k ≤ 3): k ≤ 4 := if k ∈ 0 ..< 1000 then cases else cases
theorem pByFacts ∀ (k: Nat) (h: k ≤ 3): k ≤ 3 := if k ∈ 0 ..< 1000 then byFacts else byFacts
theorem pArith ∀ (k: Nat) (h: k ≤ 3): k ≤ 4 := if k ∈ 0 ..< 1000 then arithmetic else arithmetic
theorem pRw ∀ (k m: Nat) (h: k = m): k + 0 = m := if k ∈ 0 ..< 1000 then rewrite h else rewrite h
theorem pInt ∀ (k: Int) (h: k ≤ 3): k ≤ 4 := if k ∈ 0 ..< 1000 then arithmetic else arithmetic
theorem pIntC ∀ (k: Int) (h: k ≤ 3): k ≤ 3 := if k ∈ 0 ..< 1000 then cases else cases
def clamp (k: Nat): Nat := if k ∈ 0 ..< 1000 then k else 0
theorem clampLt ∀ (k: Nat): clamp k < 1000 := if k ∈ 0 ..< 1000 then (cases then arithmetic) else cases
theorem clampLt2 ∀ (k: Nat): clamp k < 1000 := cases then arithmetic
theorem clampG ∀ (k: Nat): clamp k < 1000 := match k with
  | j if j ∈ 0 ..< 1000 => arithmetic
  | _ => byComputing
theorem clampGc ∀ (k: Nat): clamp k ≤ k := match k with
  | j if j ∈ 0 ..< 1000 => cases
  | _ => cases

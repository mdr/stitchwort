-- `f.induct` where an arm with a number comes before one that takes the
-- same case for any other number: the later arm's case takes the fact that
-- the earlier one didn't match, `notArm1: ∀ x1 => m = 0 → [x, ..r] ≠ [x1]`
-- (SW-8976).
import Std (List, Nat, Option)

def lastFree: (stop: Nat) → List Nat → Nat
  | 0, [_] => 0
  | stop, [x, ..rest] => x + lastFree stop rest
  | _, [] => 0

theorem lastFreeFits ∀ (stop: Nat) (xs: List Nat): lastFree stop xs ≤ xs.sum := match induct (lastFree stop xs) with
  | eq1 x => arithmetic
  | eq2 stop x rest notArm1 ih => arithmetic [List.sumCons x rest]
  | eq3 stop => arithmetic

-- Numbers too large to count up to, and two of them.
def fee: (code: Nat) → List Nat → Nat
  | 1000, [_] => 0
  | 5000, [_, _] => 0
  | code, [x, ..rest] => x + fee code rest
  | _, [] => 0

theorem feeFits ∀ (code: Nat) (xs: List Nat): fee code xs ≤ xs.sum := match induct (fee code xs) with
  | eq1 x => arithmetic
  | eq2 x y => arithmetic
  | eq3 code x rest notArm1 notArm2 ih => arithmetic [List.sumCons x rest]
  | eq4 code => arithmetic

-- Inside another pattern.
def quota: (limit: Option Nat) → List Nat → Nat
  | Some 7, [_] => 0
  | limit, [x, ..rest] => x + quota limit rest
  | _, [] => 0

theorem quotaFits ∀ (limit: Option Nat) (xs: List Nat): quota limit xs ≤ xs.sum := match induct (quota limit xs) with
  | eq1 x => arithmetic
  | eq2 limit x rest notArm1 ih => arithmetic [List.sumCons x rest]
  | eq3 limit => arithmetic

-- In an arm with a condition, whose failure is the overlap's other half.
def longZeros: List Nat → Nat
  | [0, ..rest] if rest.length > 2 => 1 + longZeros rest
  | [_, ..rest] => longZeros rest
  | [] => 0

theorem longZerosFits ∀ (xs: List Nat): longZeros xs ≤ xs.length := match induct (longZeros xs) with
  | eq1 rest guard ih => arithmetic
  | eq2 x rest notArm1 ih => arithmetic
  | eq3 => arithmetic

-- In a `match` inside an arm.
def beforeZero: List Nat → Nat
  | [] => 0
  | [x, ..rest] =>
    match x with
      | 0 => 0
      | _ => 1 + beforeZero rest

theorem beforeZeroFits ∀ (xs: List Nat): beforeZero xs ≤ xs.length := match induct (beforeZero xs) with
  | eq1 => arithmetic
  | eq2Alt1 rest => arithmetic
  | eq2Alt2 x rest notAlt1 ih => arithmetic

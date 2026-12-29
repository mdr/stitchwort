-- `f.induct` where a character takes part in an overlap: the later arm's case
-- takes the fact that the earlier ones didn't match, `notArm1` for one
-- pattern and `notListed: c ∉ [' ', '\n']` where they differ only in the
-- character (SW-9108).
import Std (Bool, Char, List, Nat, Option)

def words: List Char → Bool → Nat
  | [' ', ..r], _ => words r False
  | ['\\', _, ..r], inside => words r inside
  | [c, ..r], True => words r True
  | [c, ..r], False => 1 + words r True
  | [], _ => 0

theorem wordsFit ∀ (xs: List Char) (inside: Bool): words xs inside ≤ xs.length := match induct (words xs inside) with
  | eq1 r inside ih => arithmetic
  | eq2 c r inside ih => arithmetic
  | eq3 c r notArm1 notArm2 ih => arithmetic
  | eq4 c r notArm1 notArm2 ih => arithmetic
  | eq5 inside => arithmetic

def close: Option Char → List Char → Nat
  | Some '"', [_] => 0
  | mark, [c, ..r] => 1 + close mark r
  | _, [] => 0

theorem closeFits ∀ (mark: Option Char) (xs: List Char): close mark xs ≤ xs.length := match induct (close mark xs) with
  | eq1 c => arithmetic
  | eq2 mark c r notArm1 ih => arithmetic
  | eq3 mark => arithmetic

def guarded: List Char → Nat
  | ['a', ..r] if r.length > 2 => 1 + guarded r
  | [_, ..r] => guarded r
  | [] => 0

theorem guardedFits ∀ (xs: List Char): guarded xs ≤ xs.length := match induct (guarded xs) with
  | eq1 r guard ih => arithmetic
  | eq2 c r notArm1 ih => arithmetic
  | eq3 => arithmetic

def inner: List Char → Nat
  | [] => 0
  | [c, ..r] =>
    match c with
      | 'x' => 0
      | 'y' => 1 + inner r
      | _ => inner r

theorem innerFits ∀ (xs: List Char): inner xs ≤ xs.length := match induct (inner xs) with
  | eq1 => arithmetic
  | eq2Alt1 r => arithmetic
  | eq2Alt2 r ih => arithmetic
  | eq2Alt3 c r notListed ih => arithmetic

-- The fact is what another function's equation needs.
def count: List Char → Nat
  | [' ', ..r] => 1 + count r
  | ['\n', ..r] => 1 + count r
  | [c, ..r] => count r
  | [] => 0

def others: List Char → Nat
  | [' ', ..r] => others r
  | ['\n', ..r] => others r
  | [c, ..r] => 1 + others r
  | [] => 0

theorem usesIt ∀ (xs: List Char): others xs + count xs = xs.length := match induct (others xs) with
  | eq1 r ih => arithmetic [count.eq1 r, ih]
  | eq2 r ih => arithmetic [count.eq2 r, ih]
  | eq3 c r notListed ih => arithmetic [count.eq3 c r notListed, ih]
  | eq4 => byComputing

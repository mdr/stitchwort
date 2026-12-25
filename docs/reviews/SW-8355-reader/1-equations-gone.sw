-- Finding 1. A guard on a list behind a name (or on `xs.map f`, or a
-- `NonEmptyList`): the function gets no equations and no `match induct`.
-- Every proof here passes before the change and is refused after it.
import Std (Char, List, Nat, NonEmptyList)

def small: List Nat := [1, 2, 3]

def vowels: List Char := ['a', 'e', 'i', 'o', 'u']

def few: NonEmptyList Nat := [1, 2, 3]

def isSmall: Nat → Nat
  | k if k ∈ small => 1
  | _ => 2

theorem isSmallIn ∀ (k: Nat) (h: k ∈ small): isSmall k = 1 := isSmall.eq1 k h

def countVowels: List Char → Nat
  | [] => 0
  | [k, ..rest] if k ∈ vowels => 1 + countVowels rest
  | [_, ..rest] => countVowels rest

theorem countVowelsLe ∀ (xs: List Char): countVowels xs ≤ xs.length := match induct (countVowels xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic

def countFew: List Nat → Nat
  | [] => 0
  | [k, ..rest] if k ∈ few => 1 + countFew rest
  | [_, ..rest] => countFew rest

theorem countFewLe ∀ (xs: List Nat): countFew xs ≤ xs.length := match induct (countFew xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic

def countNext (d: List Nat): List Nat → Nat
  | [] => 0
  | [k, ..rest] if k ∈ d.map (x => x + 1) => 1 + countNext d rest
  | [_, ..rest] => countNext d rest

theorem countNextLe ∀ (d xs: List Nat): countNext d xs ≤ xs.length := match induct (countNext d xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic

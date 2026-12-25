-- Which containers of a guard keep the function's equations and its induction (`match induct`).
import Std (Bag, BiMap, Bool, Char, Int, List, Map, Nat, NonEmptyList, Set, Text)
type Deck = { cards: List Nat, trumps: Set Nat }
def small: List Nat := [1, 2, 3]
def vowels: List Char := ['a', 'e', 'i', 'o', 'u']
def names: List Text := ["ann", "bob"]
def smallS: Set Nat := [1, 2, 3].toSet
def smallN: NonEmptyList Nat := [1, 2, 3]
def lim: Nat := 9
def of (n: Nat): List Nat := [n, n + 1]
def viaName: List Nat → Nat
  | [] => 0
  | [k, ..rest] if k ∈ small => 1 + viaName rest
  | [_, ..rest] => viaName rest
def viaNot: List Nat → Nat
  | [] => 0
  | [k, ..rest] if k ∉ small => 1 + viaNot rest
  | [_, ..rest] => viaNot rest
def viaAnd: List Nat → Nat
  | [] => 0
  | [k, ..rest] if k ∈ small && k != 2 => 1 + viaAnd rest
  | [_, ..rest] => viaAnd rest
def viaChar: List Char → Nat
  | [] => 0
  | [k, ..rest] if k ∈ vowels => 1 + viaChar rest
  | [_, ..rest] => viaChar rest
def viaText: List Text → Nat
  | [] => 0
  | [k, ..rest] if k ∈ names => 1 + viaText rest
  | [_, ..rest] => viaText rest
def viaSet: List Nat → Nat
  | [] => 0
  | [k, ..rest] if k ∈ smallS => 1 + viaSet rest
  | [_, ..rest] => viaSet rest
def viaNel: List Nat → Nat
  | [] => 0
  | [k, ..rest] if k ∈ smallN => 1 + viaNel rest
  | [_, ..rest] => viaNel rest
def viaLit: List Nat → Nat
  | [] => 0
  | [k, ..rest] if k ∈ [1, 2, 3] => 1 + viaLit rest
  | [_, ..rest] => viaLit rest
def viaCall (n: Nat): List Nat → Nat
  | [] => 0
  | [k, ..rest] if k ∈ of n => 1 + viaCall n rest
  | [_, ..rest] => viaCall n rest
def viaField (d: Deck): List Nat → Nat
  | [] => 0
  | [k, ..rest] if k ∈ d.cards => 1 + viaField d rest
  | [_, ..rest] => viaField d rest
def viaMap (d: List Nat): List Nat → Nat
  | [] => 0
  | [k, ..rest] if k ∈ d.map (x => x + 1) => 1 + viaMap d rest
  | [_, ..rest] => viaMap d rest
def viaCons (d: List Nat): List Nat → Nat
  | [] => 0
  | [k, ..rest] if k ∈ [7, ..d] => 1 + viaCons d rest
  | [_, ..rest] => viaCons d rest
def viaRest: List Nat → Nat
  | [] => 0
  | [k, ..rest] if k ∈ rest => 1 + viaRest rest
  | [_, ..rest] => viaRest rest
def viaRange: List Nat → Nat
  | [] => 0
  | [k, ..rest] if k ∈ 0 ..< lim => 1 + viaRange rest
  | [_, ..rest] => viaRange rest
def viaIf: List Nat → Nat
  | [] => 0
  | [k, ..rest] => if k ∈ small then 1 + viaIf rest else viaIf rest
theorem countName ∀ (xs: List Nat): viaName xs ≤ xs.length := match induct (viaName xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic
theorem countNot ∀ (xs: List Nat): viaNot xs ≤ xs.length := match induct (viaNot xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic
theorem countAnd ∀ (xs: List Nat): viaAnd xs ≤ xs.length := match induct (viaAnd xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic
theorem countChar ∀ (xs: List Char): viaChar xs ≤ xs.length := match induct (viaChar xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic
theorem countText ∀ (xs: List Text): viaText xs ≤ xs.length := match induct (viaText xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic
theorem countSet ∀ (xs: List Nat): viaSet xs ≤ xs.length := match induct (viaSet xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic
theorem countNel ∀ (xs: List Nat): viaNel xs ≤ xs.length := match induct (viaNel xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic
theorem countLit ∀ (xs: List Nat): viaLit xs ≤ xs.length := match induct (viaLit xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic
theorem countCall ∀ (n: Nat) (xs: List Nat): viaCall n xs ≤ xs.length := match induct (viaCall n xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic
theorem countField ∀ (d: Deck) (xs: List Nat): viaField d xs ≤ xs.length := match induct (viaField d xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic
theorem countMap ∀ (d xs: List Nat): viaMap d xs ≤ xs.length := match induct (viaMap d xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic
theorem countCons ∀ (d xs: List Nat): viaCons d xs ≤ xs.length := match induct (viaCons d xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic
theorem countRest ∀ (xs: List Nat): viaRest xs ≤ xs.length := match induct (viaRest xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic
theorem countRange ∀ (xs: List Nat): viaRange xs ≤ xs.length := match induct (viaRange xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic
theorem countIf ∀ (xs: List Nat): viaIf xs ≤ xs.length := match induct (viaIf xs) with
  | eq1 => byComputing
  | eq2IfTrue k rest h ih => arithmetic
  | eq2IfFalse k rest h ih => arithmetic

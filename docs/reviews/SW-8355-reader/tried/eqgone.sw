-- A guard on a fixed list: the arm's equation, whose hypothesis is now the list's membership.
import Std (Bool, List, Nat, Set)
def table: List Nat := (0 ..< 20000).map (n => n * n % 9973)
def small: List Nat := [1, 2, 3]
def small60: List Nat := (0 ..< 60).map (n => n * n)
def small1000: List Nat := (0 ..< 1000).map (n => n * n)
def inTable: Nat → Nat
  | k if k ∈ table => 1
  | _ => 2
def inTableN: Nat → Nat
  | k if h: k ∈ table => 1
  | _ => 2
def inSmall: Nat → Nat
  | k if k ∈ small => 1
  | _ => 2
def in60: Nat → Nat
  | k if k ∈ small60 => 1
  | _ => 2
def in1000: Nat → Nat
  | k if k ∈ small1000 => 1
  | _ => 2
def inLit: Nat → Nat
  | k if k ∈ [1, 2, 3] => 1
  | _ => 2
def count: List Nat → Nat
  | [] => 0
  | [k, ..rest] if k ∈ table => 1 + count rest
  | [_, ..rest] => count rest
theorem useTable ∀ (k: Nat) (h: k ∈ table): inTable k = 1 := inTable.eq1 k h
theorem useTableN ∀ (k: Nat) (h: k ∈ table): inTableN k = 1 := inTableN.eq1 k h
theorem useSmall ∀ (k: Nat) (h: k ∈ small): inSmall k = 1 := inSmall.eq1 k h
theorem use60 ∀ (k: Nat) (h: k ∈ small60): in60 k = 1 := in60.eq1 k h
theorem use1000 ∀ (k: Nat) (h: k ∈ small1000): in1000 k = 1 := in1000.eq1 k h
theorem useLit ∀ (k: Nat) (h: k ∈ [1, 2, 3]): inLit k = 1 := inLit.eq1 k h
theorem useTable2 ∀ (k: Nat) (h: k ∉ table): inTable k = 2 := inTable.eq2 k h
theorem countLe ∀ (xs: List Nat): count xs ≤ xs.length := match induct (count xs) with
  | eq1 => byComputing
  | eq2 k rest h ih => arithmetic
  | eq3 k rest h ih => arithmetic

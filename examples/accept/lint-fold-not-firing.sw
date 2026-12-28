-- None of these is a fold the lint `fold` reports: a parameter other than
-- the accumulator changing, two recursive calls, a `Prop` result, a step
-- that sees the rest of the list, a right fold's call under an `if`, a
-- third arm, a member of a mutual group, and a definition with an
-- `@[allow]`.
import Std (Fin, List, Nat)

def scaled (factor acc: Nat): List Nat → Nat
  | [] => acc
  | [x, ..rest] => scaled (factor + 1) (acc + factor * x) rest

def twice: List Nat → Nat
  | [] => 0
  | [x, ..rest] => twice rest + x + twice rest

def AllSmall: List Nat → Prop
  | [] => True
  | [x, ..rest] => x < 10 ∧ AllSmall rest

def withRest (acc: Nat): List Nat → Nat
  | [] => acc
  | [_, ..rest] => withRest (acc + rest.length) rest

def countBig: List Nat → Nat
  | [] => 0
  | [x, ..rest] => if x > 9 then countBig rest + 1 else 0

def firstTwo: List Nat → Nat
  | [] => 0
  | [x] => x
  | [x, ..rest] => x + firstTwo rest

@[allow "fold"]
def kept (acc: Nat): List Nat → Nat
  | [] => acc
  | [x, ..rest] => kept (acc + x) rest

-- A member of a mutual group: its step calls back into the group.
type Tree: Type = | Node (size: Nat) (children: List Tree)

def treeSize: Tree → Nat
  | Node size children => size + forestSize children

def forestSize: List Tree → Nat
  | [] => 0
  | [tree, ..rest] => treeSize tree + forestSize rest

-- A type: no fold gives one.
def Row: List Nat → Type
  | [] => Nat
  | [x, ..rest] => (Fin x, Row rest)

def Nested (acc: Type): List Nat → Type
  | [] => acc
  | [x, ..rest] => Nested (Fin x, acc) rest

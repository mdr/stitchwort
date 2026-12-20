namespace Probe

type Q2 = | MkQ2 (n: Nat) | MkQ3

def head [a: Type] (xs: List a) (d: a): a := match xs with
  | [x, ..rest] => x
  | [] => d

def Q2.val: Q2 -> Nat
  | MkQ2 w => w
  | MkQ3 => 5

def pick: Nat -> Q2 -> Nat
  | x, MkQ2 w => 5
  | x, MkQ3 => x

def pred2: Nat -> Nat
  | Succ n => n
  | 0 => 0

def h: Nat -> Nat
  | 0 => 1
  | Succ k => k

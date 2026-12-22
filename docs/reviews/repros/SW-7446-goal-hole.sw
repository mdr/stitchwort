def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

type Big (n: Nat) = | MkBig

def goalHole (b: Big (tower 6 3 % 7)): Big (tower 6 3 % 7) := ?

def smallHole (b: Big (tower 1 5 % 7)): Big (tower 1 5 % 7) := ?

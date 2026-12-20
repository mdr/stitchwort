namespace Probe

def go: Nat -> Nat -> Nat
  | 0, 0 => 0
  | Succ k, b => go k b
  | 0, Succ j => go j j

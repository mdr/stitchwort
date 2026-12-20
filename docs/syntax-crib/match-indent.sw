namespace Probe

def f (n: Nat): Nat := match n with
  | 0 => 1
  | Succ k => k

def g (n: Nat): Nat :=
  let a := 1
  match n with
    | 0 => a
    | Succ k => k

def h (n: Nat): Nat := match n with
  | 0 => 1
  | Succ k => k

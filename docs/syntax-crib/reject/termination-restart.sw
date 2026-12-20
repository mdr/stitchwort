-- expect-error: E-TERMINATION
namespace Probe

def go: Nat -> Nat -> Nat
  | 0, 0 => 0
  | Succ k, b => go k (b + 1)
  | 0, Succ j => go 0 j

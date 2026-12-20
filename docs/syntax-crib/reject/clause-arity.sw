-- expect-error: E-ARITY
namespace Probe

type Q2 = | MkQ2 (n: Nat) | MkQ3

def pick (x: Nat) (q: Q2): Nat
  | x, MkQ2 w => 5
  | x, MkQ3 => x

-- expect-error: E-PARSE
namespace Probe

def f (n: Nat): Nat :=
  match n with
  | 0 => 1
  | Succ k => k

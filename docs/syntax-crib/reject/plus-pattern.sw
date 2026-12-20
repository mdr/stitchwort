-- expect-error: E-PARSE
namespace Probe

def pred2: Nat -> Nat
  | m + 1 => m
  | 0 => 0

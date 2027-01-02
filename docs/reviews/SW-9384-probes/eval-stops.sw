-- `eval` prints a call of a function with `decreasing` back, uncomputed.
namespace Probe

import Std (IO, Nat)

def halvings (n: Nat): Nat
    decreasing n
:=
  if n < 2 then 0 else 1 + halvings (n / 2)

test "halvings" := halvings 1000 == 9

def main(): {IO} () := IO.print "${halvings 1000}"

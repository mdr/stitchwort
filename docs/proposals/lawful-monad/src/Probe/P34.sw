namespace Probe.P34

import Std (Option)

type Thunk (a: Type) = { force: () → a }

def lookup (n: Nat): Thunk Nat := { force = () => n }

--| `<-` on a program's own type today.
def both (x y: Nat): Thunk Nat :=
  let a <- lookup x
  let b <- lookup y
  { force = () => a + b }

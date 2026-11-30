namespace Probe.P20

import Std (Option)
import Probe.Monad (Monad, optionMonad, listMonad)

-- An `auto` dictionary parameter of a record that isn't an interface.
def join2 [f: Type → Type] [a: Type] [auto m: Monad f] (x: f (f a)): f a := m.flatMap x (y => y)

-- Found from a parameter in scope?
def twice [f: Type → Type] [a: Type] [auto m: Monad f] (x: f (f (f a))): f a := join2 (join2 x)

-- Found at a concrete type? (No instance is registered: `instance` refuses a non-interface.)
test "auto at Option" := join2 (Some (Some 3)) == Some 3

namespace Probe.P42

import Std (Option)
import Probe.Monad (Monad, optionMonad)

def join2 [f: Type → Type] [a: Type] [auto m: Monad f] (x: f (f a)): f a := m.flatMap x (y => y)

-- `f` given by name, no instance registered (and none can be: P22).
test "auto, f named" := join2 [f := a => Option a] (Some (Some 3)) == Some 3

-- `f` given by name, the dictionary by name.
test "all named" := join2 [f := a => Option a] [m := optionMonad] (Some (Some 3)) == Some 3

-- The dictionary by name only: is `f` then read off the dictionary's type?
test "m named" := join2 [m := optionMonad] (Some (Some 3)) == Some 3

-- A local dictionary in scope is found.
def viaLocal (m: Monad (a => Option a)) (x: Option (Option Nat)): Option Nat := join2 [f := a => Option a] x

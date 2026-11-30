namespace Probe.P21

import Std (Option)
import Probe.Monad (Monad, optionMonad, listMonad)

-- Inferring `f` from the value alone: `?f (?f ?a)` against `Option (Option Nat)`.
def join3 [f: Type → Type] [a: Type] (x: f (f a)) (m: Monad f): f a := m.flatMap x (y => y)

test "f from the value" := join3 (Some (Some 3)) optionMonad == Some 3

-- And with `f` given by name.
test "f by name" := join3 [f := a => Option a] (Some (Some 3)) optionMonad == Some 3

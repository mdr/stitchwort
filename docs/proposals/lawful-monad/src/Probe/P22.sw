namespace Probe.P22

import Std (Option)
import Probe.Monad (Monad, optionMonad, listMonad)

instance optionInst: Monad (a => Option a) := optionMonad

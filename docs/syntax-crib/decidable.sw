namespace Probe

import Std (Nat, Decidable, byDecision)

def Small (n: Nat): Prop := n < 10

instance decSmall (n: Nat): Decidable (Small n) := { holds = n < 10, sound = h => h, complete = h => h }

theorem t: Small 3 := byDecision

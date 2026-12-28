namespace Probe

import Std (Nat)

-- Both are false as stated, and refused. Each needs a hypothesis (see good-forms.sw).
theorem refund ∀ (balance cost: Nat): (balance - cost) + cost = balance := arithmetic

theorem remainderSmall ∀ (n d: Nat): n % d < d := Nat.modLt n d

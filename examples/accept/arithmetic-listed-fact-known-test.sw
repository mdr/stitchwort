-- SW-8349: a listed fact with an `if` in it is read with what the arms and
-- tests around say of the `if`'s test.

import Std (Nat)

theorem byMatch ∀ (show each seats total: Nat)
    (law: ∀ (n: Nat) => total = (if show == n then seats else 0)):
    total ≤ seats :=
  match same: show == each with
    | True => arithmetic [law each]
    | False => arithmetic [law each]

theorem byIf ∀ (show each seats total: Nat)
    (law: ∀ (n: Nat) => total = (if show == n then seats else 0)):
    total ≤ seats :=
  if show == each then arithmetic [law each] else arithmetic [law each]

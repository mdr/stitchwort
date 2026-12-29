-- expect-error: E-ARITHMETIC
import Std (Nat)

theorem wrong ∀ (show each seats total: Nat)
    (law: ∀ (n: Nat) => total = (if show == n then seats else 0)):
    total = seats :=
  match same: show == each with
    | True => arithmetic [law each]
    | False => arithmetic [law each]

-- expect-error: E-TYPE-MISMATCH
-- `_ => True` makes the `match` a `Bool`, and the other arm's proposition its
-- test; `_ => Unit` leaves it a proposition, which the error says (SW-9431).
import Std (Date, Nat)

type Ending = | Forever | Until (last: Date)

def Small (date: Date): Prop := 1 ≤ date.year ∧ date.year ≤ 9999

def Fits (rule: Nat) (ending: Ending): Prop :=
  rule ≠ 0
    ∧ (match ending with
      | Until last => Small last
      | _ => True)

theorem small ∀ (date: Date) (h: Small date): date.year ≤ 9999 := h.right

theorem use ∀ (rule: Nat) (last: Date) (h: Fits rule (Until last)): last.year ≤ 9999 := small last h.right

-- expect-error: E-ARITHMETIC
-- Only a record with one data field has its field's order
-- (accept/record-order-one-field.sw). With two, `a < b` may be decided by the
-- second, so it doesn't say that the first is less.
import Std (Nat, Ord)

type Time = { hours: Nat, minutes: Nat }

theorem earlier ∀ (a b: Time) (h: a < b): a.hours < b.hours := arithmetic

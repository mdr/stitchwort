-- expect-error: E-UNKNOWN-NAME
-- A hypothesis whose test's reading failed to check gives `auto` no parts,
-- so `auto` is stuck on what the reading would have given. The stuck
-- report points at the reading, whose own error comes first.
import Std (Bool, Nat, Iff, auto)

def below (x: Nat): Bool := match x with
  | 0 => True
  | Succ k => k <= 8 && below k

@[reading]
theorem belowReads (x: Nat): below x ↔ x ≤ nine := {
  forward = h => ?,
  backward = r => ?
}

theorem high (x: Nat) (h: below x): x ≤ 9 := auto

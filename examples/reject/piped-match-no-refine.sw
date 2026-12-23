-- expect-error: E-TYPE-MISMATCH
-- A piped clause lambda's arms have one type, so the goal isn't refined by
-- the value piped in: the note names `match b with`. The last two fail for
-- other reasons and have no note.
import Std (Bool, Nat)

def pick (b: Bool) (n: Nat): Nat := if b then n else 0

theorem same ∀ (b: Bool): b = b :=
  b
    |> match
      | True => (byComputing: True = True)
      | False => byComputing

theorem atMost ∀ (b: Bool) (n: Nat): pick b n <= n :=
  b
    |> match
      | True => Nat.leRefl n
      | False => Nat.zeroLe n

def plain (b: Bool): Nat :=
  b
    |> match
      | True => 1
      | False => "none"

theorem wrong ∀ (b: Bool) (n: Nat): pick b n <= n :=
  b
    |> match
      | True => Nat.leRefl n
      | False => Nat.leRefl (Succ n)

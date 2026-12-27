-- expect-error: E-TYPE-MISMATCH
-- Where no type is expected of a `match` or an `if`, one branch gives it one.
-- The error of another branch names no law for that type, since nobody asked
-- for it. Where the type is stated, as in `stated`, it names one (SW-8794).
import Std (Bool, Nat)

def pick (b: Bool) (n: Nat): Nat := if b then n else 0

theorem byMatch ∀ (b: Bool) (n: Nat): pick b n ≤ n :=
  b
    |> match
      | True => Nat.leRefl n
      | False => Nat.zeroLe n

theorem nested ∀ (b c: Bool) (n: Nat): pick b n ≤ n :=
  b
    |> match
      | True =>
        match c with
          | True => Nat.leRefl n
          | False => Nat.leRefl n
      | False => Nat.zeroLe n

theorem byIf ∀ (b: Bool) (n: Nat): pick b n ≤ n := (if b then Nat.zeroLe n else Nat.leRefl n) |> (same => same)

theorem stated ∀ (b: Bool) (n: Nat): 0 ≤ n := match b with
  | True => Nat.leRefl n
  | False => Nat.zeroLe n

-- expect-error: E-ABILITY
-- An arm that performs what the function's type doesn't allow is reported beside
-- another wrong arm: in a function that performs nothing, and in one that may
-- perform something else (SW-8929).
import Std (Nat, Text)

ability Ask where
  ask: () → {Ask} Nat

ability Tell where
  tell: Nat → {Tell} Nat

def twice (n: Nat): {Ask} Nat := Ask.ask () + n

def pure (c: Bool) (f: Nat → Nat) (n: Nat): Nat :=
  let y: Nat := match n with
    | 0 => f "a"
    | 1 => (if c then twice else twice) n
    | 2 => (if c then twice else twice) 1 + 1
    | 3 => twice n
    | _ => n;
  y + 1

def other (c: Bool) (f: Nat → Nat) (n: Nat): {Tell} Nat :=
  let y: Nat := match n with
    | 0 => f "a"
    | 1 => (if c then twice else twice) n
    | 2 => (if c then twice else twice) 1 + 1
    | 3 => Tell.tell 1
    | _ => n;
  y + 1

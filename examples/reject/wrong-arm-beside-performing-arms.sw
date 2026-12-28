-- expect-error: E-TYPE-MISMATCH
-- One arm of a `let`'s `match` is wrong, and the others perform what the
-- function's type allows. Only the wrong one is reported: not the calls that
-- one way of checking takes as written, nor those that another runs in the
-- empty row (SW-8929).
import Std (Nat, Text)

ability Ask where
  ask: () → {Ask} Nat

def twice (n: Nat): {Ask} Nat := Ask.ask () + n

-- The last line of an arm performs.
def tail (c: Bool) (f: Nat → Nat) (n: Nat): {Ask} Nat :=
  let y: Nat := match n with
    | 0 => f "tail"
    | 1 => (if c then twice else twice) n
    | _ => n;
  y + 1

-- A part of an arm does.
def operand (c: Bool) (f: Nat → Nat) (n: Nat): {Ask} Nat :=
  let y: Nat := match n with
    | 0 => f "operand"
    | 1 => (if c then twice else twice) 1 + 1
    | 2 => ((if c then twice else twice) 2).max n
    | _ => f ((if c then twice else twice) 1);
  y + 1

-- An arm matches on what it performs.
def scrutinee (c: Bool) (f: Nat → Nat) (n: Nat): {Ask} Nat :=
  let y: Nat := match n with
    | 0 => f "scrutinee"
    | _ => match (if c then twice else twice) n with
      | 0 => 1
      | _ => 2;
  y + 1

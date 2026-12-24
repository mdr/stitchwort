-- `arithmetic` uses what a catch-all arm knows from the number patterns above
-- it: after `| 10 => …`, the value is not 10. `auto`, which tries `arithmetic`,
-- does too.
import Std (Bool, Int, Nat)

theorem laterThanNine ∀ (month: Nat) (low: 9 < month) (high: month < 12): month = 10 ∨ month = 11 := match month with
  | 10 => Inl byComputing
  | _ => Inr arithmetic

theorem severalArms ∀ (month: Nat) (low: 1 < month) (high: month < 6): month = 2 ∨ month = 4 ∨ month = 3 ∨ month = 5 :=
  match month with
    | 2 => Inl byComputing
    | 4 => Inr (Inl byComputing)
    | _ => Inr (Inr arithmetic)

theorem plainly ∀ (month: Nat): month = 10 ∨ month ≠ 10 := match month with
  | 10 => Inl byComputing
  | other => Inr arithmetic

-- A match on an expression, with its equation named or not.
type Date = { month: Nat, day: Nat }

theorem onAField ∀ (date: Date) (low: 9 < date.month) (high: date.month < 12): date.month = 10 ∨ date.month = 11 :=
  match date.month with
    | 10 => Inl byComputing
    | _ => Inr arithmetic

theorem named ∀ (date: Date) (low: 9 < date.month) (high: date.month < 12): date.month = 10 ∨ date.month = 11 :=
  match same: date.month with
    | 10 => Inl byComputing
    | _ => Inr arithmetic

-- On `Int`, for a pattern of either sign.
theorem onInt ∀ (n: Int) (low: -4 < n) (high: n < 2): n = 1 ∨ n = -3 ∨ (-2 ≤ n ∧ n ≤ 0) := match n with
  | 1 => Inl byComputing
  | (-3) => Inr (Inl byComputing)
  | _ => Inr (Inr arithmetic)

-- In a program, for a proof written out and for one `auto` finds.
def fromThree (n: Nat) [auto big: 3 ≤ n]: Nat := n

def small (n: Nat): Nat := match n with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | _ => fromThree n

def smallWritten (n: Nat): Nat := match n with
  | 0 | 1 | 2 => 0
  | _ => fromThree n [big := arithmetic]

-- Inside a `match` or a local definition of the arm, which become
-- definitions of their own.
def insideMatch (loud: Bool) (n: Nat): Nat := match n with
  | 0 | 1 | 2 => 0
  | _ =>
    1
      + (match loud with
        | True => fromThree n [big := arithmetic]
        | False => 2)

def insideLocal (n: Nat): Nat := match n with
  | 0 | 1 | 2 => 0
  | _ =>
    def big (k: Nat): 3 ≤ n := arithmetic
    fromThree n [big := big 0]

-- A goal the arm says by itself keeps the short proof `auto` gives it.
def notThree (n: Nat) [auto ok: n ≠ 3]: Nat := n

def autoInside (loud: Bool) (n: Nat): Nat := match n with
  | 3 => 0
  | _ =>
    1
      + (match loud with
        | True => notThree n
        | False => 2)

test "still computes" :=
  small 2 == 0 && small 7 == 7 && smallWritten 3 == 3 && insideMatch True 3 == 4 && insideLocal 5 == 5

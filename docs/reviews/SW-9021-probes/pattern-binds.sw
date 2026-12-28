namespace Probe

def limit: Nat := 100

-- Meant: "is this exactly the limit?". The pattern's `limit` is a new variable.
def atLimit (n: Option Nat): Bool := match n with
  | Some limit => True
  | _ => False

-- Checks: every number is "at the limit".
theorem atLimitAny ∀ (n: Nat): atLimit (Some n) = True := byComputing

type Light = | Red | Amber | Green

-- A misspelt constructor (`Gren`) is refused: E-UNKNOWN-NAME. Capitals never bind.
def mayGo (light: Light): Bool := match light with
  | Green => True
  | _ => False

-- The name is used in the arm, so nothing calls it unused.
def overLimit (n: Option Nat): Nat := match n with
  | Some limit => limit + 1
  | None => 0

theorem overLimitSeven: overLimit (Some 7) = 8 := byComputing

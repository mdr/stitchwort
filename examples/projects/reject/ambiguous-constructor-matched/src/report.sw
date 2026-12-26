namespace Report

import GitHub (Opened)
import Jira (Raised)

-- `Rejected` stays ambiguous where the matched type is known (D3615), and the
-- error proposes that type's constructor, in the shortest form that checks.
def opened (result: Opened): Text := match result with
  | Created number => "opened ${number}"
  | Rejected why => why

def raised (result: Result Raised Text): Text := match result with
  | Ok (Rejected faults) => faults.joinWith ", "
  | _ => "raised"

def both (results: (Opened, List Raised)): Bool := match results with
  | (_, [Rejected _]) => True
  | _ => False

-- Not a pattern: both are proposed.
def refusal: Opened := Rejected "no"

-- The matched type has no `Rejected`: both are proposed.
def count (n: Nat): Nat := match n with
  | Rejected _ => 0
  | _ => 1

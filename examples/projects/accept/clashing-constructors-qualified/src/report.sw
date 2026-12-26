namespace Report

import GitHub (Opened)
import Jira (Raised)

-- What the errors of `reject/ambiguous-constructor-matched` propose checks.
def opened (result: Opened): Text := match result with
  | Created number => "opened ${number}"
  | Opened.Rejected why => why

def raised (result: Result Raised Text): Text := match result with
  | Ok (Raised.Rejected faults) => faults.joinWith ", "
  | _ => "raised"

def both (results: (Opened, List Raised)): Bool := match results with
  | (_, [Raised.Rejected _]) => True
  | _ => False

test "GitHub's refusal" := opened (Opened.Rejected "closed") == "closed"
test "Jira's refusal" := both (Created 1, [Raised.Rejected ["late"]])

namespace Renamed

import GitHub (Opened as Issue)
import Jira (Raised)

-- A type imported under another name qualifies by that name.
def refused (result: Issue): Bool := match result with
  | Issue.Rejected _ => True
  | _ => False

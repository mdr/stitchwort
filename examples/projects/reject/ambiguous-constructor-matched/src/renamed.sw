namespace Renamed

import GitHub (Opened as Issue)
import Jira (Raised)

-- A type imported under another name is proposed by that name.
def refused (result: Issue): Bool := match result with
  | Rejected _ => True
  | _ => False

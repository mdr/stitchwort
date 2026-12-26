namespace Jira

type Raised = | Made (key: Text) | Rejected (faults: List Text)

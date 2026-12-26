namespace GitHub

type Opened = | Created (number: Nat) | Rejected (why: Text)

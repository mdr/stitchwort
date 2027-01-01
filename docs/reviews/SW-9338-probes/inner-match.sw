-- An arm that is itself a `match`, on one line, takes the arms after it.
type Kind = | Small | Large
def label (kind: Kind) (loud: Bool): Nat := match kind with
  | Small =>
    match loud with
      | True => 1
      | False => 2
      | Large => 3

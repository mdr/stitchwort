-- expect-error: E-RECORD-FIELD
-- A proof field left out is looked for among the facts in scope; here
-- nothing says `xs.head = Some first`, so it is still missing.

type Headed = { items: List Nat, first: Nat, isHead: items.head = Some first }

def headed (xs: List Nat) (first: Nat): Headed := { items = xs, first }

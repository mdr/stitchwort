-- expect-error: E-UNKNOWN-FIELD
-- An enumeration whose module declares one of the derived index's names
-- (`index`, `count`, `fromIndex` or a lemma) keeps its own and gets none of
-- the others (docs/proposals/enum-index.md §5.2): `Cell.count` here is the
-- program's own, so there's no `Cell.index`.
type Cell = | Empty | Roll

def Cell.count: Cell → Nat
  | Empty => 0
  | Roll => 1

def first (c: Cell): Nat := c.index

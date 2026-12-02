-- expect-error: E-UNKNOWN-FIELD
-- An enumeration whose module declares `after` (or `before`, or one of their
-- lemmas) keeps its own and gets none of the derived index and stepping
-- names (docs/proposals/enum-index.md §5.2): here `Cell.after` is the
-- program's own, so there's no `Cell.before`.
type Cell = | Empty | Roll

def Cell.after (c: Cell): Cell := c

def previous (c: Cell): Cell := c.before 1

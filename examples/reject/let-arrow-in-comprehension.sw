-- expect-error: E-PARSE
-- A comprehension's `let` is `let x := e`: `<-` binds only in a block, so a
-- comprehension stays about lists.
def doubled (xs: List Nat): List Nat := [for x in xs, let y <- Some x => y * 2]

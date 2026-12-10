-- expect-error: E-UNKNOWN-FIELD
-- In a function with effects, `|>` and the stages of a call bind values the
-- program didn't name; the suggestion to call `Checks.allBelow` shows `…`
-- for them, not the compiler's name. The function is the file's own, so the
-- example doesn't depend on which list functions std has.

def Checks.allBelow (values: List Nat) (limit: Nat): Bool := values.all (value => value < limit)

def printChecked (values: List Nat): {IO} () :=
  match values.map (value => value + 1) |> .allBelow 8 with
    | True => IO.print "all below 8"
    | False => IO.print "some too big"

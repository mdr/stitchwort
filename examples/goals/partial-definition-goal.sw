-- An open goal in a partial definition that calls itself shows the row as
-- the signature writes it, without the request type the calls are made
-- into.
def count (n: Nat): {Partial} Nat := if n == 0 then ? else count (n + 1)

def printing (n: Nat): {IO, Partial} Nat :=
  IO.print "a"
  if n == 0 then ? else printing (n + 1)

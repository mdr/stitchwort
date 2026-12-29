-- expect-error: E-UNKNOWN-FIELD
-- A field that what an operation gave doesn't have: the error names that
-- type alone, not the one the compiler makes for the operation's results.
import Std (IO, Nat)

def greet (): {IO} () :=
  let line := IO.readLine ()
  IO.print "${line.size}"

def written (): {IO} Nat := (IO.print "a").size

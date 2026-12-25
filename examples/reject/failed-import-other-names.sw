-- expect-error: E-PARSE
-- An `import` that doesn't parse is one error: the names it may have
-- brought aren't reported too, and what uses them waits for it. This one
-- shows that it brings only `Text` and `Char`, so `Lisst` is told.
import Std (Nat)
import Std.Text (Text Char)

def first (t: Text): Nat := 1

def second (c: Char): Nat := first "x"

def third (xs: Lisst Nat): Nat := 1

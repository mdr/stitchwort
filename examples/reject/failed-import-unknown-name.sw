-- expect-error: E-PARSE
-- An `import` that doesn't parse brings in nothing, so a name it would have
-- brought in is unknown; the import is the one error, and what uses the name
-- waits for it.
import Std (

def good: Nat := 1

def useIt: Nat := List.length [1, 2]

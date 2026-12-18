-- expect-error: E-PARSE
-- An `import` that doesn't parse brings in nothing, so a name it would have
-- brought in is unknown; that error says the import is the likely cause.
import Std (

def good: Nat := 1

def useIt: Nat := List.length [1, 2]

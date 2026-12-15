-- expect-error: E-PARSE
-- `byFacts … ` takes the rest of the expression as its body, so as an argument
-- it needs brackets: `first (byFacts …) 1`. The same holds for `byWalking`,
-- `rewrite` and `calc`.
import Std (Nat)

def first (a: Nat) (b: Nat): Nat := a

def probe: Nat := first byFacts 1

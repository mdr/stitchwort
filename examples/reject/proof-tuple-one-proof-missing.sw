-- expect-error: E-TUPLE-PARTS
-- A fact about every item of a list takes one proof for each item, by
-- place. With one left out, how many are missing is said at once, with what
-- each is to prove, and not that the next proof is of something else.
import Std (byDecision, List, Nat)

def limits: List Nat := [3, 5, 8, 13]

theorem allSmall: List.All (limit => limit < 20) limits := (byDecision, byDecision, byDecision, ())

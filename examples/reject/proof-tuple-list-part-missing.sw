-- expect-error: E-TUPLE-PARTS
-- A statement about each item of a list takes a proof for each, then `()`.
-- With one left out the error is the count, not that the last proofs have
-- the wrong type (SW-8233).
import Std (byDecision, List, Nat)

theorem allSmall: List.All (n => n < 10) [3, 5, 7] := (byDecision, byDecision, ())

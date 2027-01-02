-- expect-error: E-CASES
-- The tests of the tables make the last try worth making, which uses what a
-- hypothesis says a variable is. But none is on the way to the case left open, so
-- that try would only come to it again, and isn't made. No values are tried for
-- a `p` that can be anything, so the case isn't known to be false. (SW-9371)
import Std (List, Nat, Option)

def note (late: Bool): List Nat := if late then [1, 2] else [1]

theorem notedTwice
    (p: Prop)
    (isP: p)
    (jobs parts owners orders visits bills: List Nat)
    (someJob: jobs.head.isSome)
    (somePart: parts.head.isSome)
    (someOwner: owners.head.isSome)
    (someOrder: orders.head.isSome)
    (someVisit: visits.head.isSome)
    (someBill: bills.head.isSome)
    (late: Bool):
    (note late).length > 1 :=
  cases

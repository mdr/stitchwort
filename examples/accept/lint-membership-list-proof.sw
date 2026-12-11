-- expect-warning: L-MEMBERSHIP-LIST
-- The `membership-list` hint stays quiet in a proof: a lambda there that
-- restates a program's `Bool` test (`item => !settled.contains item`) is
-- there to match the program's term, and `item => !(item ∈ settled)` is only
-- convertible with it. The program's own copy is still reported.
import Std (List, Nat)

def keep (settled xs: List Nat): List Nat := xs.filter (item => !settled.contains item)

theorem keepEq ∀ (settled xs: List Nat): keep settled xs = xs.filter (item => !settled.contains item) := byComputing

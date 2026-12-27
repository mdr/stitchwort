-- expect-error: E-UNKNOWN-FIELD
-- The goals name `Short` and `count`, which have errors, as they are written: a `?` is an open goal's.
import Std (Eq, List, Nat)

def Short (n: Nat): Prop := ∃ (x ∈ [n]) => x.nope = 0

def count (n: Nat): Nat := n.nope

theorem counts (short: Short 0) (n: Nat): count n = count 0 := ?

theorem shortThree: Short 3 := ?

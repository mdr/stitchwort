-- metrics: retry last_check: rescued
-- A law beside the function it is about, both fields of one record: the
-- function's bound for `getLt` isn't finished yet where the law is checked, so how
-- the split carries `h` couldn't be checked, and the kernel refused the way
-- taken, though each law is proved of the same function as a `def`. The bound is
-- `h` itself, or follows from it (`byArithmetic`). (SW-8922)
import Std (Bool, List, Nat, Option)

type Reader = {
  read: List Nat → Option Nat,
  law: ∀ (t: List Nat) => t = [] → read t = None
}

type Steady = {
  read: List Nat → Option Nat,
  law: ∀ (t: List Nat) => read t = read t
}

def initial: Reader := { read = t => if h: 0 < t.length then Some (t.getLt 0) else None, law = t => cases }

def after (n: Nat): Reader := { read = t => if h: n < t.length then Some (t.getLt n) else None, law = t => cases }

def byArithmetic: Reader := { read = t => if h: 2 < t.length then Some (t.getLt 1) else None, law = t => cases }

def byMatch: Steady := {
  read = t => if h: 0 < t.length then Some (t.getLt 0) else None,
  law = t =>
    match 1 <= t.length with
      | True => byComputing
      | False => byComputing
}

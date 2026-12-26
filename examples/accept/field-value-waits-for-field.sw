-- A field of a field waits until the first one's type is known, as a field
-- of an unknown record does: `.total.jobs` is given where `total` holds the
-- parameter of `Group`, which a later argument, or the type of the whole,
-- says (SW-8504).

import Std (Bool, FieldOf, List, Nat)

type Group (t: Type) = { key: Nat, total: t }

type Sums = { jobs: Nat, taken: Nat }

def atLeast (of: FieldOf (Group t) Nat) (least: Nat) (groups: List (Group t)): List (Group t) :=
  groups.filter (group => least ≤ of.get group)

-- The last argument says what `total` is.
def busy (groups: List (Group Sums)): List (Group Sums) := (atLeast .total.jobs 2 groups).reverse

def Group.of (key: Nat) (make: Nat → t): Group t := { key, total = make key }

def Group.doubled (group: Group t) (of: FieldOf (Group t) Nat): Group t := of.put group (2 * of.get group)

-- The record written for `total` has no type of its own: the definition's
-- says it, after the whole chain.
def seven: Group Sums :=
  let made := Group.of 7 (jobs => { jobs, taken = 1 }) |> .doubled .total.jobs |> .doubled .total.taken
  made

test "the last argument says which record" :=
  (busy [{ key = 1, total = { jobs = 3, taken = 0 } }, { key = 2, total = { jobs = 1, taken = 1 } }]).map .key == [1]

test "the type of the whole says which record" := seven.total.jobs == 14 ∧ seven.total.taken == 2

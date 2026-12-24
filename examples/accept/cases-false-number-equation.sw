-- `cases` closes a case from a hypothesis that equates two different
-- numbers before it splits anything: `made` says a status that computes to
-- 200 is 201. Splitting what the goal is stuck on first, it went on to
-- compute `spin` in each case and ran out of steps.

import Std (Bool, Nat)

def spin (n acc: Nat): Nat := match n with
  | 0 => acc
  | Succ m => spin m (acc + 1)

def pick (fast: Bool) (n: Nat): Nat := match fast with
  | True => n
  | False => spin n 0

type Answer = { status: Nat }

def ok: Answer := { status = 200 }

theorem neverCreated ∀ (fast: Bool) (made: ok.status = 201): pick fast 30000000 = 7 := cases

-- An `Int` on each side too.
theorem neverCreatedInt ∀ (fast: Bool) (made: ok.status.toInt = 201): pick fast 30000000 = 7 := cases

-- expect-error: E-TYPE-MISMATCH
-- `byComputing` proves an equation, so a conjunction of comparisons isn't
-- its job even when every number is known. The statement has no variables,
-- so the note points to `byDecision`, and in a record literal also says the
-- proof field can be left out.
type Shift = { start: Nat, finish: Nat, ok: start < finish ∧ finish ≤ 1440 }

def day: Shift := { start = 480, finish = 1080, ok = byComputing }

theorem early: 480 < 1080 ∧ 1080 ≤ 1440 := byComputing

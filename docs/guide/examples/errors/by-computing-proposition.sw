type Shift = { start: Nat, finish: Nat, ok: start < finish ∧ finish ≤ 1440 }

def day: Shift := { start = 480, finish = 1080, ok = byComputing }

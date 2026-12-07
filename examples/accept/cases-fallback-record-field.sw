-- `cases`' fallback splits a record variable the goal mentions only through
-- a field (`start.aim`, a projection with record eta), as it splits a
-- variable the goal mentions as itself (`aim` in `probeVar`) (SW-2000).
type Sub = { depth: Int, aim: Int }

def scale (aim: Int): (n: Nat) → Nat
  | Zero => 0
  | Succ k => scale aim k

theorem probeVar ∀ (aim: Int) (n: Nat): scale aim n = scale (aim + 0) n := cases

theorem probe ∀ (start: Sub) (n: Nat): scale start.aim n = scale (start.aim + 0) n := cases

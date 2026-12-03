type At: (Nat, Nat) → Type = | Mk01: At (0, 1)

-- p's halves known unequal to (0,1) only through p
def bad (p: (Nat, Nat)) (h: p.fst = 0) (v: At p): p.snd = 1 := match v with | Mk01 => byComputing

type At2: Nat → Nat → Type = | MkP (p: (Nat, Nat)): At2 p.fst p.snd

def bad2: At2 0 1 → Void
  | ()
theorem boom: Void := bad2 (MkP (0, 1))

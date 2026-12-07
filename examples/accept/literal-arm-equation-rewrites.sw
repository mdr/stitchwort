-- A literal arm's equation keeps its left side `kc 'a'`: only the text of a
-- type mismatch shows it computed (`1 = 1`), so it still rewrites a goal or
-- a hypothesis that mentions the call (SW-3241).
def kc: Char → Nat
  | 'a' => 1
  | _ => 0

def kn: Nat → Nat
  | 1 => 1
  | _ => 0

theorem charAtHyp ∀ (h: kc 'a' = 5): 1 = 5 := rewrite kc.eq1 at h then h

theorem numberAtGoal ∀ (h: 1 = 5): kn 1 = 5 := rewrite kn.eq1 then h

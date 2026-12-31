-- An arm with a condition and a `?` for its body has an equation, which says
-- what the condition is as any other arm's does (SW-3375).

def size: Nat → Nat
  | n if n > 1 => ?
  | _ => 0

theorem equations ∀ (n: Nat): n = n :=
  let whereItHolds := size.eq1
  let whereItFails := size.eq2
  ?

-- A type written in a refined guard's arm still has the condition in it
-- (`h3`), while the goal has `True` for it. The two agree once the literals
-- of `0 < 1` are settled, which a second try at the body does.
import Std (Bool, Char, Nat)

def pick (b: Bool): Nat := if b then 1 else 0

theorem written ∀ (n: Nat) (c: Char) (h2: 0 < pick (c == 'a')): 0 < 1 := match n with
  | 0 if g: c == 'a' =>
    let h3: 0 < pick (c == 'a') := h2
    let k: 0 < 1 := h3
    k
  | _ => byComputing

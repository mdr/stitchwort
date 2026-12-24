-- A tuple with a part that fails until the body is elaborated without the
-- types settled from the goal (`settle-from-expected-by-unfolding.sw`). That
-- way is first tried with the other parts left open; it passes, so the whole
-- body is elaborated from its start, and each part is in the proof (SW-8233).
import Std (Nat, Char)

ability Src (t: Type) where
  next: () → {Src t} t

def Ph (u: Type) (n: Nat): Prop := n = n

theorem ph ∀ (p: () → {Src t} a) (n: Nat): Ph t n := byComputing

def natSrc(): {Src Nat} Nat := Src.next()

theorem both ∀ (m: Nat) (small: m < 5): m < 6 ∧ Ph Char 0 ∧ 1 + 1 = 2 := (arithmetic, ph natSrc 0, byComputing)

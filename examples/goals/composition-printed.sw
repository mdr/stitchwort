-- A composition is shown as `g ∘ f` however it was written (`<<`, `>>` or
-- a call), and applied, as `(g ∘ f) x`.
import Std (Function)

def double (n: Nat): Nat := n * 2

def succ (n: Nat): Nat := n + 1

theorem shown ∀ (x: Nat)
    (h1: (succ >> double) x = 8)
    (h2: Function.compose succ double = succ << double)
    (h3: (double ∘ succ ∘ double) x = x):
    (double ∘ succ) x = 8 :=
  ?

-- A fact given to `arithmetic` through a `let`-bound lambda whose
-- parameter's type only the use says: `get x` is an application that uses
-- the `let`, so the `e.snd` its value left waiting is resumed there, as it
-- would be with the lambda written in place (D3819), and the fact reads
-- `x.snd * x.snd ≥ x.snd`, not a placeholder.

import Std (Nat)

theorem squareAtLeast ∀ (x: (Nat, Nat)) (sq: ∀ (n: Nat) => n * n ≥ n): x.snd * x.snd ≥ x.snd :=
  let get := e => e.snd
  arithmetic [sq (get x)]

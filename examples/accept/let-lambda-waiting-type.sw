-- A type written with a `let`-bound lambda whose parameter's type only
-- the type's own use says: `small x` resumes the comparison the `let`'s
-- value left waiting (D3819), so the type is `x < 3`, which `less` proves.

import Std (Nat)

theorem stillSmall ∀ (x: Nat) (less: x < 3): x < 3 :=
  let small := n => n < 3
  let asProp: small x := less
  asProp

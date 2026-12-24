-- expect-error: E-MATCH-MOTIVE
-- The `match` that cannot be generalised is the inner one, which renames `r`:
-- the outer one only carries `h` along, and isn't the one reported (SW-7730).
import Std (Option, Bool, Nat, List)

def f (b: Bool): Option Nat := if b then Some 1 else None

theorem hiddenInner ∀ (b k: Bool) (h0: (f b).isSome = True) (r0: (f k).isSome = True): 1 = 1 :=
  let h := h0
  let r := r0
  match f b, h with
    | Some x, h =>
      match f k, r with
        | Some y, renamed => byComputing
        | None, _ => byComputing
    | None, _ => byComputing

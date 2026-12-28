-- expect-error: E-REFL
-- A local definition that calls the one it is in is defined together with it,
-- so it doesn't compute while that one is checked: `byComputing` can't see
-- that `f 0` is `0`, and a note says why. The top-level theorem the note asks
-- for is in accept/local-def-calls-owner-theorem.sw.
import Std (Nat)

def r (n: Nat): Nat := match n with
  | Zero => Zero
  | Succ k =>
    def f (m: Nat): Nat := match m with
      | Zero => Zero
      | Succ _ => r k
    let ok: f 0 = 0 := byComputing
    f n

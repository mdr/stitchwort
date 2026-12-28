-- expect-error: E-REFL
-- `f` calls `r`, so it doesn't compute while `r` is checked, and the note
-- says so also where the side that calls it is a sum, `k + f 0`. A local
-- definition that calls nothing unfinished gets no such note: `g`.
import Std (Nat)

def r (n: Nat): Nat := match n with
  | Zero => Zero
  | Succ k =>
    def f (m: Nat): Nat := match m with
      | Zero => Zero
      | Succ _ => r k
    let ok: k + f 0 = k := byComputing
    f n

def s (n: Nat): Nat := match n with
  | Zero => Zero
  | Succ k =>
    def g (m: Nat): Nat := m + k
    let ok: k + g 0 = k := byComputing
    g n

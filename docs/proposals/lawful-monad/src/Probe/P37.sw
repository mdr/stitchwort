namespace Probe.P37

import Std (Ord, Option)

def c (x y: Nat): Ordering := Ord.compare x y

def half (n: Nat): Option Nat := if n % 2 == 0 then Some (n / 2) else None

def quarter (n: Nat): Option Nat :=
  let h <- half n
  half h

-- What a goal shows after unfolding a definition written with a method, and one written with `<-`.
theorem shownC ∀ (x y: Nat): c x y = Less := match c x y with | _ => ?

theorem shownArrow ∀ (n: Nat): quarter n = None := match half n with
  | None => ?
  | Some k => ?

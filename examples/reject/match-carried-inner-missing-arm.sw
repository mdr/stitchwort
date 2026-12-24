-- expect-error: E-NONEXHAUSTIVE
-- The `match` with the missing alternative is the inner one, on `k`: it gets
-- no note about `h`, which the outer one carries along (SW-7730).
import Std (Option, Bool)

def f (b: Bool): Option Nat := if b then Some 1 else None

def g (o: Option Nat): Nat := match o with
  | Some x => x
  | None => 0

type T = | A | B | C

def t (b: Bool): T := if b then A else B

theorem nested ∀ (b: Bool) (k: T) (h0: (f b).isSome = True): 1 = 1 :=
  let h := h0
  match f b, h with
    | Some x, h =>
      match k with
        | A => byComputing
        | B => byComputing
    | None, _ => byComputing

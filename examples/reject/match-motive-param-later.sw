-- expect-error: E-MATCH-MOTIVE
-- Pairs with reject/match-motive-param-annotated.sw: the same `match`, with
-- the lambda parameter `r`'s type an ordinary unknown until the later
-- argument `p` fixes it. The scrutinee holds that unknown; the `match`
-- waits for it, then generalises `q` as the annotated one does (D2090).
-- `One` is data, which is never taken out as a variable
-- (accept/match-motive-param-later.sw has a proof in its place).

import Std (List)

type P = { x: Nat }

type Tagged: Nat → Type = | One: Tagged 1

def one (m: Nat) (t: Tagged m): Bool → Nat
  | True => m
  | False => 0

def apply (f: a → Nat) (v: a): Nat := f v

-- Generalising `length [r]` (which is 1) makes `q`'s type ill-formed.
def later (b: Bool) (q: one 1 One b = 1) (p: P): Nat :=
  apply
    (r =>
      match List.length [r] with
        | Zero => 0
        | Succ k => k)
    p

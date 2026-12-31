-- expect-error: E-TERMINATION
-- Pairs with accept/termination-part-of-two-matches.sw: here too the `Zero`
-- passed on is what two matches took apart, but nothing gets smaller.

-- It is `n` itself, and a part of `p`, but it isn't passed in `p`'s place.
def same (n: Nat) (p: (Nat, Nat)): Nat := match n with
  | Succ m => 0
  | Zero =>
    match p with
      | (Succ _, _) => 0
      | (Zero, _) => same Zero p

-- `Succ Zero` is `n` itself.
def rebuilt (n: Nat) (p: (Nat, Nat)): Nat := match n with
  | Zero => 0
  | Succ (Succ m) => 0
  | Succ Zero =>
    match p with
      | (Succ _, _) => 0
      | (Zero, _) => rebuilt (Succ Zero) p

-- `turn 1 0` calls `turn 0 1`, which calls `turn 1 0`: each call makes one
-- argument smaller and the other larger.
def turn (n p: Nat): Nat := match n, p with
  | Succ Zero, Zero => turn Zero (Succ Zero)
  | Zero, Succ Zero => turn (Succ Zero) Zero
  | _, _ => 0

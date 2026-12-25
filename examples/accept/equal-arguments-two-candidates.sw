-- `byFacts` has two ways to `p m`. The first needs `picked ?xs n = Some m`
-- from `ran`, which holds only by the calls' equal arguments
-- (equal-arguments-call-computes-past.sw); the search takes the second, and
-- keeps the terms it had before equal arguments were tried (SW-8337).

def refusal (xs: List Nat): Option Nat := if xs.any (x => x == 0) then Some 0 else None

def settle (n: Nat): Option Nat := match n with
  | 0 => None
  | Succ k => Some k

def picked (xs: List Nat) (n: Nat): Option Nat := match refusal xs with
  | Some x => Some x
  | None => settle n

theorem searched ∀ (p: Nat → Prop) (n m: Nat)
    (first: ∀ (xs: List Nat) (k: Nat) => picked xs n = Some k → p k) (second: ∀ (k: Nat) => settle n = Some k → p k)
    (ran: picked [1, 2] n = Some m):
    p m :=
  byFacts

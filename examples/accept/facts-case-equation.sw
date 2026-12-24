-- `cases … then byFacts` uses what the case says, `p n = False`, as a
-- premise of a rule in scope or a listed lemma (SW-8265).

theorem named ∀ (p: Nat → Bool) (q: Nat → Prop) (n: Nat)
    (lemma: ∀ (m: Nat) => p m = False → q m) (other: p n = True → q n):
    q n :=
  let b := p n
  cases b then byFacts

theorem unnamed ∀ (p: Nat → Bool) (q: Nat → Prop) (n: Nat)
    (lemma: ∀ (m: Nat) => p m = False → q m) (always: ∀ (m: Nat) => p m = True → q m):
    (if p n then q n else q n) :=
  cases then byFacts

def save (n: Nat): Result Nat Text := if n <= 5 then Ok (n + 1) else Err "too large"

def saved (n: Nat): Nat := match save n with
  | Ok k => k
  | Err _ => 0

theorem saveSmall ∀ (n after: Nat) (saved: save n = Ok after): after ≤ 6 := cases then arithmetic

-- A lemma about what a call gave, where the call is one of the values split.
theorem listed ∀ (n: Nat): saved n ≤ 6 :=
  let saving := save n
  cases saving then byFacts [saveSmall]

-- Inside another `cases`' `t`, which has its own last try.
theorem nested ∀ (p: Nat → Bool) (q: Nat → Prop) (c: Bool) (n: Nat)
    (lemma: ∀ (m: Nat) => p m = False → q m) (other: p n = True → q n):
    (if c then q n else q n) :=
  let b := p n
  cases c then (cases b then byFacts)

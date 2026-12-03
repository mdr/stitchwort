-- A function left as `_`, where a later argument's type applies it to a
-- variable in scope and to a bound one: `cheap` is `∀ (other: Nat) => ?cost
-- key other ≤ bound`, and `lessAtMost key` says `less key other ≤ key`. The
-- `_` could be `a b => less a b` or `a b => less key b`; it is the first,
-- every occurrence of `key` read as the argument, so the conclusion is about
-- `less` itself (SW-5770).

def less (a b: Nat): Nat := a - b

def total (cost: Nat → Nat → Nat) (keys: List Nat): Nat := match keys with
  | [] => 0
  | [key, ..rest] => cost key 0 + total cost rest

theorem lessAtMost ∀ (a b: Nat): less a b ≤ a := arithmetic []

theorem totalOne ∀ (key: Nat) (cost: Nat → Nat → Nat) (bound: Nat)
    (cheap: ∀ (other: Nat) => cost key other ≤ bound):
    total cost [key] ≤ bound :=
  arithmetic [cheap 0]

theorem lessTotal ∀ (key: Nat): total less [key] ≤ key := totalOne key _ key (lessAtMost key)

-- With two keys in scope, each given as an argument.
theorem pairBound ∀ (x y: Nat) (cost: Nat → Nat → Nat) (bound: Nat) (cheap: cost x y ≤ bound): cost x y ≤ bound := cheap

theorem lessPair ∀ (x y: Nat): less x y ≤ x := pairBound x y _ x (lessAtMost x y)

-- Applied to that variable twice, it is still found where the other side is
-- a call ending with the same arguments: the function called.
theorem onDiagonal ∀ (key: Nat) (cost: Nat → Nat → Nat) (bound: Nat)
    (cheap: cost key key ≤ bound):
    cost key key ≤ bound :=
  cheap

theorem lessSelf ∀ (key: Nat): less key key ≤ key := onDiagonal key _ key (lessAtMost key key)

-- The keys needn't be the call's last arguments: no function is simply
-- named there, and it is `a b => cost3 a b 7`.
def cost3 (a b c: Nat): Nat := match a with
  | Zero => b + c
  | Succ k => cost3 k b c + 1

theorem cost3Bound ∀ (a b: Nat): cost3 a b 7 ≤ cost3 a b 7 := arithmetic []

theorem atZero ∀ (key: Nat) (cost: Nat → Nat → Nat)
    (cheap: ∀ (other: Nat) => cost key other ≤ cost key other):
    cost 0 1 = cost 0 1 :=
  byComputing

theorem keysNotLast ∀ (key: Nat): cost3 0 1 7 = cost3 0 1 7 := atZero key _ (cost3Bound key)

-- `cases … then ?` lists what the case says, `_: p n` in the first (SW-8265).
theorem hole ∀ (p: Nat → Bool) (q: Nat → Prop) (n: Nat): q n :=
  let b := p n
  cases b then ?

-- Not for a variable, whose value stands in its place.
theorem variable ∀ (x: Option Nat) (q: Option Nat → Prop): q x := cases x then ?

-- A variable the case's equation mentions is listed too.
theorem call ∀ (find: Nat → Option Nat) (q: Nat → Prop) (n: Nat): q n :=
  let found := find n
  cases found then ?

-- match-refinement.md R2 under `cases then t`: `t` is checked at the root
-- and again at each split. At the root the `Succ _` arm fails even with
-- the hidden equation `g n = Succ _` (`pick b` is unknown); at each leaf,
-- where `pick b` computes to `1`, it needs that equation and checks. What
-- the `match` learnt at the root doesn't carry over to the leaves, whose
-- goals differ. The root's attempt is undone, with its warning that the
-- `match` didn't find `g n` in the goal.
def pick (b: Bool): Nat := match b with
  | True => 1
  | False => 1

theorem below ∀ (a c: Nat) (h: a ≤ c): a ≤ c := h

theorem leafNeeds ∀ (b: Bool) (g: Nat → Nat) (n: Nat): pick b ≤ pick b :=
  cases then (match g n with
    | 0 => arithmetic
    | Succ _ =>
      (match below (pick b) (g n) arithmetic with
        | _ => arithmetic))

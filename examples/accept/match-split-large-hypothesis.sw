-- A `match` on a test that a hypothesis's call makes (`newly.isEmpty` in
-- `drop`), where that hypothesis computes, in full, to a few hundred
-- thousand nodes: maps and sets are quotients, and an insert unfolds into
-- the proofs that it respects them. The `match` finds the test with
-- `drop` opened one step and refines the hypothesis so, rather than as it
-- computes in full (SW-6314: 111 M steps before, 15 M after). And
-- `arithmetic` over facts that share a large stuck call takes it as one
-- atom without computing it again for each fact (5.4 M steps before,
-- 0.8 M after). `crates/driver/tests/library/match_split_cost.rs` guards
-- both.
import Std (Map, Nat, Option, Set)

def drop (m: Map Nat (Set Nat)) (key: Nat) (newly removed all: Set Nat): Option (Map Nat (Set Nat)) :=
  if newly.isEmpty then Some m
  else if removed.size + newly.size == all.size then None
  else
    let gone := removed ∪ newly
    Some (m.insert key (if gone.size * 2 >= all.size then all.difference gone else gone))

theorem dropShape ∀ (m next: Map Nat (Set Nat)) (key: Nat) (newly removed all: Set Nat)
    (dropping: drop m key newly removed all = Some next):
    next = m ∨ ∃ (kept: Set Nat) => next = m.insert key kept :=
  match e: newly.isEmpty with
    | True => Inl (Option.someInjective dropping).flipped
    | False =>
      match s: removed.size + newly.size == all.size with
        | False =>
          let gone := removed ∪ newly
          Inr (if gone.size * 2 >= all.size then all.difference gone else gone, (Option.someInjective dropping).flipped)

theorem dropSizes ∀ (m: Map Nat (Set Nat)) (key: Nat) (s: Set Nat) (a b c: Nat)
    (first: (m.insert key (s ∪ s)).size = a)
    (second: (m.insert key (s ∪ s)).size + 1 = b)
    (third: c = (m.insert key (s ∪ s)).size + 2):
    a + 2 = c ∧ b + 1 = c :=
  Both (arithmetic [first, third]) (arithmetic [second, third])

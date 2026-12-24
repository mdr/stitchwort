-- A `?` after `then` is reported, though the facts of its case contradict
-- each other once `Some 1` is put in for `g n` (SW-8050).
theorem hole ∀ (g: Nat → Option Nat) (n: Nat) (known: g n = Some 1) (fact: (g n).isNone = True): n = 5 := cases then ?

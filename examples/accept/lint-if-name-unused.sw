-- expect-warning: L-IF-NAME-UNUSED
-- An `if h: cond then … else …` whose `h` neither branch mentions needs no
-- name: `if cond then … else …` is the same test. The lint `if-name-unused`
-- (a hint) says so, and its fix drops `h:`. A tactic that reads the facts in
-- scope, as `byFacts` does, reads the condition with or without a name.
import Std (Nat)

def larger (a b: Nat): Nat := if h: a < b then b else a

def clamp (n limit: Nat): Nat := if over: limit < n then limit else n

-- An `if` line of a block is flagged the same way: `h:` is underlined, not
-- the lines below it.
theorem zeroOrPositive ∀ (n: Nat): n = 0 ∨ n > 0 :=
  if h: n = 0 then Inl arithmetic
  Inr arithmetic

theorem eitherWay ∀ (p: Prop) (n: Nat) (zero: n = 0 → p) (other: n ≠ 0 → p): p := if h: n = 0 then byFacts else byFacts

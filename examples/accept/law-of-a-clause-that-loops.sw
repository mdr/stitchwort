-- The law of a handler's clause that hands `resume` to a loop. What it leaves
-- has nothing to perform, moved to other abilities on one side and not on the
-- other, which doesn't compute: `byComputing` uses the library's equation,
-- `Effect.translateNoOp`, by which such a program is its result (SW-9364).
import Std (Effect, List, Nat)

ability Choose where
  pick: List Nat → {Choose} Nat

def answers (prog: () → {Choose} a): List a :=
  handle prog() with
    | return answer => [answer]
    | pick options, resume => options.flatMap resume

theorem picksEach ∀ (options: List Nat) (rest: Nat → {Choose} a):
    answers (() => rest (Choose.pick options)) = options.flatMap (option => answers (() => rest option)) :=
  byComputing

-- In several places at once.
theorem picksEachOfTwo ∀ (options others: List Nat) (rest other: Nat → {Choose} a):
    answers (() => rest (Choose.pick options)) ++ answers (() => other (Choose.pick others))
      = options.flatMap (option => answers (() => rest option))
        ++ others.flatMap (option => answers (() => other option)) :=
  byComputing

-- After a `rewrite` without `then`, which ends with `byComputing`.
theorem picksEachOfThese ∀ (options these: List Nat)
    (same: these = options) (rest: Nat → {Choose} a):
    answers (() => rest (Choose.pick these)) = options.flatMap (option => answers (() => rest option)) :=
  rewrite same

-- By hand.
theorem picksEachRewritten ∀ (options: List Nat) (rest: Nat → {Choose} a):
    answers (() => rest (Choose.pick options)) = options.flatMap (option => answers (() => rest option)) :=
  rewrite Effect.translateNoOp

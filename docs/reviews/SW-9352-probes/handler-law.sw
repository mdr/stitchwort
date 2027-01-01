-- The law of a handler clause that hands `resume` to a list function: picking
-- from some options gives the answers of each option in turn.
import Std (Effect, List)

ability Choose where
  pick: List Nat → {Choose} Nat

def answers (prog: () → {Choose} a): List a :=
  handle prog() with
    | return answer => [answer]
    | pick options, resume => options.flatMap resume

-- Refused: both sides print the same.
theorem law ∀ (options: List Nat) (rest: Nat → {Choose} a):
    answers (() => rest (Choose.pick options)) = options.flatMap (y => answers (() => rest y)) :=
  byComputing

-- The proof that works. The message names neither step.
theorem lawProved ∀ (options: List Nat) (rest: Nat → {Choose} a):
    answers (() => rest (Choose.pick options)) = options.flatMap (y => answers (() => rest y)) :=
  List.flatMapCong _ _ _ (y => rewrite Effect.translateNoOp _)

-- Another: `resume` called twice, outside any library function.
import Std (List)
ability Coin where
  flip: () → {Coin} Bool

def answers (prog: () → {Coin} a): List a :=
  handle prog() with
    | return x => [x]
    | flip (), resume => resume True ++ resume False

theorem law ∀ (rest: Bool → {Coin} a):
    answers (() => rest (Coin.flip ())) = answers (() => rest True) ++ answers (() => rest False) :=
  byComputing

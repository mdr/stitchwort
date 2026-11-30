namespace Probe.P41

import Std (Eq, List, Option)
import Probe.Monad (Monad, optionMonad, listMonad)

def traverse [f: Type → Type] [a b: Type] (m: Monad f) (g: a → f b): List a → f (List b)
  | [] => m.pure []
  | [x, ..rest] => m.flatMap (g x) (y => m.flatMap (traverse m g rest) (ys => m.pure [y, ..ys]))

--| Proved once, for every lawful monad, by induction on the list and the left
--| identity law: traversing with `pure` gives the list back.
theorem traversePure ∀ [f: Type → Type] [a: Type]
    (m: Monad f) (xs: List a):
    traverse m (x => m.pure x) xs = m.pure xs :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      calc traverse m (x => m.pure x) [x, ..rest]
        _ = m.flatMap (traverse m (x => m.pure x) rest) (ys => m.pure [x, ..ys]) :=
          m.pureFlatMap x (y => m.flatMap (traverse m (x => m.pure x) rest) (ys => m.pure [y, ..ys]))
        _ = m.flatMap (m.pure rest) (ys => m.pure [x, ..ys]) :=
          Eq.cong (r => m.flatMap r (ys => m.pure [x, ..ys])) (traversePure m rest)
        _ = m.pure [x, ..rest] := m.pureFlatMap rest (ys => m.pure [x, ..ys])

--| The generic fact at `Option`, stated with the instance's own constructor.
theorem traverseSome ∀ (xs: List Nat): traverse optionMonad (x => Some x) xs = Some xs := traversePure optionMonad xs

--| And at `List`.
theorem traverseSingleton ∀ (xs: List Nat): traverse listMonad (x => [x]) xs = [xs] := traversePure listMonad xs

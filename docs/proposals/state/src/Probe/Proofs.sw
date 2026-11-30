namespace Probe.Proofs
import Std (List, Eq)
import Probe.St (State, runThen, runMap)

--| A map in `State` keeps the list's length, whatever `f` does to the state.
theorem mapLength ∀ (f: a → {State s} b) (xs: List a) (init: s):
    (State.run init (() => xs.map f)).fst.length = xs.length :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite runThen (() => f x) (y => [y, ..rest.map f]) init,
          runMap
            (() => rest.map f)
            (ys => [(State.run init (() => f x)).fst, ..ys])
            (State.run init (() => f x)).snd then
        Eq.cong Succ (mapLength f rest (State.run init (() => f x)).snd)

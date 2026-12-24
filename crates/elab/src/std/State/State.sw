--| `State`: a computation that reads and changes one value as it runs, as
--| `State` does in Haskell and Koka. Code says `State.get ()`, `State.put x`
--| or `State.modify f` wherever it needs the current value, and the handler
--| outside ([`State.run`]) starts it from an initial value and hands back
--| the final one: a counter, a set of things already seen, a seed.
--|
--|   import Std (State)
--|
--|   def tick: () → {State Nat} Nat :=
--|     () =>
--|       let n := State.get ()
--|       State.put (n + 1)
--|       n
--|
--|   test "two ticks from 5" := State.run 5 (() => (tick (); tick ())) == (7, 6)
--|
--| Its use is code that does something else (a `map`, a `filter`, a parse)
--| and also counts or remembers along the way: `xs.filter firstSight`
--| with the seen-set as the state, instead of a fold with a pair.
--|
--| The pairs the handlers return put the final state first and the result
--| second, as [`Emit.fold`] does (folded value, result) and as
--| [`Emit.toList`] and [`IO.simulate`] do (what the handler collected, then
--| the result). This is the orchestrator's call (SW-5278); Haskell's
--| `runState` has them the other way round.
--|
--| A row holds one `State` of one state type. Two states of the same type
--| in one computation aren't two variables: the inner handler answers every
--| operation. Which state survives a failure depends on the order of the
--| handlers, as for `Each` and `Emit`: with `Fail.toResult` inside
--| `State.run`, the state as the failure found it is kept; with
--| `Fail.toResult` outside, it is lost.
--|
--| Proofs about a stateful computation turn the handler into plain
--| functions: [`State.putGet`], [`State.modifyGet`] and [`State.runPure`]
--| say what `run` does to one operation, and [`State.runThen`] says that
--| running `t` and then `k` is running `t`, then running `k` from the state
--| `t` left.

import Effect.AlwaysTreeOf (AlwaysCall)

--| The operations. `modify` is an operation of its own rather than
--| `put (f (get ()))`: the handler applies `f` to the state it holds, so
--| no copy of the state is alive in the computation while it changes, and a
--| unique array or map in the state is updated in place.
-- (docs/proposals/state-ability.md)
ability State (s: Type) where
  get: () → {State s} s
  put: s → {State s} ()
  modify: (s → s) → {State s} ()

--| Runs `prog` from `init`: the final state and the result, in that order
--| (see the top of the file). Other abilities in `prog`'s row pass through.
def State.run (init: s) (prog: () → {State s | e} a): {e} Pair s a :=
  let go: s → {e} Pair s a :=
    handle prog() with
      | return x => st => (st, x)
      | State.get u, k => st => k st st
      | State.put st2, k => st => k () st2
      | State.modify f, k => st =>
        let next := f st
        k () next
  go init

--| Only the result: runs `prog` from `init` and forgets the final state.
def State.eval (init: s) (prog: () → {State s | e} a): {e} a := (State.run init prog).snd

--| Only the final state, for a computation run for what it does to it.
def State.exec (init: s) (prog: () → {State s | e} a): {e} s := (State.run init prog).fst

--| Reads the state through `f`: `State.gets .size`.
def State.gets (f: s → a): {State s} a := f (State.get ())

--| Reads the state, and replaces it, in one step: `f` returns the result and
--| the next state.
def State.update (f: s → Pair a s): {State s} a :=
  let (x, next) := f (State.get ())
  State.put next
  x

-- The lemmas: a handled computation is a function on the state.

--| A computation that touches no state returns it unchanged.
theorem State.runPure ∀ (v: a) (init: s): State.run init (() => v) = (init, v) := byComputing

--| `get` returns the state and leaves it.
theorem State.getPure ∀ (init: s): State.run init (() => State.get ()) = (init, init) := byComputing

--| What was put is what is read, and what is left.
theorem State.putGet ∀ (x init: s): State.run init (() => (State.put x; State.get ())) = (x, x) := byComputing

--| What `modify f` leaves is `f` of the state, and `get` reads it.
theorem State.modifyGet ∀ (f: s → s) (init: s):
    State.run init (() => (State.modify f; State.get ())) = (f init, f init) :=
  byComputing

--| The second `put` wins.
theorem State.putPut ∀ (x y init: s):
    State.run init (() => (State.put x; State.put y)) = State.run init (() => State.put y) :=
  byComputing

--| `update f` runs `f` on the state: its result, and its next state.
theorem State.updateRun ∀ (f: s → Pair a s) (init: s):
    State.run init (() => State.update f) = ((f init).snd, (f init).fst) :=
  byComputing

--| Sequencing: running `t` and then `k` is running `t`, then running `k`
--| from the state `t` left, given that `t` ends in every branch (its tree).
--| By induction on that tree.
theorem State.runThenTree ∀ (t: () → {State s} a)
    (tree: Effect.AlwaysTree (x => Unit) (t ()))
    (k: a → {State s} b) (init: s):
    State.run init (() => k (t ())) = (let (mid, x) := State.run init t; State.run mid (() => k x)) :=
  match reify t with
    | return x => byComputing
    | State.get u, q =>
      match tree with
        | AlwaysCall later => State.runThenTree (() => q init) (later init) k init
    | State.put v, q =>
      match tree with
        | AlwaysCall later => State.runThenTree (() => q ()) (later ()) k v
    | State.modify f, q =>
      match tree with
        | AlwaysCall later => State.runThenTree (() => q ()) (later ()) k (f init)

--| The sequencing law for every `t`.
theorem State.runThen ∀ (t: () → {State s} a) (k: a → {State s} b) (init: s):
    State.run init (() => k (t ())) = (let (mid, x) := State.run init t; State.run mid (() => k x)) :=
  State.runThenTree t (Effect.Always.tree (x => Unit) (t ()) (Effect.alwaysUnit (t ()))) k init

--| A pure step after `t` changes only the result.
theorem State.runMap ∀ (t: () → {State s} a) (g: a → b) (init: s):
    State.run init (() => g (t ())) = ((State.run init t).fst, g (State.run init t).snd) :=
  rewrite State.runThen t (x => g x) init

--| A `map` with a stateful callback keeps the list's length, whatever the
--| callback does to the state.
theorem State.mapLength ∀ (f: a → {State s} b) (xs: List a) (init: s):
    (State.run init (() => xs.map f)).snd.length = xs.length :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite State.runThen (() => f x) (y => [y, ..rest.map f]) init,
          State.runMap
            (() => rest.map f)
            (ys => [(State.run init (() => f x)).snd, ..ys])
            (State.run init (() => f x)).fst then
        Eq.cong Succ (State.mapLength f rest (State.run init (() => f x)).fst)

test "run gives the final state, then the result" :=
  State.run 5 (() => (State.update (n => (n, n + 1)); State.update (n => (n, n + 1)))) == (7, 6)
test "eval is the result" := State.eval 5 (() => (State.update (n => (n, n + 1)); State.update (n => (n, n + 1)))) == 6
test "exec is the final state" :=
  State.exec 5 (() => (State.update (n => (n, n + 1)); State.update (n => (n, n + 1)))) == 7
test "gets and update" :=
  State.run [1, 2] (() => (State.gets .length, State.update (xs => (xs.length, [0, ..xs])))) == ([0, 1, 2], (2, 2))
test "modify counts the evens" :=
  State.exec 0 (() => [1, 2, 4, 5, 6].forEach (x => if x % 2 == 0 then State.modify (n => n + 1) else ())) == 3
test "same type nested: the inner handler answers" :=
  State.run 1 (() => State.run 2 (() => (State.put 9; State.get ()))) == (1, (9, 9))

test "fail outside state: the state is lost" :=
  Fail.toResult (() => State.run 0 (() => (State.modify (n => n + 1); Fail.ensure False "stop")))
    == (Err "stop": Result (Pair Nat ()) Text)
test "fail inside state: the state is kept" :=
  State.run 0 (() => Fail.toResult (() => (State.modify (n => n + 1); Fail.ensure False "stop")))
    == (1, (Err "stop": Result () Text))
test "a stateful map" :=
  State.run 1 (() => ["a", "b"].map (line => "${State.update (n => (n, n + 1))}: ${line}")) == (3, ["1: a", "2: b"])
test "no failure, state outside" :=
  Fail.toResult (() => State.run 0 (() => (State.modify (n => n + 1); Fail.ensure True "stop")))
    == (Ok (1, ()): Result (Pair Nat ()) Text)
test "no failure, fail outside" :=
  State.run 0 (() => Fail.toResult (() => (State.modify (n => n + 1); Fail.ensure True "stop")))
    == (1, (Ok (): Result () Text))

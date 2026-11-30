namespace Probe.St
import Std (Effect, Fail)
import Std.Effect.AlwaysTreeOf (AlwaysDone, AlwaysCall)

ability State (s: Type) where
  get: () → {State s} s
  put: s → {State s} ()

def State.modify (f: s → s): {State s} () := State.put (f (State.get()))

--| Runs `prog` from `init`: its result and the final state.
def State.run (init: s) (prog: () → {State s | e} a): {e} Pair a s :=
  let go: s → {e} Pair a s :=
    handle prog() with
      | return x => st => (x, st)
      | State.get u, k => st => k st st
      | State.put st2, k => st => k () st2
  go init

def State.eval (init: s) (prog: () → {State s | e} a): {e} a := (State.run init prog).fst

def tick(): {State Nat} Nat :=
  let n := State.get()
  State.put (n + 1)
  n

test "tick twice" := State.run 5 (() => (tick(); tick())) == (6, 7)

theorem putGet ∀ (x init: s): State.run init (() => (State.put x; State.get())) = (x, x) := byComputing

theorem getPure ∀ (init: s): State.run init (() => State.get()) = (init, init) := byComputing

theorem runPure ∀ (v: a) (init: s): State.run init (() => v) = (v, init) := byComputing

--| Sequencing: run `t`, then `k` from the state `t` left.
theorem runThenTree ∀ (t: () → {State s} a)
    (tree: Effect.AlwaysTree (x => Unit) (t ()))
    (k: a → {State s} b) (init: s):
    State.run init (() => k (t ())) = (let (x, mid) := State.run init t; State.run mid (() => k x)) :=
  match reify t with
    | return x => byComputing
    | State.get u, q =>
      match tree with
        | AlwaysCall later => runThenTree (() => q init) (later init) k init
    | State.put v, q =>
      match tree with
        | AlwaysCall later => runThenTree (() => q ()) (later ()) k v

--| The same, with the tree found for any computation.
theorem runThen ∀ (t: () → {State s} a) (k: a → {State s} b) (init: s):
    State.run init (() => k (t ())) = (let (x, mid) := State.run init t; State.run mid (() => k x)) :=
  runThenTree t (Effect.Always.tree (x => Unit) (t ()) (Effect.alwaysUnit (t ()))) k init

-- counting the evens with a fold, the hand-written way, and with State
def countEvens (xs: List Nat): Nat := xs.foldLeft 0 (n x => if x % 2 == 0 then n + 1 else n)

def countEvensS (xs: List Nat): Nat := State.eval 0 (() =>
  xs.forEach (x => if x % 2 == 0 then State.modify (n => n + 1) else ())
  State.get())

test "evens" := countEvensS [1, 2, 4, 5, 6] == countEvens [1, 2, 4, 5, 6]

-- Two states of the same type: the inner handler answers.
def same(): {State Nat} Nat :=
  State.put 9
  State.get()

test "same type: inner wins" := State.run 1 (() => State.run 2 same) == ((9, 9), 1)

-- Fail inside State: the state survives the failure.
def bump (fails: Bool): {State Nat, Fail} () :=
  State.modify (n => n + 1)
  Fail.ensure (!fails) "stop"

test "fail inside run: state kept" := State.run 0 (() => Fail.toResult (() => bump True)) == (Err "stop", 1)
test "fail outside run: state lost" := Fail.toResult (() => State.run 0 (() => bump True)) == Err "stop"
test "no failure" := Fail.toResult (() => State.run 0 (() => bump False)) == Ok ((), 1)

--| A pure step after `t` changes only the result.
theorem runMap ∀ (t: () → {State s} a) (g: a → b) (init: s):
    State.run init (() => g (t ())) = ((g (State.run init t).fst), (State.run init t).snd) :=
  rewrite runThen t (x => g x) init

def State.update (f: s → Pair a s): {State s} a :=
  let (x, next) := f (State.get())
  State.put next
  x

def State.gets (f: s → a): {State s} a := f (State.get())

theorem putPut ∀ (x y init: s):
    State.run init (() => (State.put x; State.put y)) = State.run init (() => State.put y) :=
  byComputing

theorem getGet ∀ (init: s):
    State.run init (() => (State.get(), State.get())) = State.run init (() => (let x := State.get(); (x, x))) :=
  byComputing

theorem updateRun ∀ (f: s → Pair a s) (init: s): State.run init (() => State.update f) = ((f init).fst, (f init).snd) :=
  byComputing

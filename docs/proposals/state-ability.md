# A `State` ability

**Status:** design note, 30 November 2026 (SW-5265); built as `Std.State` (SW-5278, see "As built"). Asked
for by Matt the same day: "a state ability, where you can read, write
state as part of your capabilities", looked at separately from an `Emit`
ability (SW-5266).

Every Stitchwort example below was checked with `target/release/stitchwort`
on `main` at `81e7ff786`, in a probe project (the files are listed at the
end). Claims about other languages cite the source they were checked
against; anything not checked says so.

## In short

- **The problem.** Code sometimes needs a value that changes as it runs: a
  counter, a set of things already seen, a random seed. Today it is
  passed in and handed back by hand (`foldLeft` with a pair, functions
  returning `(result, newState)`), or written as a one-off ability with
  its own handler, as the roguelike's `Random` and the guide's `Counter`
  are.
- **The change.** A `Std.State` ability: `get`, `put` and `modify`, a
  handler `State.run init prog` giving the result and the final state, and
  `State.eval` giving just the result, with the laws that let proofs
  forget the handler (`run (put x; get) = (x, x)` and a sequencing law).
  No language change: every part of it already checks today, written as an
  ordinary std file.
- **What it should do.** Make the few hand-threaded sites read as what
  they mean (a dedupe becomes a `filter`), give the guide a std ability
  for its "mutable variable" example, and give later abilities (a std
  `Random`, `Emit`) a model to copy. The repo has few such sites
  (about 6 to 10 that clearly gain, below), so the benefit is modest.
- **Recommendation:** build the small std version (about an hour of lane
  time, by the `Each` lane's cost); don't add `let mut` sugar or labelled
  states now.

## 1. How other languages do it

Sources were fetched and read on 30 November 2026, mostly by a research
subagent that grepped each page's full text. Where something couldn't be
found, it says "not checked". The per-language detail is short. What
matters for Stitchwort is in the summary at the end of this section.

**Koka.** The book's example is `effect state<a> { fun get() : a; fun
set(x : a) : () }`. A handler keeps the value in a local `var` and
answers `get` and `set` from it. The handler returns only the result. A
variant with `return(x) (x, st)` also returns the final state.
([Koka book, "A State Effect"](https://koka-lang.github.io/koka/doc/book.html))

- **Local variables.** `var x := 1` and `x := …` are local mutable
  variables, backed by a state handler "which ensures that the state has
  the proper semantics even if resuming multiple times". They are not
  first-class: a `var` can't be passed as an argument or outlive its scope.
- **References.** First-class `ref` cells live in a heap `h`, with
  effects `alloc<h>`, `read<h>` and `write<h>` (together `st<h>`). These
  effects are discharged as in Haskell's `runST` when `h` doesn't escape
  (same book, §3.2.5).
- **Duplicate effects.** Koka "allows duplicate effect labels" in a row.
  The innermost handler answers, and `mask<eff>` skips it (same book,
  "Masking Effects").
- **Performance.** Xie and Leijen (ICFP 2021) run a *tail-resumptive*
  clause, one of the form `k e`, in place, with no continuation
  captured. They note that practical state uses a parameterised or
  built-in handler, both tail-resumptive, while the monadic `get ↦ λk.
  λy. k y y` is not. On a 200-million-operation counter, Koka with this
  optimisation matched OCaml 5.
  ([Generalized evidence passing](https://www.microsoft.com/en-us/research/uploads/prod/2021/08/genev-icfp21.pdf))
- **Reuse.** Perceus reference counting lets functional updates of unique
  data happen in place ("functional but in place", book §3.5).
- **Proofs.** No Koka-specific laws were found (not checked further).

**Eff and OCaml 5.** In Bauer and Pretnar's Eff, the state handler turns
the computation into a function of the state: `val y -> (fun s -> y) |
lookup () k -> (fun s -> k s s) | update s' k -> (fun s -> k () s')`,
applied to the initial value.
([Programming with algebraic effects and handlers](https://arxiv.org/abs/1203.1539))

- The paper calls this handler "impractical" and prefers *resources*: each
  `new ref` is a separate instance carrying its own state. So two states
  are two instance values.
- The paper also shows the order of handlers deciding whether state is
  restored on backtracking.
- OCaml 5's effects chapter has no state example. Its continuations are
  one-shot: "OCaml does not support multi-shot continuations".
  ([OCaml manual, effects](https://ocaml.org/manual/5.3/effects.html))

**Unison.** `ability Store a where get : {Store a} a; put : a ->{Store
a} ()`
([user-defined abilities](https://www.unison-lang.org/docs/language-reference/user-defined-abilities)).

- **Handler.** The reference's handler passes the state in its own
  recursive calls and returns only the result.
  ([abilities and handlers](https://unison-lang.org/docs/language-reference/abilities-and-ability-handlers/))
- **Final state.** A key-value-store example's handler returns `(r, Map a
  b)`, that is, with the final state.
  ([writing abilities](https://www.unison-lang.org/docs/fundamentals/abilities/writing-abilities))
- **Not checked.** No way to label two states, no performance notes, and
  the exact library handler names were not found.

**Haskell.** `StateT s m a` wraps `s -> m (a, s)`. `runStateT` returns
the result and the final state, and `evalStateT` and `execStateT` each
return one of them.
([transformers](https://hackage.haskell.org/package/transformers/docs/Control-Monad-Trans-State-Strict.html))

- **mtl.** `MonadState s m | m -> s` has `get`, `put` and `state :: (s ->
  (a, s)) -> m a`. The functional dependency allows one state type per
  monad.
  ([mtl](https://hackage.haskell.org/package/mtl/docs/Control-Monad-State-Class.html))
- **Effect libraries.** They offer `runState`, `evalState` and
  `execState`.
- **effectful.** Its static `State` keeps the value in a strict mutable
  cell, so updates happen in place. Unlike `StateT`, it keeps updates made
  before an exception was caught. `Effectful.Labeled` lets two states of
  the same type be told apart.
  ([effectful State](https://hackage.haskell.org/package/effectful-core/docs/Effectful-State-Static-Local.html),
  [Labeled](https://hackage.haskell.org/package/effectful-core/docs/Effectful-Labeled.html))
- **polysemy.** `Tagged` does the same job as `Labeled`.
  ([Polysemy.Tagged](https://hackage.haskell.org/package/polysemy/docs/Polysemy-Tagged.html))
- **fused-effects.** It documents laws such as `runState s get = pure (s,
  s)`.
  ([fused-effects](https://hackage.haskell.org/package/fused-effects/docs/Control-Carrier-State-Strict.html))

**Lean 4.** `StateT σ m α := σ → m (α × σ)`, and `StateM σ := StateT σ
Id`.
([Init/Control/State.lean](https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Control/State.lean))

- **Several states.** `getThe σ` and `modifyThe σ` choose a state by its
  type.
- **`modifyGet`.** `MonadStateOf` has `modifyGet : (σ → α × σ) → m α`,
  documented as "equivalent to `do let (a, s) := f (← get); set s; pure
  a`. However, using `modifyGet` may lead to higher performance because
  it doesn't add a new reference to the state value. Additional
  references can inhibit in-place updates of data."
  ([Init/Prelude.lean](https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Prelude.lean))
- **`let mut` and `for`.** These are translated to a `StateT` layer.
  "do unchained" (Ullrich and de Moura, ICFP 2022) proves the translation
  correct with `@[simp]` laws such as `StateT.run' (set s' >>= f) s =
  StateT.run' (f ()) s'`. It later moved `for` to a continuation-passing
  `StateT` to avoid allocating pairs. ([do.pdf](https://lean-lang.org/papers/do.pdf))
- **In-place updates.** Arrays are updated in place when the reference is
  unique, by reference counting ("Counting immutable beans",
  [arXiv 1908.05647](https://arxiv.org/pdf/1908.05647)).
- **Proofs about stateful code.** Recent Lean adds `Std.Do` with a
  weakest-precondition tactic (`mvcgen`), whose postconditions can mention
  the final state. The reference now says "New code should use vcgen",
  which is marked experimental, so this API is in flux.
  ([mvcgen tutorial](https://lean-lang.org/doc/tutorials/4.30.0/mvcgen/),
  [vcgen](https://lean-lang.org/doc/reference/latest/The--vcgen--tactic/))

**F\*.** The tutorial defines `st s a = s -> a & s` with `read` and
`write`, and proves the monad laws and `read`/`write` laws (redundant
read, redundant write, read-then-write) as lemmas by pointwise equality.
([Part2.ST.fst](https://raw.githubusercontent.com/FStarLang/FStar/master/doc/book/code/Part2.ST.fst))

- **Dijkstra monads.** These specify effectful code by weakest
  preconditions, derived by a CPS translation.
  ([Ahman et al.](https://arxiv.org/abs/1608.06499))
- **Current F\*.** Comments in the repository say effect definitions are
  now named pre/postcondition specs and that the 2017 design is gone. The
  current heap model was not checked.

**Idris 2.** `Control.Monad.State` mirrors mtl. `runStateT` returns
`(state, result)`, with the state first.
([State.idr](https://raw.githubusercontent.com/idris-lang/Idris2/main/libs/base/Control/Monad/State/State.idr))

- **`Control.App`.** It has `State tag t e`, backed by an `IORef` (so
  updates happen in place), with `get tag`, `put tag`, `modify tag` and
  `new val prog`. The tag is erased and picks the state by instance
  search. ([App.idr](https://raw.githubusercontent.com/idris-lang/Idris2/main/libs/base/Control/App.idr))
- **Idris 1's `Effects`.** This had labelled states: `['Tag ::: STATE Int,
  'Leaves ::: STATE Int]`, used as `'Leaves :- update (+1)`.
  ([Idris effects, state](https://docs.idris-lang.org/en/latest/effects/state.html))

**Effekt and Flix.** Both put mutable state in *regions* rather than in a
handler's parameter.

- **Effekt.** `var x = …` lives on the stack, inside a region the type
  system tracks, so a closure capturing it says so. A `var` inside a
  handler's scope is restored when a continuation resumes twice, while one
  outside persists. ([Effekt regions](https://effekt-lang.org/tour/regions))
- **Flix.** It has `Ref.fresh(rc, e)`, `Ref.get` and `Ref.put` on `Ref[t,
  r]` in a lexically scoped `region rc { … }`. A function that mutates
  only inside its own region is pure from outside.
  ([Flix references](https://doc.flix.dev/references.html),
  [regions](https://doc.flix.dev/regions.html))

**What this says for Stitchwort.**

- **Result and final state.** The libraries that handle state as a
  handler (Haskell's, Lean's) give both, with `eval`/`exec` projections.
  The teaching examples (Koka, Eff, Unison) give the result only.
- **Two states.** Two states of the same type are told apart by type
  (Lean's `getThe`), by label (Idris, effectful, polysemy), or by a value
  such as a resource, region or reference (Eff, Effekt, Flix). The
  simplest designs (mtl, Unison) have one state per type.
- **Speed** comes from running tail-resumptive clauses in place (Koka),
  real mutable cells (effectful, Idris 2's `App`, Effekt's stack), and
  reference counting for unique data (Lean, Koka). Lean's `modifyGet`
  shows that a `modify`-like operation matters for that last one.
- **Proofs** in Lean and F\* reduce stateful code to pure state passing
  and use `get`/`put` laws plus induction, or weakest preconditions. No
  language surveyed has a proof story that Stitchwort's `byComputing` and
  `runThen` don't cover for the cases here. The weakest-precondition tools
  are for imperative-scale code that Stitchwort doesn't have.

## 2. How it fits Stitchwort

### What is already there

Stitchwort already has everything a `State` ability needs; it just isn't
in std.

- **Parameterised abilities.** `ability State (s: Type) where get … put …`
  is the very example in `docs/syntax.md` ("Abilities") and in
  `examples/accept/abilities.sw:31`, which also has a `runState` handler.
- **State-passing handlers.** A handler whose clauses each return a
  function of the state is how the guide's `Counter`
  (`docs/guide/08-abilities.md`, "the handler threads a counter through,
  as a mutable variable would") and the roguelike's
  `Random.withSeed` (`games/rogue/src/Rogue/Random.sw:19`) are written.
- **A runtime that runs them as loops.** Stage 4d of the effect runtime
  (`docs/proposals/effect-runtime.md` §9.7, "A′ fusion") recognises exactly
  this handler shape after elaboration and runs it as a loop with the state
  in a variable, natively and in JS: a clause ending in `k v s′` becomes a
  jump, not a call. It applies when nothing outside the handler is
  pending (the closed or empty row); a handler with another ability
  outside it (such as `IO` in `main`) keeps the general fold, which is
  still linear and stack-safe (4a/4b).
- **Effect-polymorphic list functions.** `List.map`, `filter`, `forEach`,
  `foldLeft` and `sumBy` take callbacks in any row
  (`crates/elab/src/std/List/Toolkit.sw:31-85`), so a callback that reads
  and writes the state works with them unchanged.
- **The `Parse` ability** is already a state ability in disguise: its
  handler threads a `Parse.State` (the position) and fails. So the biggest
  source of hand-threaded state, parser positions, is taken care of.

### The sketch

```stitchwort
--| `State s`: a value of type `s` that the computation reads and changes.
--| A handler (`State.run`, `State.eval`) starts it and says what is left.
ability State (s: Type) where
  get: () → {State s} s
  put: s → {State s} ()
  modify: (s → s) → {State s} ()

--| Runs `prog` from `init`: its result, and the state it left.
def State.run (init: s) (prog: () → {State s | e} a): {e} Pair a s :=
  let go: s → {e} Pair a s :=
    handle prog() with
      | return x => st => (x, st)
      | State.get u, k => st => k st st
      | State.put st2, k => st => k () st2
      | State.modify f, k => st => k () (f st)
  go init

--| The result alone.
def State.eval (init: s) (prog: () → {State s | e} a): {e} a := (State.run init prog).fst

--| The final state alone.
def State.exec (init: s) (prog: () → {State s | e} a): {e} s := (State.run init prog).snd
```

The choices in it:

- **`modify` is an operation, not `put (f (get()))`.** Both mean the same,
  but derived, `get` hands the computation a reference to the state while
  `f` builds the new one, so an `Array` or other structure that updates in
  place when nothing else refers to it (`docs/proposals/arrays.md`,
  "In-place update by reference counting") would be copied. As an
  operation, `f` is applied in the handler to the only reference. Lean's
  `modifyGet` exists for this reason, in its own doc's words (section 1). It costs a
  third clause and nothing else; `modify` with `byComputing` laws checks
  (`Probe/St3.sw`).
- **No `state: (s → (a, s)) → …` operation.** An operation can't be
  polymorphic in a type of its own (the reason `Each` has `fork`, not
  `each`, as an operation: `Each.sw`'s doc), so Haskell's `state` would
  have to fix `a`. A std function `State.update (f: s → Pair a s): {State
  s} a`, written with `get` and `put`, covers it, at the cost Lean's
  `modifyGet` exists to avoid: the state is shared while `f` runs, so a
  unique array in it would be copied. Where that matters, `modify` then
  `get` keeps it unique.
- **`run` gives `(result, final)`; `eval` and `exec` give one.** Every
  language in section 1 offers both. The pair comes first in the result's
  order as Haskell's `runStateT` does (Idris 2 puts the state first);
  Koka's and Unison's example handlers give only the result. With three
  handlers the user picks, and the proofs are about `run`.
- **Name.** `State` clashes with nothing in std, but the roguelike's own
  game record is `Rogue.State`, and the formatter's parser has
  `Parse.State`. A namespace-qualified `Std.State` is fine for both (the
  rogue would write `Std.State.get` or not import it). `Store` (Unison's
  name) avoids the clash if Matt prefers.

### With `Fail`: which handler is outside decides

The order of handlers gives the two usual meanings, and both check
(`Probe/St.sw`):

```stitchwort
def bump (fails: Bool): {State Nat, Fail} () :=
  State.modify (n => n + 1)
  Fail.ensure (!fails) "stop"

-- Fail handled inside: the state survives the failure ("transactional" off).
test "fail inside run: state kept" := State.run 0 (() => Fail.toResult (() => bump True)) == (Err "stop", 1)
-- Fail handled outside: the failure throws the state away.
test "fail outside run: state lost" := Fail.toResult (() => State.run 0 (() => bump True)) == Err "stop"
```

This is the same rule `Each` documents for `Abort` ("the handler outside
decides"), and the same as Haskell's `StateT s (Either e)` against
`ExceptT e (State s)`. Nothing new is needed; the std file's doc should
show both orders. With `Each` the same holds: `State` outside `Each`
shares one state across all choices (a counter of every result tried),
inside gives each choice its own.

### Two states

A row holds each ability once, whatever its arguments: `{State Nat, State
Text}` is `E-DUPLICATE` ("a row has each ability at most once";
`docs/core.md` and `docs/proposals/abilities.md`, "Lacks constraints").
So there are three ways to have two states:

1. **One record.** `State Search` where `type Search = { seen: Set Key,
   steps: Nat }`, changed with `State.modify (st => { st | steps =
   st.steps + 1 })`. This is what AoC code does today with its step
   records, and it needs nothing new.
2. **Nested handlers of the same ability.** `State.run 1 (() => State.run 2
   same)` checks, and the inner handler answers: the outer state can't be
   reached from inside. That's correct but rarely what anyone wants.
3. **Labels** (Idris 1's `'Tag ::: STATE Int`, effectful's `Labeled`,
   polysemy's `Tagged`: section 1) or allowing an ability more than once in
   a row at different arguments. Either is a change to rows and the
   elaborator's row unification, and with type variables (`State a`
   beside `State b`) it raises the question of which one an unannotated
   `get()` means. Koka lets an effect repeat in a row, the innermost
   handler answering and `mask` skipping it (section 1).

Recommendation: (1) only. Nothing in the repo needs two independent
states at once, and a record reads better than two labels.

### Local mutable variables (`let mut`, `var`)

Stitchwort has nothing like Lean's `let mut` or Koka's `var`: no
reassignment and no loop statement (`docs/syntax.md` has neither). Lean
compiles `let mut` and `for` to pure state passing inside its `do`
notation, so proofs see an ordinary fold (section 1). A Stitchwort
version would be sugar in a block (`var count := 0` … `count := count + 1`)
lowered to a `State.run` around the rest of the block, or better, to a
plain fold, which needs a loop construct to be worth it. It is a
syntax design with its own questions (scope, closures capturing a `var`,
`for`), touches the parser, the lowering, both formatters and the guide,
and belongs in its own note if Matt wants it. Not recommended now: the
repo's loops are folds and `iterate`s that read well already (section 3).

### Proofs

A `State` computation is a tree the kernel computes with, and `State.run`
is a fold over it (`DESIGN.md`, "How handlers terminate today"), so three
routes exist, all of which work today:

**1. Computing.** On a computation whose operations are all visible, the
handler computes, and the laws hold by `byComputing`:

```stitchwort
theorem putGet ∀ (x: s) (init: s): State.run init (() => (State.put x; State.get())) = (x, x) := byComputing

theorem getPure ∀ (init: s): State.run init (() => State.get()) = (init, init) := byComputing

theorem runPure ∀ (v: a) (init: s): State.run init (() => v) = (v, init) := byComputing

theorem modifyGet ∀ (f: s → s) (init: s):
    State.run init (() => (State.modify f; State.get())) = (f init, f init) := byComputing

theorem putPut ∀ (x y: s) (init: s):
    State.run init (() => (State.put x; State.put y)) = State.run init (() => State.put y) := byComputing

theorem updateRun ∀ (f: s → Pair a s) (init: s):
    State.run init (() => State.update f) = ((f init).fst, (f init).snd) := byComputing
```

(`updateRun` can't say `= f init`: `Pair` has no eta rule, so
`(p.fst, p.snd) = p` doesn't hold by computing; see `docs/syntax.md`'s
crib on record eta.)

**2. The sequencing law, then induction.** For code over an unknown
computation (a callback, a `map` over an unknown list), std gives one law
that splits a block at any point: run the first part, then the rest from
the state it left.

```stitchwort
theorem State.runThen ∀ (t: () → {State s} a) (k: a → {State s} b) (init: s):
    State.run init (() => k (t ())) = (let (x, mid) := State.run init t; State.run mid (() => k x))
```

Unlike `Fail`'s `toResultThen`, this needs induction over the
computation, because `State` resumes: after a `get` the rest of the
computation runs again under the handler. `match reify` gives one step;
the induction goes through `Effect.AlwaysTree`, as `Parse.runFromThenBack2`
does (`crates/elab/src/std/Parse/Runs.sw`). The tree is found for any
computation from `Effect.alwaysUnit`, so the user-facing law takes no
extra argument. Both checked:

```stitchwort
theorem State.runThenTree ∀ (t: () → {State s} a) (tree: Effect.AlwaysTree (x => Unit) (t ()))
    (k: a → {State s} b) (init: s):
    State.run init (() => k (t ())) = (let (x, mid) := State.run init t; State.run mid (() => k x)) :=
  match reify t with
    | return x => byComputing
    | State.get u, q =>
      match tree with
        | AlwaysCall later => State.runThenTree (() => q init) (later init) k init
    | State.put v, q =>
      match tree with
        | AlwaysCall later => State.runThenTree (() => q ()) (later ()) k v

theorem State.runThen ∀ (t: () → {State s} a) (k: a → {State s} b) (init: s):
    State.run init (() => k (t ())) = (let (x, mid) := State.run init t; State.run mid (() => k x)) :=
  State.runThenTree t (Effect.Always.tree (x => Unit) (t ()) (Effect.alwaysUnit (t ()))) k init
```

(The probe's ability had only `get` and `put`; `modify` adds one more
clause of the same shape. The planned `induction reify`, stage R3 of
`docs/proposals/proof-reification.md`, would let the first theorem drop
the tree, but nothing waits on it.)

With `runThen` and a corollary for a pure last step (`runMap`, one
`rewrite`), a proof about any `State` code is an ordinary induction. For
example, a `map` with a stateful callback keeps the list's length,
whatever the callback does to the state, in six lines:

```stitchwort
theorem mapLength ∀ (f: a → {State s} b) (xs: List a) (init: s):
    (State.run init (() => xs.map f)).fst.length = xs.length :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite State.runThen (() => f x) (y => [y, ..rest.map f]) init,
        State.runMap (() => rest.map f) (ys => [(State.run init (() => f x)).fst, ..ys]) (State.run init (() => f x)).snd then
        Eq.cong Succ (mapLength f rest (State.run init (() => f x)).snd)
```

Std would ship that one too (`State.runMapList`, saying the result is
`List.mapAccumLeft` of the callback's state-passing form, from which
length and the rest follow), as `Fail.toResultMap` does for `Fail`.

**3. Keep the core pure.** The roguelike already does what a careful user
would: a turn is a pure `State → State` function, `resolve`, and the
stateful `step` performs `Random` exactly once, so one `byComputing`
theorem (`games/rogue/src/Rogue/Proofs/Step.sw`) moves every invariant
onto the pure function. `State` doesn't change that advice; the guide
should give it.

**What is harder with `State` than by hand.** A recursion whose
*termination* depends on the state can't hide it in an ability. AoC 2024
day 12's flood fill (`Garden.fill`, `aoc/src/Aoc/Year2024/Day12/Day12.sw:86`)
decreases on the number of unvisited plots, a function of its `visited`
set; with the set in `State` the measure isn't visible to the termination
check, so the function would need `Partial` or fuel. Searches with a
seen-set are exactly the code that most looks like it wants `State`, and
the ones proved terminating should stay explicit.

### Soundness

Nothing new for the kernel: the ability is translated to the same
`Effect.Comp` tree and `foldComp` as every other, and the kernel rechecks
the handler. A state that holds a computation using the same ability (the
start of Landin's knot) is refused by the elaborator:

```stitchwort
def knot(): {State (() → {State Nat} Nat)} Nat :=
  let f := State.get()
  f()
-- E-TYPE-MISMATCH: `State` is used with different arguments: `Nat` and `() → {State Nat} Nat`
```

and a state of its own type can't be written (it would be an infinite
type).

### Runtime

- **Interpreter and native.** The 4d loop keeps the state in a variable;
  `get`, `put` and `modify` are jumps, with no closure per operation
  (`effect-runtime.md` §9.7, measured: a counter over 1,000,000 elements
  in 1.22 s natively and 583 ms as a JS export, where before 4d JS
  overflowed at 4,000). Whether the *state value* is changed in
  place is the array runtime's question, not the handler's: a unique
  `Array` is updated in place natively, a version array in JS
  (`arrays.md`). `modify` as an operation keeps it unique (above).
- **JS.** The same fusion (`effFoldState`); without it, the JS stack was
  the problem (effect-runtime "cause 3"), now fixed for the fused shape.
- **Not fused:** a `State` handler with another ability outside it, such as
  `IO` around it in `main`, runs on the general loop: linear, stack-safe,
  a closure per operation. A benchmark of that case (`State` inside `IO`
  over a million operations) would say whether a fused version is worth a
  ticket; it's not needed to start.

## 3. Where it would be used

The search covered `aoc/src` (all years), `games/rogue/src`,
`tools/fmt/src`, `apps/` and std, for folds with pair or record
accumulators, functions returning `(value, newState)`, `iterate` over a
state record, loops returning an updated state, counters, seen-sets, seeds
and positions. Counts exclude proofs.

| Pattern | Sites | Would `State` help? |
|---|---|---|
| `Nat.iterate n step record` (`Year2021/Day06`, `Day14`, `Day17`, `Year2024/Day11`, `Day21`, …) | 23 | No: one step function on a record is already the clearest form, and proofs induct on `n`. |
| `foldLeft` with a record or pair accumulator (`Year2021/Day02/Spec`, `Year2018/Day03/Sweep.sw:41`, `Year2024/Day09/Day09.sw:93`) | 4 | Rarely: a fold with a named step function (`Submarine.follow`) reads well. Day 9's `(checksum, position)` pair is better as `withIndex` than as either. |
| A fold that filters *and* updates a set (`Year2024/Day21/Tests/Examples.sw:110`) | 1 | Yes: it becomes a `filter` (below). |
| `mapAccumLeft` (`Year2024/Day09/Day09.sw:155`) | 1 | Yes, mildly: a `map` with `State`. |
| Functions returning `(value, nextSeed)` (`std/Random/Random.sw:27-47`) | 4 functions | Yes: a std `Random` ability over `State Nat` would replace the pairs, and the roguelike's own `Random` ability and handler (`games/rogue/src/Rogue/Random.sw`) would become a few lines over it. A separate ticket. |
| Hand-written state handlers (`Rogue/Random.sw:19`, the guide's `Counter`, `bench/native/effects.sw`, `bench/effect-runtime/map.sw`, several `examples/accept`) | about 6 | Yes for the rogue and the guide; the benchmarks and examples test the handler shape itself and should stay. |
| Recursive searches with a seen-set (`Year2024/Day06/Day06.sw:92`, `Day12/Day12.sw:86,113`, `Year2020/Day08/Day08.sw:78`, `Year2020/Day01/Day01.sw:40`) | 5 | No: their termination is measured on the set (above). |
| Parser positions | (all) | Already `Parse`. |
| The Doc printer's `(Printer, List Cmd)` steps (`std/Doc/Print.sw:149`) | 1 | No: a proved state machine; the explicit step is what the proofs are about. |

So about **6 to 10 sites clearly gain**, most of them the `Random` family.
The honest summary: the repo's style (step functions on small records,
`iterate`, `Parse`) has already absorbed most hand-threaded state, and
the proof-heavy code (rogue, printer, formatter) keeps its state explicit
on purpose. `State`'s best use is code that does something else (a
`map`, a `filter`, a parse) and *also* counts or remembers along the way.

### Before and after

**A dedupe that also updates the seen-set** (AoC 2024 day 21's brute-force
check, shape kept, on `Nat` keys). Before:

```stitchwort
let (kept, seenNow) := reached.foldLeft ([], seen) (((kept, seenSoFar)) n =>
  if n ∈ seenSoFar then (kept, seenSoFar) else ([n, ..kept], seenSoFar.insert n))
```

After:

```stitchwort
def firstSight (n: Nat): {State (Set Nat)} Bool :=
  if n ∈ State.get() then False
  else
    State.modify (.insert n)
    True

def dedupe (reached: List Nat) (seen: Set Nat): (List Nat, Set Nat) := State.run seen (() => reached.filter firstSight)
```

The intent ("keep the ones seen for the first time") is now the name of
the line, and the kept list comes out in the input's order rather than
reversed (the search doesn't care either way).

**A counter inside a `map`.** Numbering lines, which today needs
`mapAccumLeft` with a pair-returning lambda or a `withIndex`:

```stitchwort
def numbered (lines: List Text): List Text := State.eval 1 (() => lines.map (line => "${tick()}: ${line}"))
```

where `tick` is `get`, `put (n + 1)`, `n`. (For this one `withIndex` is
as good; `State` wins when the count is bumped only sometimes, or deep
inside helpers.)

**Counting while failing.** A parse that also counts what it read; both
abilities in one row, handled in the order wanted:

```stitchwort
def countedNats (words: List Text): {Fail} (List Nat, Nat) :=
  State.run 0 (() => words.map (w =>
    State.modify (n => n + 1)
    w.toNatOrFail))
```

**The roguelike's `Random`** (sketch, not checked as written; it would
be a std `Random` ticket): `Random.withSeed seed prog` becomes
`State.eval seed (() => …)` with `next()` as `State.update lcgStep`, and
its `withSeedStep` theorem is unchanged in shape.

## 4. Recommendation

**Build the small version.** A std file `crates/elab/src/std/State/State.sw`
with:

- the ability (`get`, `put`, `modify`) and the handlers `run`, `eval`,
  `exec`;
- derived functions: `State.update (f: s → Pair a s): {State s} a` and
  `State.gets (f: s → a): {State s} a`;
- the laws: `putGet`, `getPure`, `runPure`, `modifyGet`, `putPut`,
  `getGet`, `runThen` (via `runThenTree`), `runMap`, and a bridge for
  `List.map` to `List.mapAccumLeft`;
- tests for both orders with `Fail` and with `Each`;
- `docs/syntax.md` and the guide's abilities chapter moved from the
  hand-written `Counter` to `State` (keeping one hand-written handler to
  show how handlers keep state), and AoC 2024 day 21's dedupe as the first
  user.

**Cost.** By the closest past work: `Std.Each` (SW-296, an ability with
handlers, four bridging lemmas, docs and one AoC day moved onto it) went
from the board to merge in about 20 minutes on 22 October
(`45c2e4234`→`418db73db`), 244 lines. `State`'s sequencing law needs the
induction above, which is already written. Estimate: about an hour of
Sonnet lane time (no language change, so Sonnet suffices; Opus if Matt
wants the `mapAccumLeft` bridge and a std `Random` in the same lane).

**Follow-ups, separate tickets:** a std `Random` ability over `State`
with the rogue moved onto it; a benchmark of `State` inside `IO`.

**Not now:** `let mut`/`var` sugar, labelled or repeated states.

### Decisions for Matt

- **D?: build `Std.State` as sketched (get/put/modify, run/eval/exec,
  laws), as a std-only lane?** [rec: yes]
- **D?: the name: `State` or `Store`?** [rec: `State`, the name Koka,
  Haskell, Lean and Idris use (Unison says `Store`, Eff `ref`); the rogue's `Rogue.State` record stays
  as it is]
- **D?: local mutable variables (`var x := …` in a block) as a later
  syntax note?** [rec: not now; revisit if AoC days start reaching for
  `State` often]

### The strongest case against

Stitchwort's code is written to be proved, and explicit state is easier
to state theorems about: a pure `step: S → S` is what the rogue's
invariants, the Doc printer's proofs and the AoC specs are about, and the
search code's termination is measured on its state. Every `State`
function needs a handler wrapped around it before it can be compared with
anything, and its proofs go through `runThen` rather than plain
`rewrite`s. The repo has few sites that would gain, so `State` could sit
mostly unused while encouraging a style that makes later proofs longer.
The reply: it's a small std file with the laws that make it provable, the
guide can say "keep the core pure, use `State` at the edges", and `Random`
alone is a real user. But if the measure is "code in the repo that gets
better", the gain is small.

## Probe files

In the lane's scratch folder, `probe/src/Probe/`: `St.sw` (the ability,
handlers, laws including `runThenTree`/`runThen`/`runMap`, `Fail` order
tests, same-type nesting), `St3.sw` (`modify` as an operation), also `update`, `gets`, `putPut`,
`getGet` and `updateRun` in `St.sw`,
`Uses.sw` (dedupe, numbering, counting with `Fail`), `Proofs.sw`
(`mapLength`), `Knot.sw` (the refused knot). `check` passes on all but
`Knot.sw`, which fails as quoted; `test Probe.St Probe.Uses` passes 10 of
10. The `{State Nat, State Text}` row was checked separately
(`E-DUPLICATE`).

## As built (SW-5278, D3822)

`Std.State` is `crates/elab/src/std/State/State.sw`, as sketched in §4, with
these differences from the probes:

- **Pair order: state first.** `State.run init prog` returns `(final state,
  result)`, as `Emit.fold` returns `(folded value, result)` and
  `Emit.toList` and `IO.simulate` return what the handler collected before
  the result. The probes had `(result, state)`, as Haskell's `runState`
  does. The orchestrator's call, for consistency with `Emit`. `eval` gives
  the result, `exec` the final state.
- **`modify` is an operation** (`St3.sw`), with its own handler clause
  `k () (f st)`, so `run` applies `f` to the state it holds and a unique
  array or map in the state is updated in place. `runThenTree` has a third
  case for it.
- **Also built:** `State.gets` and `State.update`, as §4 listed.
- **Lemmas:** `runPure`, `getPure`, `putGet`, `modifyGet`, `putPut`,
  `updateRun`, `runThenTree`, `runThen`, `runMap` and `mapLength`. §4's
  `getGet` and the `mapAccumLeft` bridge were not proved.
- **Tests** include `Fail` in both handler orders, the same-type nesting
  and a `map` that numbers lines.
- **Conversions:** AoC 2024 day 21's brute-force search
  (`Tests/Examples.sw`) filters with `State`. The ability has to be named
  `Std.State` there, since the namespace has a record called `State`.
  2024 day 9's `compactFiles` was left on `mapAccumLeft`: its proofs
  (`eachFileOnce`, `filesMoveLeft`, `movedBlocks`) go through
  `List.mapAccumLeftList` on the pair-returning `moveFile`, so a `State`
  version would need a bridge lemma and a wrapper around `moveFile` for no
  shorter code.
- **The guide:** chapter 8 keeps `Counter` (its point is writing a handler
  that keeps state) and shows the same numbering over `Std.State`.

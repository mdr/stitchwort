# Can std's effect monad laws avoid `Quot.sound`? (SW-548)

Paper lane, 3 Dec 2026. Code read at `f9a8608b3`; nothing was built or run,
so every claim about what a proof would need is from reading, marked
**[read]** (the file says so) or **[inferred]** (my reasoning, not probed).

## 0. Summary

**The problem.** Three laws about computations, `Effect.bindDone`,
`Effect.bindAssoc` and `Effect.foldCompBind`, are proved with function
extensionality ("two functions that give equal results on every input are
equal"), which Stitchwort proves from its one axiom, `Quot.sound`. So
`stitchwort axioms` lists `Quot.sound` for anything built on them, and the
roguelike's notes list "monad laws without an axiom" as a gap.

**What I found.**

1. The laws can't be proved without it as they are stated, on any
   representation that keeps "the rest of the computation" as a function
   and keeps induction on computations **[inferred, standard result]**.
2. Every design that removes the axiom costs more than the axiom does: a
   second equality with its own lemma library, or a computation type that
   proofs can no longer take apart, or a new kernel.
3. The axiom is already the accepted one (D772), `audit` allows it by
   default, and std's `Map` is built from it. Removing it from three effect
   laws would not make programs axiom-free.
4. The laws have no users. What proofs about effectful code use instead are
   two patterns that need no axiom and are already in std: a property of
   every result (`Effect.Always`), and a sequencing law per handler
   (`State.runThen`, `Fail.toResultThen`). The roguelike's remaining
   example is an instance of `State.runMap`, which exists since SW-5278.

**Recommendation: keep the laws as they are, with `Quot.sound` (design A).**
Close SW-548 as answered, correct the two places that describe it as a gap,
and write the axiom-free patterns down where a proof author will find them.
No change to `Comp`, no hash change, no runtime change.

## 1. Why function extensionality is needed

### The representation

A computation is a tree (`core/Effect.sw:12-14`):

```
type Effect.Comp (op: Type) (res: op → Type) (a: Type): Type =
  | Done (value: a)
  | Call (o: op) (rest: res o → Comp op res a)
```

`Call o rest` is "perform `o`, then go on with `rest y` for whatever answer
`y` comes back". The rest is a *function* from the answer. `bind` pushes the
next step into that function (`core/Effect.sw:32`):

```
| Call o rest, next => Call o (y => bind (rest y) next)
```

### The exact step

Take `bindDone`, `bind computation Done = computation`, in the `Call o rest`
case (`Effect/Laws.sw:19-22`).

- The left side computes to `Call o (y => bind (rest y) Done)`.
- The right side is `Call o rest`.
- Two `Call`s are equal when their fields are. The operations are the same
  `o`. What is left is an equation between two functions:
  `(y => bind (rest y) Done) = rest`.
- Induction gives `bind (rest y) Done = rest y` for each `y`
  (`Laws.sw:20`): the two functions agree at every input.

Going from "agree at every input" to "equal" is function extensionality,
and that is the one thing `Quot.funext` is called for (`Laws.sw:21`). The
same step is in `bindAssoc` (`Laws.sw:33-43`) and `foldCompBind`
(`Laws.sw:54-64`). In `foldCompBind` the two functions are arguments of an
arbitrary handler step `call`, so there the proof needs "`call o` gives
equal results on functions that agree", which is again extensionality.

### What the kernel has, and why it isn't enough

- **Eta for functions**: `f ≡ x => f x` (`docs/core.md:300`). This lets
  `rest` be seen as `y => rest y`, so the goal is two lambdas. It doesn't
  help further: the bodies `bind (rest y) Done` and `rest y` are equal by a
  *proof* (the induction hypothesis), not by computation, and conversion
  only compares by computation. `rest` is a variable, so nothing unfolds.
- **No extensionality rule.** `Quot.sound` is the one axiom
  (`docs/core.md:646`); `Quot.funext` is a theorem from it, in two lines
  (`Quot/Quot.sw:33-34`).
- **No cubical or observational equality.** The kernel has axiom K by
  matching (`docs/core.md:146`: this "rules out only univalent and
  higher-dimensional readings of equality"), an ordinary `Eq` with `J`, and
  proof irrelevance. Nothing in `docs/core.md` makes equality compute by
  type **[read: searched the spec for eta, extensionality, cubical,
  observational]**.

### When it isn't needed

These are the cases the rest of the note builds on.

| Case | Why no extensionality | Where |
|---|---|---|
| The computation is known | Both sides compute to the same tree; `byComputing` | `PROOFS.md:206` ("unless `p` is known") |
| The row has no operations | There is no `Call` case | `Effect.runPureBind` (`core/Effect.sw:259-263`), `Effect.translateNoOp` (`Laws.sw:66-75`) |
| A bare row `{e}` that is empty | `bindIn Empty c next` is `next c` by definition | `core/Effect.sw:219` |
| A property of every result, not an equation | `Always` at a `Call` is "for every answer `y`, …", so the induction hypothesis is used at each `y` directly | `Effect.alwaysBind` (`Effect/Always.sw:32-41`) |
| A law about one handler, with the handler run | The handler turns the tree into a value; no two functions are compared | `State.runThen` (`State/State.sw:106-126`), `Fail.toResultThen` (`docs/syntax.md:1133`) |

## 2. The designs

### A. Keep `=`, keep `Quot.sound` (recommended)

**The change.** None to the laws. Tidy what is said about them (§5).

**What it does.** The laws stay ordinary equations, usable with `rewrite`.
`stitchwort axioms` lists `Quot.sound` for theorems that use them; `audit`
passes, because `Quot.sound` is in its default allowed list
(`crates/driver/src/audit.rs:41`, `docs/syntax.md:2487`). A project that
sets `allowed-axioms: []` can't use these three laws, and can't use `Map`
either (below).

**Why it's the right end state.**

- It was decided once already. D772 (`docs/proposals/map-equality.md:1280-1288`):
  "`Quot.sound` is an accepted core axiom", and "proved" means "holds in
  the core theory", the kernel's rules plus `Quot.sound`.
- The axiom is everywhere std's `Map` is: `Map.insert`, `remove`, `alter`,
  `map`, `filter` and more are `Quot.lift`s whose proofs are `Quot.sound`
  (`Map/Map.sw:96-178`, `338-388`). `Stream` uses it too
  (`Stream/Stream.sw:21`, `50`). So a clean report on the effect laws would
  leave the same line in the report of any program with a map.
- It costs nothing at run time. Proofs are erased, and a `J` on an erased
  proof takes its base (`docs/core.md`, "Running (step 1.3)"). The only
  cost inside the checker is that a *value* carried across a `funext`
  equation doesn't compute there; none of the three laws is used that way
  (they have no users at all, §3).
- The lawful-monad note reached the same answer for monads in general:
  "function-shaped monads are lawful modulo `Quot.sound`, which is already
  the accepted axiom" (`docs/proposals/lawful-monad.md:199-200`).

**What it rules out.** A std whose effect laws pass `--allowed-axioms ''`.

### B. State the laws up to "behaves the same", not `=`

**The change.** Define a relation by recursion on two trees:

```
Effect.Same (Done x) (Done y)         := x = y
Effect.Same (Call o r) (Call o r2)    := ∀ y => Effect.Same (r y) (r2 y)
otherwise                             := False
```

(The real statement needs a cast where the two operations are equal by a
proof, not by writing.) Restate the laws with it:
`Effect.Same (bind c Done) c`. Each is then an induction with no axiom
**[inferred]**: the `∀ y` in `Same` is exactly where the induction
hypothesis fits, as in `Always`.

**What it costs.** `Same` is not `=`, so nothing follows from it for free.

- `rewrite` works on `=`. A proof holding `Same c d` can't rewrite `c` to
  `d` inside a goal; it needs a lemma per context: `bind` respects `Same`
  in both arguments, `translate` does, each handler does.
- **Handlers are where it breaks.** "`foldComp done call` respects `Same`"
  needs each handler step to give equal results on continuations that
  agree. For a handler whose result is data that is fine. For a
  state-passing handler it is not: `State.run`'s clauses return functions
  of the state, `| State.get u, k => st => k st st` (`State/State.sw:53-58`).
  From "`k y = k2 y` for every `y`" one must conclude
  `(st => k st st) = (st => k2 st st)`: a rewrite under `st =>`, which is
  function extensionality again. To stay axiom-free the handler's *result*
  needs a relation of its own ("equal at every state"), and so on up
  through whatever uses the result. This is the setoid route: every type
  gets a relation, every function a proof that it respects them.
- Stitchwort has turned this trade down before, for maps: without a
  quotient, "two equalities and congruence lemmas everywhere"
  (`docs/proposals/map-equality.md:397`). The quotient was added so that
  `=` could be the only equality.

**B′, the relation as an extra beside the `=` laws.** Possible, and cheap
to add (one file, no hash changes elsewhere), for a project that forbids
the axiom. I don't recommend building it now: there is no such project
(no `stitchwort.yaml` in the repo sets `allowed-axioms`), and the laws it
would stand in for have no users. If one appears, B′ is the design, and it
can be added without touching anything else.

### C. Change how continuations are represented

Three variants. None keeps both "laws by `=` with no axiom" and "proofs
can take a computation apart".

**C1. Computations as functions of their handler** (Church encoding,
codensity): `Comp a` is "for any result type `r`, given what to do at
`Done` and at each operation, an `r`".

- `bind` becomes function composition, and all three laws hold *by
  computation*: both sides of `bindAssoc` reduce to the same lambda, and
  `bindDone` is function eta, which the kernel has (`docs/core.md:300`)
  **[inferred; the standard property of this encoding]**. This is the only
  design that gives "monad laws that compute" (`PROOFS.md:205`).
- What it loses:
  - **Induction and `match` on computations.** A function can't be matched
    on. `Effect.Always` (`Always.sw:15-17`), `AlwaysTree`, `runPureBind`,
    `translateNoOp`, and `match reify` (`docs/syntax.md:1207`), which every
    handler-specific law in std uses (`State.sw:110`), all go by cases on
    `Done`/`Call`. They would have nothing to split on.
  - **A universe level.** "For any result type" quantifies over `Type`, so
    the computation type lands in `Type 1`, and Stitchwort has no universe
    polymorphism (`Quot/Quot.sw:8-11`). A `List` of computations, or a
    record holding one, would need `Type 1` copies of those types.
  - **`Always` can't be a fold.** It would need the result type to be
    `Prop`, which isn't a `Type 0` type.
- Cost in the end state: every elaborated effectful term and every hash
  changes; the registry and the `Partial`/`Rec` built-ins that are checked
  against these definitions (`core/Effect.sw:3-5`) change with them. Speed:
  the backends don't run the kernel's tree as written (at run time a
  computation is `Done | Call | Bind` under a loop,
  `docs/proposals/effect-runtime.md:714-716`), so they would have to
  recognise the new shape to keep today's speed **[inferred]**.

**C2. First-order continuations**: keep `bind` as a constructor, or a queue
of pending steps, as the *runtime* does (`effect-runtime.md:714`).

- Then `bind (bind c f) g` and `bind c (x => bind (f x) g)` are two
  different pieces of data, and the laws are **false** for `=`. They hold
  only up to a relation, which is design B, or in a quotient by it, which
  needs `Quot.sound`. This moves the problem; it doesn't remove it.
- True defunctionalisation (each continuation a constructor of a closed
  data type) needs the whole program's continuations known in advance.
  `Comp` is one library type for all programs, so it can't be done there
  **[inferred]**.

**C3. A table instead of a function**, for operations with finitely many
answers. Fails at once: `State.get` answers with any `s`, `Parse` with
text.

### D. Laws only where nothing is handled

**The change.** State `bindDone` and `bindAssoc` only for computations with
no operations.

**What it does.** Nothing new: this case already holds without the axiom.
At the empty signature there is no `Call` to consider
(`Effect.runPureBind`, `core/Effect.sw:259-263`), and at an empty bare row
`bindIn` is application by definition (`core/Effect.sw:219`), so the laws
are true by computing. The laws are only interesting where there are
operations, and there design D says nothing.

**D′, the useful form of it: a sequencing law per handler.** A proof about
a handled program rarely needs "these two trees are equal". It needs "the
handler gives the same result on both". Stated with the handler applied,
that is provable by induction on the tree with no axiom, because the
handler has already turned every continuation into a value. Std has these:

- `State.runThen` (`State/State.sw:123-126`): running `t` then `k` is
  running `t`, then `k` from the state `t` left. Its proof
  (`State.sw:106-121`) is `match reify` and `Effect.AlwaysTree`; the file
  has no use of `Quot.funext` **[read: grep; `axioms` not run]**.
- `State.runMap` (`State.sw:128-130`), `Fail.toResultThen`,
  `Fail.toOptionThen`, `Abort.toOptionThen` (`docs/syntax.md:1133`).

Limit: these are stated at a closed row (`{State s}`, `State.sw:106`).
With other abilities passing through, the handler's result is itself a
tree with function continuations, and the law needs extensionality again
**[inferred]**.

### E. Get extensionality from the kernel

- **Does conversion already give it?** No. Eta (`docs/core.md:300`) says a
  function equals its own expansion; it never makes two different bodies
  equal. Extensionality doesn't follow from eta in a theory like this one
  **[standard; Lean and Rocq both have eta and still need an axiom, §4]**.
- **Add `funext` as an axiom of its own.** Pointless: it is already a
  theorem, and the report would name a different axiom.
- **Cubical type theory** proves it in one line (§4), but is incompatible
  with axiom K, which the kernel has by design (`docs/core.md:146`).
- **Observational equality** (equality defined by the type it is at: two
  functions are equal *means* they agree everywhere) is compatible with K
  and proof irrelevance, and would make both `funext` and `Quot.sound`
  provable, leaving no axioms at all. It replaces the kernel's `Eq`, `J`
  and conversion for equality proofs: a new kernel theory, a new soundness
  argument and a rewrite of `docs/core.md`. I have not read the papers
  closely enough to say more than that (§4). It is the only route to "no
  axiom anywhere", and nothing about three unused laws justifies it.

## 3. Costs, side by side

| | A: keep | B: `Same` instead of `=` | B′: `Same` as extra | C1: Church | C2: first-order | D′: per-handler laws | E: observational kernel |
|---|---|---|---|---|---|---|---|
| Axiom in the three laws | `Quot.sound` | none | none for the `Same` forms | none (by computing) | laws false for `=` | n/a (other laws) | none |
| `Comp` and hashes | unchanged | unchanged | unchanged | all effectful code | all effectful code | unchanged | everything |
| Speed of effectful code | unchanged | unchanged | unchanged | backends rework | backends rework | unchanged | unchanged |
| Existing proofs that change | none | users of the 3 laws: none today | none | every `match reify`, `Always`, `runPureBind`, `translateNoOp` proof | as C1, plus B's | none | any proof by `J` on a non-`Refl` equation **[inferred]** |
| New burden on proof authors | none | a second equality; "respects" lemmas per handler | opt-in | no induction on computations | as B | one law per handler (already the practice) | none |
| Kernel change | no | no | no | no | no | no | yes, large |

Who uses the three laws today: nobody. A search of every `.sw` file for
`bindAssoc`, `bindDone` and `foldCompBind` finds `Effect/Laws.sw` itself, a
comment in `core/Effect.sw:249-250`, and one example
(`examples/accept/effect-pass-equations.sw:18-20`). No AoC day, nothing in
`games/rogue` or `tools/`.

## 4. What other systems do

- **Lean 4.** The same design as Stitchwort's. Function extensionality "follows
  from the existence of quotients"; `Quot.sound` is the axiom that makes
  `Quot` a quotient. The cost is the same: with it "we now have a closed
  term of `Nat` that does not reduce to a numeral", while "the virtual
  machine, however, has no trouble evaluating the expression"
  ([Theorem Proving in Lean 4, Axioms and Computation](https://lean-lang.org/theorem_proving_in_lean4/axioms_and_computation.html)).
  A free monad there, `FreeM` in cslib, has the same shape as `Comp`
  (`liftBind (op : F ι) (cont : ι → FreeM F α)`) and proves `bind_assoc`
  by induction and `simp`, giving a `LawfulMonad` instance with plain `=`
  ([cslib, Free.lean](https://raw.githubusercontent.com/leanprover/cslib/main/Cslib/Foundations/Control/Monad/Free.lean)).
  `simp` rewrites under a binder by using `funext`, so the proof rests on
  `Quot.sound` (Lean Zulip, ["Simp and funext"](https://leanprover-community.github.io/archive/stream/270676-lean4/topic/Simp.20and.20funext.html);
  I did not run `#print axioms` on it). Lean treats this as normal.
- **Rocq (Coq).** Extensionality is an explicit axiom,
  `functional_extensionality_dep`, in the standard library
  ([FunctionalExtensionality.v](https://raw.githubusercontent.com/coq/coq/v8.18/theories/Logic/FunctionalExtensionality.v)).
  Interaction Trees, the main effect-tree library, takes design B: the
  laws are stated with a "behaves the same" relation, `≅`, not `eq`:
  `ITree.bind (ITree.bind s k) h ≅ ITree.bind s (fun r => ITree.bind (k r) h)`
  ([Eqit.v](https://raw.githubusercontent.com/DeepSpec/InteractionTrees/master/theories/Eq/Eqit.v)).
  Their reason is partly ours and partly not: their trees can be infinite,
  where `eq` is "too strong" whatever the axioms. They pay for it with a
  large library of "respects" instances, the cost described under B.
- **Agda.** Without cubical, extensionality is unprovable, and the standard
  library doesn't postulate it: `Extensionality` is a *type*, which a
  module that needs it takes as an argument
  ([Axiom.Extensionality.Propositional](https://raw.githubusercontent.com/agda/agda-stdlib/master/src/Axiom/Extensionality/Propositional.agda)).
  Its free monad (`C ⋆ X`, the same tree) comes with a `RawMonad` only:
  the operations and no laws
  ([Data.Container.FreeMonad](https://raw.githubusercontent.com/agda/agda-stdlib/master/src/Data/Container/FreeMonad.agda)).
  In Cubical Agda it is a one-line proof, `funExt p i x = p x i`
  ([Agda manual, Cubical](https://agda.readthedocs.io/en/latest/language/cubical.html)).
- **Idris 2.** Extensionality is an interface, `FunExt`, documented as "not
  meant to be ever implemented": a theorem that needs it takes it as a
  constraint, which marks it as holding only under that assumption
  ([Control.Function.FunExt](https://raw.githubusercontent.com/idris-lang/Idris2/main/libs/base/Control/Function/FunExt.idr)).
  I did not find a free-monad library there with proved laws.
- **Observational type theory.** Altenkirch, McBride and Swierstra,
  "Observational Equality, Now!" (2007), and Pujet and Tabareau,
  "Observational Equality: Now for Good" (POPL 2022,
  [doi:10.1145/3498693](https://doi.org/10.1145/3498693)), build on a
  universe of proof-irrelevant propositions, as Stitchwort has. I
  confirmed the citations but did not read the papers for this note, so
  §2.E's description of what they would give is from general knowledge.

In short: every system that states these laws with `=` on a tree of
functions uses extensionality (Lean, by its quotient axiom; Rocq by a
separate axiom). The ones that refuse the axiom either state no laws
(Agda's library) or use a second equality (Interaction Trees). Nobody has
a cheaper trick.

## 5. Recommendation

**A, with D′ written down.** Keep the three laws on `Quot.sound`. Treat
"sequencing law per handler" and "property of every result" as the way to
prove things about handled programs without the axiom, since both exist,
are in use, and are what the roguelike ended up with.

What it should do, and how we'd know:

- SW-548 closes with no code change to `Comp`, `bind` or the laws.
- `games/rogue/PROOFS.md` gap 2 no longer lists an open problem that is
  answered. Its remaining example,
  `Random.withSeed s (() => f (p())) = f (Random.withSeed s p)`
  (`PROOFS.md:214-215`), should follow from `State.runMap`
  (`State/State.sw:128`), since `withSeed` is `State.eval`
  (`games/rogue/src/Rogue/Random.sw:21`) **[inferred; stage 1 below proves
  it and runs `stitchwort axioms` on it]**.
- A proof author who meets `Quot.sound` in a report can see where it came
  from (stage 3).

What it costs: nothing in the end state. What it rules out: an
axiom-free reading of the three generic laws, until someone needs B′.

### Calls I made

- B′ is not built now, because nothing needs it; it stays available.
- C and E are not pursued. C1 is recorded as the only design where the
  laws compute, in case "laws that compute" becomes a goal of its own.
- The ticket's premise that these theorems "show up in `audit` with an
  axiom" is out of date: `audit` fails only on axioms outside the allowed
  list, and `Quot.sound` is on it by default (`audit.rs:41`, `388-396`).

## 6. Questions for Matt

**D3914: Keep the effect laws on `Quot.sound` and close SW-548 with no
change to how computations are represented?** The problem: three laws use
the one accepted axiom, through function extensionality. The change: none
to the laws; correct the notes and document the axiom-free patterns. What
it does: effectful code, hashes and proofs stay as they are; a project
that forbids the axiom can't use those three laws (it can't use `Map`
either). [rec: yes, because every alternative costs a second equality, the
loss of induction on computations, or a new kernel, and the laws have no
users.]

**D3915: Should "no axioms at all" (an observational-equality kernel, in
which `funext` and `Quot.sound` are both theorems) get a research note?**
The problem: `Quot.sound` will always be in reports while `Map` is a
quotient. The change: a Fable paper lane reading the two papers in §4
against `docs/core.md`, with no commitment to build. What it does: tells
us whether the kernel could ever drop its one axiom, and at what price.
[rec: not now, because D772 accepted the axiom on Lean's precedent and
nothing since has been blocked by it; raise it again if a user or a proof
is.]

## 7. Tickets to file

In order; none depends on a decision except that all assume D3914 is yes.

1. **Roguelike: prove the gap 2 example and update PROOFS.md** (Sonnet,
   30 min). In `games/rogue/src/Rogue/Proofs/`, prove
   `withSeed s (() => f (p ())) = f (withSeed s p)` for `p` in
   `{Std.State Nat}` from `State.runMap`; run `stitchwort axioms` on it and
   on `State.runThen`; rewrite `PROOFS.md` gap 2 as answered, saying which
   pattern to use. Tests: check the one namespace edited; `axioms` on the
   two names. If `axioms` reports `Quot.sound` for `State.runThen`, stop
   and report: §2.D′ would be wrong. Absorbs SW-548's roguelike half.
2. **Docs: where the axiom comes from and how to avoid it** (DeepSeek,
   20 min). `Effect/Laws.sw`'s header and `docs/proving-guide.md` get a
   short paragraph: the three laws use `Quot.sound`; for a property use
   `Effect.Always`; for an equation about a handled program use the
   handler's `…Then` law. `docs/syntax.md` "Proofs about effectful code"
   links to it. No tests; `stitchwort fmt` on the `.sw` file.
3. **`stitchwort axioms --why`** (Sonnet, 45 min). For each axiom
   reported, print one chain of names from the target to the declaration
   whose term contains it (`Main.thm → Effect.bindAssoc → Quot.funext`).
   The walk in `crates/driver/src/axioms.rs` already visits every
   declaration; it keeps no path today. Tests: one unit test beside
   `axioms.rs:361-411` for a two-step chain; `docs/syntax.md` updated.
4. **Close SW-548** as answered by this note, linking it. SW-570 (symbolic
   stepping through handlers) is unaffected.

Not proposed: sequencing laws for handlers at an open row (`{State s | e}`).
They would need extensionality (§2.D′), so they are ordinary `Quot.sound`
theorems under design A, to be added when a proof needs one.

## 8. Not covered

- Nothing was run: the claims that `State.runThen` uses no axiom, that the
  `Same` laws go through by plain induction, and that the Church encoding's
  laws hold by `byComputing` in this kernel are unprobed.
- I did not prove that the laws are unprovable without the axiom; that is
  the standard understanding, and Agda's library shipping no laws for the
  same tree is consistent with it.
- `Delay` (partial computations) has no laws at all and nothing can look
  inside one (`core/Effect.sw:274-280`); this note is about `Comp` only.
- The observational-equality literature was cited, not read.

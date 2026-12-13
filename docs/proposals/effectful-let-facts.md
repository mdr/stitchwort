# What an effectful `let` tells the lines below it

**Status:** design note, 13 December 2026 (SW-6885). Nothing is built.
Questions for Matt are at the end (§9), unnumbered (`D?`); the
orchestrator numbers them.

Claims are marked **[source]** (read at `80d0155a7`), **[measured]**
(probes run with the main checkout's release binary, quoted in §2) or
**[cited]** (other systems, from the sources in §10).

## In plain words

**The problem.** Matt's goal, relayed by the AoC session on 13 December:
"We shouldn't have to make changes to a program to prove things about
it." In a `{Fail}` definition, the line

```
let first := xs.head |> .orFail "empty"
```

tells the lines below nothing about `first`. A proof built later, such as
a record's proof field `isHead: items.head = Some first`, can't use
`xs.head = Some first`, though the program can't reach that line any
other way. So AoC 2026 day 10's `parseRegion` was rewritten from Matt's
`let robots := … |> .orFail "a region has no robots"` into a named
`match` (`match found: … with | None => Fail.fail … | Some robots => …`),
and its checks moved into a pure `Region.of` returning a `Result`. The
same holds for `let Some first := xs.head else Fail.fail "empty"`, which
is already a `match` underneath: it gives no fact either (§2).

**The change.** Two parts, one general and one small:

1. **An effectful function may state what its result satisfies**, as a
   theorem in std's existing vocabulary: `Option.orFail.spec: Effect.Always
   (x => option = Some x) (option.orFail msg)` ("every result `orFail` can
   finish with is the one in the option"). When a `let` (or a statement
   line) runs such a call, the lines below get the fact, `xs.head = Some
   first`, for `auto`, `arithmetic`, goals and any proof that names it.
   Std gives specs to its `orFail`s, `need`, `ensure`, `toNatOrFail` and
   the search results; a program gives specs to its own functions the
   same way. This is option (b) below; it works for any function, not a
   list known to the elaborator.
2. **`let … else` and the new form give their facts a name when asked**,
   with the spelling `match` already uses: `let robots := found:
   tiles.positionsWhere (== Robot) |> .nonEmpty |> .orFail "…"`, and
   `let Some first := found: xs.head else Fail.fail "empty"`. Unnamed,
   the fact is still in scope for `auto` and `arithmetic`, and goals list
   it.

**What it should do.** Day 10's `parseRegion` goes back to Matt's three
lines, with `found` passed where the `match` passed it today
**[estimated]**. Every `.orFail`, `need`, `Result.orFail`, `ensure`,
`toNatOrFail` and `Search.orFail` line in AoC and std gives its fact at
once, with no change to the program. The kernel doesn't change. Programs
that don't use the fact keep their terms and hashes (§6.2).

## 1. Where the fact is lost **[source]**

`comp_check_in`'s `Expr::Let` (`crates/elab/src/effects.rs`, line 3243)
elaborates a `let` whose value performs as a computation and calls
`sequence` (line 3772), which binds the name with `cx.bind(name, ty)`, an
opaque variable, and builds `bind c (first => rest)` (`bind_term`, line
1673: `bind`, `bindD`, `bindIn` or `bindDv` by row). The continuation is
an ordinary function of `first`, so nothing relates `first` to `c`.

Two paths already avoid the opaque variable:

- **A value that performs nothing** (`plain_value`, SW-981): a pure `let`,
  transparent, so `first` *is* its value.
- **A `match` whose scrutinee performs nothing** (`performs_nothing`,
  SW-6871, effects.rs line 3398): checked as a pure `match`, so `match h:
  xs.head` gives `h: xs.head = Some first`.

`xs.head |> .orFail "empty"` performs (`Fail`), so neither applies. The
information is in `orFail`'s body, `match option with | Some x => x |
None => Fail.fail msg` (`std/Fail/Fail.sw`), but a bind's continuation
never sees it.

## 2. Probes **[measured]**

A project in the lane's scratchpad (`p1/`, `stitchwort.yaml` with
`sources: [src]`), each namespace checked alone with `STITCHWORT_JOBS=2
check Probe.X`. Every file starts:

```
import Std (Fail, List, Option)

type Headed = { items: List Nat, first: Nat, isHead: items.head = Some first }
```

**`orFail`: no fact.**

```
def viaOrFail (xs: List Nat): {Fail} Headed :=
  let first := xs.head |> .orFail "empty"
  { items = xs, first = first, isHead = ? }
```

```
[GOAL] Warning: in `viaOrFail`
 8 │   { items = xs, first = first, isHead = ? }
   │                                         ╰── xs: List Nat
   │                                             first: Nat
   │                                             ⊢ xs.head = Some first
```

**`let … else`: no fact either**, the same goal with the same context.

```
def viaLetElse (xs: List Nat): {Fail} Headed :=
  let Some first := xs.head else Fail.fail "empty"
  { items = xs, first = first, isHead = ? }
```

**A named `match`: works** (`checked 1 namespace of p1`).

```
def viaMatch (xs: List Nat): {Fail} Headed :=
  match read: xs.head with
    | None => Fail.fail "empty"
    | Some first => { items = xs, first = first, isHead = read }
```

**`auto` sees named facts, not an unnamed `match`'s.** With `def make (xs:
List Nat) (first: Nat) [auto h: xs.head = Some first]: Headed`, `make xs
first` checks in the arm of `match read: xs.head`, and fails in the arm
of an unnamed `match xs.head` and after `let Some first := xs.head else …`:

```
[E-AUTO-STUCK] Error: can't decide `xs.head = Some first` here
 10 │   make xs first
    │ Note: establish it first, with `if h: … then … else …`
```

So an unnamed `match` binds no equation outside `decreasing` definitions,
unlike an unnamed `if` on a decided proposition, whose fact is bound as
`_` ([early-exit.md](early-exit.md) §2.1). Also seen: a record literal
doesn't fill a missing proof field with `auto` (`E-RECORD-FIELD`, "every
field must be given"), and `auto` isn't a term (`E-UNKNOWN-NAME`), so a
proof field always needs the fact by name or a helper with an `auto`
parameter.

## 3. Which forms should carry a fact

From `git grep` over std and docs/syntax.md **[source]**:

| Form | Defined | Fact the lines below should have |
|---|---|---|
| `o.orFail msg`, `o \|> .orFail msg` | `Option.orFail` (Fail.sw:33), via `Fail.need` | `o = Some x` |
| `Fail.need o msg` | Fail.sw:27. It takes an `Option`, not a condition | `o = Some x` |
| `r.orFail` | `Result.orFail` (Fail.sw:58) | `r = Ok x` |
| `Fail.ensure ok msg`, a statement line | Fail.sw:37, returns `()` | `ok = True` |
| `Fail.require ok msg` | Fail.sw:56, returns `ProofBox (ok = True)` | already has it, by its result; `ensure` with a spec makes it unneeded |
| `t.toNatOrFail`, `t.toIntOrFail` | Fail.sw, end | `t.trim.toNat = Some n` (`toInt`) |
| `search.orFail unreachable gaveUp` | `InfiniteGraph.Search.orFail` (AStar.sw:48) | `search = Found x` |
| `search.orNone gaveUp` | AStar.sw:39 | `match r with Some v => search = Found v \| None => search = Unreachable` |
| `Abort.orFail msg prog` | Fail.sw:111 | none worth stating: it is about `prog` |
| `let p := e else x` | a `match` (docs/syntax.md, "`let … else`") | `e = p`, as `match h: e` gives |
| any effectful call | a program's own | whatever its spec says |

`let p <- e` on `Option` and `Result` is `e.flatMap (p => rest)`, pure, and
proofs go through it with `Option.flatMapEqSome`; it isn't part of this
note.

## 4. The options

### (a) Known combinators become a `match`

Elaborate `let x := o.orFail msg` (also `Fail.need o msg`, `r.orFail`) as
`match _: o with | Some x => rest | None => Fail.fail msg`, the term
day 10 writes by hand. `o` performs nothing, so this is exactly SW-6871's
`performs_nothing` path, and the equation comes for free.

- For: small (one recognised shape in `Expr::Let`, reusing `check_match`);
  no std change; `f.unfold` shows a `match`, which proofs already handle.
- Against: the elaborator has to know std's names and their meaning (a
  list to keep in step with std); `Search.orFail`, `toNatOrFail` and every
  program's own helper are left out, so the next helper someone writes
  brings back the reshaping Matt wants gone; the term no longer calls the
  function written, so hovers and `unfold` show something else; `ensure`
  doesn't fit (it isn't a `match` on a value).

### (b) An effectful function with a spec (recommended)

A **spec** is a theorem saying what every result of a call satisfies, in
std's existing `Effect.Always` (`std/Effect/Always.sw`: `Always property c`
holds when every result `c` can finish with satisfies `property`, whatever
its operations answer):

```
theorem Option.orFail.spec ∀ (option: Option a) (msg: Text):
    Effect.Always (x => option = Some x) (option.orFail msg) :=
  match option with
    | Some x => byComputing
    | None => …   -- `Fail.fail`: a `Call` whose answer is `Empty`
```

(The exact statement form, `Always` over `{Fail}`'s `Comp`, is settled in
stage 1; a friendlier surface, `ensures (x => option = Some x)` in the
signature, could come later and elaborate to the same theorem.)

The elaborator connects it with a **dependent bind**, a std definition
next to `Effect.bind` (`std/core/Effect.sw`), by recursion on the
computation:

```
def Effect.bindAlways (comp: Comp op res a) (holds: Always property comp)
    (next: (x: a) → property x → Comp op res b): Comp op res b
  | Done x, holds, next => next x holds
  | Call o rest, holds, next => Call o (y => bindAlways (rest y) (holds y) next)
```

It type-checks because `Always` computes: on `Done x` it is `property x`,
on `Call o rest` it is `∀ y => Always property (rest y)` **[source:
Always.sw, `alwaysBind` is proved the same way]**. With a `bindIn`/`bindD`
twin for each row kind `bind_term` uses.

It has to live in std core, beside `bind`. **[measured]** The same
definition in a program's own namespace is refused: `[E-PROOF-ONLY]
\`Effect.Comp.Done\` takes a computation apart, so it can only be used in
a proof` (probe `BindAlways.sw`, importing `Std.Effect (Comp, Always)`).
And `bind` is more than a std definition **[source]**: it is a registered
builtin (`Bind = "Effect.bind"`, `crates/core/src/registry.rs:543`), which
the evaluator reads through (`bind (Done v) next` is `next v`,
`crates/core/src/value.rs:7548`), the cost counter treats as plumbing
(`env.rs`, `is_effect_plumbing`), and `tailrec.rs` and `time.rs` know by
name. `bindAlways` needs the same entries, or every `.time`, `unfold` and
`@[tailrec]` through it gets worse than through `bind`.

When `let x := f args` (or a statement line `f args`) runs a call whose
function has a spec, `sequence` binds `x` and the fact `h: property x`
(here `xs.head = Some first`, after the lambda is applied), and builds
`bindAlways c (f.spec args) (x h => rest)` instead of `bind c (x =>
rest)`.

- For: general: any function, std or a program's, gets the same treatment
  by stating a theorem; no list of names in the elaborator; the call stays
  as written, so hovers, goals and `unfold` show `orFail`; `ensure` gets
  `ok = True` and `Fail.require`'s `ProofBox` is no longer needed; a spec
  is also a lemma a proof *about* the function can use (with
  `Effect.alwaysBind`).
- Against: more to build (§8): a std combinator per row kind, a way to
  find a function's spec, and the runtime running `bindAlways` as fast as
  `bind`.

**How a spec is found.** Either by name (`f.spec`, as `f.unfold` and
`f.time` are named) or by an attribute on the theorem (`@[spec] theorem
…`). The name is simpler and needs no syntax; the attribute allows
several specs per function. Recommend the name, with one spec per function
(a conjunction where more is needed); it's an implementation detail and
the orchestrator's call unless Matt wants otherwise.

**A variant, (b2): a universal "can return" fact.** Every effectful `let`
could bind `h: Effect.Returns c x` ("`c` can finish with `x`") with no
spec at all, and a proof would turn it into `o = Some x` with a lemma. But
`Returns (o.orFail msg) x` is stuck on `o`, so the lemma is needed every
time, and the proof has to know its name: it moves the work, it doesn't
remove it. Not recommended as the first step; it could come later for
functions without specs.

### (c) Naming the fact

Existing spellings that bind a proof **[source: docs/syntax.md]**:
`match h: e with`, `if h: c then`, `let h: P := proof` (an annotation:
`let h: robots := …` already means "`h` of type `robots`", so it's
taken), `let { proof = h } := Fail.require …`.

Candidates:

1. **`let robots := found: e`**, the name before the value, as `match
   found: e` puts it before the scrutinee. It reads "call the fact about
   this value `found`". After `:=` a bare `name:` isn't valid today
   (an ascription needs brackets, `(e: T)`), so the parse is free.
   `let Some first := found: xs.head else …` names `let … else`'s
   equation the same way. **Recommended.**
2. `let robots (found) := e`: looks like a parameter list, which a local
   function's `let` would also look like.
3. `let robots := e with found`: `with` already ends a `match` and a
   `handle`'s head; a trailing name is easy to miss.
4. Nothing: unnamed only, for `auto` and `arithmetic`. Not enough: a
   record's proof field needs the proof by name (§2).

Unnamed, the fact is bound as `_`, as an unnamed `if`'s is
([early-exit.md](early-exit.md) §2.1), and `auto`, `arithmetic` and `cases`
read it. Goals don't list an unnamed `if` fact today (early-exit.md,
probe `H.sw`); they should list these, as `_: xs.head = Some first`, since
a fact nobody can see is one nobody uses.

**`let … else`'s equation.** It is a `match` underneath, so it needs no
spec, only that its equation be bound: unnamed as `_`, or named with
`found:`. This is the same gap as an unnamed `match` binding no equation
([match-refinement.md](match-refinement.md) S1 proposes a hidden one made
when an arm needs it); `let … else` should bind it always, since the rest
of the block is the arm.

## 5. How Lean does it **[cited]**

- `let some x ← e | alt` in a `do` block (`doLetElse` in
  `src/Lean/Parser/Do.lean`) desugars to `e >>= fun | some x => rest | _
  => alt` (Lean reference, "Sequential Computations"). The alternative is a
  default pattern-match arm; no equation is bound and the syntax has no
  place for a name. Same as Stitchwort's `let … else` today.
- `if h : c then … else …` works in `do` (`doIfProp`: `optional
  (binderIdent >> " : ") >> termParser`), and `match h : e with` too
  (`doMatch` takes `matchDiscr`s, "either `h : tm` or `tm`"; the reference
  states `h : e = p` for the term form). So a Lean user who needs the fact
  writes the `match h :` by hand, which is what day 10 does.
- For proofs *about* a monadic program, Lean has `mvcgen` (`Std.Do`):
  Hoare triples per statement and spec lemmas that discharge them
  (reference, "The mvcgen tactic"). That is outside the program, like
  Stitchwort's `Effect.Always` lemmas; it doesn't put a fact in scope
  inside the program, which is what a proof field needs.

So Lean has (c) only through `match h :`, and no (a) or (b) inside `do`.
(b) is closer to the program logics of Why3 or Dafny, where a callee's
`ensures` clause is assumed after the call; not re-checked here, so
**[recalled]**.

## 6. Interactions

### 6.1 Soundness and the kernel

No kernel rule changes, and `docs/core.md`'s rules don't. `bindAlways`
is an ordinary std core definition by structural recursion on `Comp`,
checked by the kernel; registering it as a builtin beside `Bind`
(`crates/core/src/registry.rs`) pins it by hash and lets the evaluator read
through it, as for `bind`, which is `crates/core` code next to the kernel
and so gets an Opus review (D2364) though it accepts nothing new; the spec is an ordinary theorem; the fact the continuation gets is
`bindAlways`'s argument, so no proof is assumed. A wrong spec can't be
stated, since the kernel checks it. The runtime erases the proof argument
as it erases any proof parameter. (a) and (c) produce `match`es the
kernel already checks.

### 6.2 Terms and hashes

Elaborate with the fact in scope; if nothing below used it, emit the plain
`bind`, as `f.unfold` drops a `match`'s equation that only decrease proofs
used (docs/syntax.md, "A `match` gives its equation"). Then every program
that checks today keeps its terms and hashes, and only programs that use
a fact get `bindAlways`. (Migration cost doesn't count either way, D2303;
this is for readable `unfold`s and goals, not for hashes.) A proof about a
function that uses a fact steps over `bindAlways` with a lemma
`Effect.alwaysBindAlways`, the twin of `alwaysBind`, and with
`bindAlwaysDone` (`bindAlways (Done x) h k = k x h`, by computing).

### 6.3 SW-6871's `performs_nothing` path

Separate and unchanged: a `match` whose scrutinee performs nothing is
pure. For `o.orFail msg`, `o` performs nothing but the call performs, so
the spec path applies; the fact is about `o` as written, because
`comp_app` leaves a pure argument as its term. Where the argument itself
performs (`(ask()).orFail msg`), the argument is bound first and the fact
is about that variable, which is all that can honestly be said.

In the empty row, `in_place` runs a computation where it stands and binds
its value transparently; a spec isn't needed there.

### 6.4 Formatters

Option (b) has no syntax. The name in (c), `let x := found: e`, is syntax:
the Rust formatter prints it as written; the self-hosted formatter
(`tools/fmt`) refuses a file with one, as it refuses `let … else` and `if`
lines, which are outside its slices (D4065, D3688). Bringing it into a
slice is a scope decision for later.

### 6.5 Hints

The hint `let-else` (`L-LET-ELSE`) points a two-arm `match` at `let …
else`; with named equations, a `match h:` whose `h` is used can be pointed
at `let Some x := h: e else …` too, and a `match h: o with | None =>
Fail.fail m | Some x => …` at `let x := h: o.orFail m`. Swept across
aoc/std/rogue/tools/fmt as hints are.

## 7. What it does to day 10

```
def parseRegion (section: Text): {Fail} Region :=
  let tiles := section |> parseGridWith […]
  let robots := found: tiles.positionsWhere (== Robot) |> .nonEmpty |> .orFail "a region has no robots"
  let listed := List.toListOfNonEmpty (tiles.positionsWhere (== Robot)) robots found
  …
```

`found: (tiles.positionsWhere (== Robot)).nonEmpty = Some robots`, the
equation `Region.of`'s `match found:` gives today **[estimated: not
built]**. Whether day 10 moves back is the AoC session's call.

## 8. Stages and size **[estimated, agent time]**

| | Stage | Model | Time |
|---|---|---|---|
| 1 | Std: `Effect.bindAlways` and its row twins next to `bind`/`bindIn`/`bindD`/`bindDv` in `std/core/Effect.sw`; `bindAlwaysDone`, `alwaysBindAlways`; registered beside `Bind` in `crates/core/src/registry.rs`, read through in `value.rs` as `bind` is, counted as plumbing, known to `tailrec.rs` and `time.rs`; std core's pins | Opus (std core, next to the kernel) | 60 to 90 min |
| 2 | Std specs: `Option.orFail`, `Fail.need`, `Result.orFail`, `Fail.ensure`, `Text.toNatOrFail`/`toIntOrFail`, `Search.orFail`/`orNone` | Sonnet | 30 to 45 min |
| 3 | Elaborator: in `Expr::Let` and statement lines, find `f.spec` for the call's head, bind the fact unnamed, emit `bindAlways` only when used; goals list the fact; tests (accept, goals, reject for a spec that doesn't fit) | Opus | 60 to 90 min |
| 4 | Naming, `let x := h: e` and `let p := h: e else …`; `let … else` binds its equation unnamed; Rust formatter rule; `tools/fmt` refuses; docs/syntax.md, the guide | Opus (syntax) | 45 to 60 min |
| 5 | Hints of §6.5 and the sweep | Sonnet | 30 to 45 min |

Stage 4's `let … else` equation needs nothing from 1 to 3 and could go
first. Option (a) alone would be about 45 minutes, for a narrower result.

## 9. Questions for Matt

- **D?: Should an effectful call's result carry facts through a spec the
  function states (option b), rather than the elaborator turning known
  std combinators into `match`es (option a)?** [rec: yes, (b): it covers
  any function, std's and programs' own, and keeps the call as written;
  (a) covers four std names and brings back the reshaping for the next
  helper]
- **D?: Is the fact named by writing the name before the value, `let
  robots := found: e` (and `let Some x := found: e else …`), mirroring
  `match found: e`?** [rec: yes; unnamed it is `_`, read by `auto` and
  `arithmetic`]
- **D?: Should goals list unnamed facts (`_: xs.head = Some first`), for
  these and for an unnamed `if`'s, which they hide today?** [rec: yes]

## 10. Sources

- Lean reference, "`do`-Notation: Syntax" (sequential computations,
  control structures), version 4.35.0:
  https://lean-lang.org/doc/reference/4.35.0/Functors___-Monads-and--do--Notation/Syntax/
- Lean source, `src/Lean/Parser/Do.lean` (`doLetElse`, `doIfProp`,
  `doMatch`), master at `428a4cc36f11` (20 November 2026):
  https://github.com/leanprover/lean4/blob/master/src/Lean/Parser/Do.lean
- Lean reference, "The `mvcgen` tactic", 4.32.2:
  https://lean-lang.org/doc/reference/4.32.2/The--mvcgen--tactic/Overview/
- Stitchwort: `crates/elab/src/effects.rs` (`Expr::Let`, `sequence`,
  `bind_term`, `performs_nothing`), `crates/elab/src/std/Fail/Fail.sw`,
  `crates/elab/src/std/Effect/Always.sw`, `crates/elab/src/std/core/Effect.sw`,
  `crates/elab/src/std/InfiniteGraph/AStar.sw`, docs/syntax.md ("`let …
  else`", "`Fail` and `Result`"), [early-exit.md](early-exit.md),
  [match-refinement.md](match-refinement.md).

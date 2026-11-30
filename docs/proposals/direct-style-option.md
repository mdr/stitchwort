# Staying inside `Option`: a direct style for code that may give up (SW-5285)

**Status:** proposal, 30 November 2026. Nothing is built. A paper note; the
probes ran against the release binary at `d99e356f7`, and the examples in
new syntax are sketches. Claims are marked **[measured]** (a command over the
repo, or a probe file checked today, §3), **[read]** (read in the file named),
**[verified]** (fetched from the source in "Sources" today) or
**[unverified]**.

**As built (SW-5291, 30 November 2026):** A′ as recommended, D3823. `let p
<- e` (or `←`) in any block lowers to a dot call on `e` of a method only
the parser can name, which dot notation looks up only on `Option` and
`Result`, as `Std.Option.flatMap`/`Std.Result.flatMap`, or `map` when the
rest is `Some r`/`Ok r` written out; another type is `E-BIND-TYPE` (a list's
note points to comprehensions), a last line `Some …` on a `Result` (or `Ok …`
on an `Option`) is `E-BIND-END`, a refutable pattern `E-LET-REFUTABLE`, and
a comprehension's `let` refuses `<-` (`E-PARSE`). `<-` stays two tokens;
`←` is a new token the parser reads as the same arrow (also in `rewrite`).
`tools/fmt` refuses it. See docs/syntax.md, "`let p <- e`".

Matt, on AoC 2018 day 4: "there is the friction at every step where we have
to go either into option or out of option."

## In short

- **The problem.** A function that returns an `Option` and takes two or
  three steps that may each find nothing is written today in one of three
  ways, all with a cost per step: a `flatMap` holding a `map` (a lambda and
  a bracket per step), a staircase of `match … | None => None`, or `Abort`
  (a wrapper to get in, `.orAbort` to get out of each step's `Option`).
  The repo votes with its feet: `aoc/` has 28 `flatMap` lines and 29
  `| None => None` arms in `Option` functions, and one program that uses
  `Abort`; the proved formatter has 37 `| None => None` and 18
  `| Err m => Err m` arms and no `Abort` **[measured]**.
- **The change (recommended).** A `let` that binds through an `Option` or a
  `Result`, written with an arrow, in any block; no `do` and no wrapper:

  ```
  -- now
  def solvePart1 (naps: List Nap): Option Nat :=
    let sleepiest := naps.groupBy .guard |> .toList |> .maxBy (((_, guardNaps)) => guardNaps.sumBy .length)
    sleepiest |> .flatMap (((guard, guardNaps)) => mostAsleepMinute guardNaps |> .map (minute => guard * minute))
  -- proposed
  def solvePart1 (naps: List Nap): Option Nat :=
    let (guard, guardNaps) <- naps.groupBy .guard |> .toList |> .maxBy (((_, guardNaps)) => guardNaps.sumBy .length)
    let minute <- mostAsleepMinute guardNaps
    Some (guard * minute)
  ```

  `let p <- e` followed by the rest of the block means `e.flatMap (p =>
  rest)`: if `e` is `None` (or an `Err`), that is the block's value. It is
  Matt's mock-up A without the `do`, and what OCaml's `let*` is.
- **What it should do.** The step costs nothing (`<-` in place of `:=`),
  getting in costs nothing, and the only mark left is the `Some` on the
  last line. It is the same term a person writes by hand today, so the
  kernel sees nothing new, hashes of rewritten code don't move, and proofs
  use `Option.flatMapEqSome` and `cases` as they do now. It also covers
  `Result`, where it forwards the error.
- **`Abort` and `Fail` stay**, for what a bind can't do: giving up from
  inside a helper or a loop (`keys.map (key => need (m.get key))`), and
  mixing with other abilities. This is the comprehension decision again
  (D3793): sugar that means the plain calls for the simple shape, the
  ability for the rest.
- **Runner-up: Matt's mock-up C**, `e?` with the handler implied by the
  declared type. It reads shortest and it handles loops, but it puts a
  handler term under every such function, which shows in goals as
  `Std.Effect.foldComp … handlePlus …` **[measured]**, and choosing the
  handler from the declared type changes what type the body is checked
  against, which is the kind of elaboration-order dependence the
  postponement work removed.

## 1. The problem

Three steps, each of which may find nothing, and a result made from all
three. The repo writes this four ways **[read]**:

```
-- 1. flatMap and map (aoc/src/Aoc/Year2024/Day24/Day24.sw:93)
values.get gate.left |> .flatMap (left => values.get gate.right |> .map (right => gate.operation.apply left right))

-- 2. a staircase of matches (tools/fmt/src/Fmt/LaysKinds.sw:81)
match laysKinds doc kinds with
  | None => None
  | Some after => laysAllKinds rest after

-- 3. Abort (aoc/src/Aoc/Year2025/Day07/Day07.sw:69, with its wrapper at :44)
def parseManifold (lines: List Text): {Abort} Manifold :=
  let width := gridWidth lines
  let (rowIndex, columnIndex) := findStart lines |> .orAbort
  let start := Fin.ofNatCheck width columnIndex |> .orAbort
  { width, start, rows = (lines.drop (rowIndex + 1)).map (splitterRow width) }
def parseManifoldOption (lines: List Text): Option Manifold := toOption (() => parseManifold lines)

-- 4. Fail, with the row in the type all the way to `main` (187 definitions in aoc/)
def parseRecords (input: Text): {Fail} List Record := Parse.eachLine input record
```

Counts, over `aoc/`, `games/rogue`, `tools/fmt` and std (1,035 `.sw` files)
**[measured: `grep`/`awk` over the tree; "in an `Option` definition" means
under a `def` header whose result is `Option …`, so these undercount local
uses and are approximate]**:

| | aoc | tools/fmt | std | rogue |
|---|---|---|---|---|
| `.flatMap` lines in an `Option` definition | 28 | 1 | 4 | 0 |
| `\| None => None` arms in a `def` | 29 | 37 | 6 | 0 |
| `\| Err m => Err m` arms in a `def` | 0 | 18 | 6 | 0 |
| `.orAbort` | 2 | 0 | 4 | 0 |
| `toOption (() =>` outside tests and theorems | 1 | 0 | 1 | 0 |
| definitions with `Abort` in their row | 1 | 0 | 8 | 0 |
| definitions with `Fail` in their row | 187 | 45 | 18 | 0 |
| `.orFail` | 36 | 0 | 17 | 0 |
| `toResult (() =>` in theorem statements and proofs | 199 | 12 | 123 | 0 |

What the counts say:

- **`Fail` works.** A function that fails with a message says `{Fail}` and
  is called in direct style; nobody goes into `Result` until a test or a
  theorem. That half of the problem is solved, and nothing below changes it.
- **`Abort` isn't used.** One AoC program has it. Where code wants an
  `Option` back, people write `flatMap` or `match` instead, 57 places in
  `aoc/` and 38 in the formatter.
- **Why `Option` and not `{Abort}`:** an `Option`-returning function can be
  compared in a test (`solvePart1 [] == None`) and named in a theorem
  (`f x = Some v`). A `{Abort} Nat` can do neither without a wrapper: that
  is what the 199 `toResult (() => …)` in AoC's theorems are, for `Fail`.
  So the functions with this friction are the ones kept in `Option`
  *because* `Option` is the type tests and proofs want. That matters for
  the choice in §4: what such a function's body becomes in the kernel is
  what its proofs see.

## 2. What other languages do

Fetched today by a research agent from the sources listed at the end, each
claim against its page; two I fetched myself ([H1], [R3]). Everything here
is **[verified]** unless it says otherwise.

| Language | Syntax | Becomes | The exit is chosen by | Inside a lambda |
|---|---|---|---|---|
| Lean 4 | `do`, `let x ← e`, nested `(← e)` | `e >>= fun x => …` [L1] | the monad of the enclosing `do` | a nested action lifts to the nearest `do`; not out of an `if` branch [L3] |
| Idris 2 | `!e` | bound "as high as possible within its current scope" [I1] | the `>>=` in scope | a lambda body starts a new scope (read from the desugarer; the docs don't say) [I2] |
| Haskell | `do`, `p <- e` | `e >>= \p -> …`; a pattern that fails calls `fail` [H1] | the monad instance | a lambda is just a term |
| Scala | `for (p <- e) yield r` | `flatMap`/`map`/`withFilter` on `e`'s type [S3] | the generator's methods | nothing to exit |
| Scala 3 | `boundary: … break(v)` | a stackless exception to the `boundary` [S4] | an explicit block | exits the `boundary`, through the lambda |
| F# | `b { let! x = e; return r }` | `b.Bind(e, fun x -> …)` [F3] | the builder named | `let!` is only for the block's own statements (inferred) |
| OCaml | `let* x = e in r` | `( let* ) e (fun x -> r)` [O1] | whichever `let*` is in scope | the body is an ordinary function |
| Rust | `e?` | `match Try::branch(e)`, `return` on the break [R4] | the function's return type [R5] | exits the closure, not the function [R6] |
| Rust | `let p = e else { … }` | the `else` must diverge [R3] | written out | — |
| Swift | `try e` in a `throws` function; `try?`; `guard let … else`; `a?.b` | propagation; `nil`; early exit; the chain gives `nil` [W1] | the `throws` declaration, or a `do`/`catch` | a closure with `try` becomes throwing itself [W2] |
| Roc (0.1.0) | `e?` | a `match` whose `Err` branch is `return Err(…)` [RC1] | "the enclosing function" [RC2] | the lambda is the function (inferred) |
| Zig | `try e` | `e catch \|err\| return err` [Z1] | the function | — |
| Kotlin | `a?.b`, `a ?: return x` | null on a null receiver; `return` is an expression [KT1] | the function | a `return` in a lambda is legal only if the callee is `inline` [KT2] |
| Koka | `with handler …` then the rest | `with f(a); body` is `f(a, fn(){ body })` [K1] | the innermost handler | exits to the handler, through the lambda |
| Effekt | `try { … } with exc { … }` | a handler that doesn't resume [EF1] | the `try` | as Koka |
| Unison | `toOptional! do …`, `Optional.toAbort` | library handlers over `Abort` [U1] | the handler | as Koka |
| Frank | `abort!` in direct style | "an operator that handles no commands" is a function [FR1] | the handler | as Koka |
| Gleam | `use x <- f(a)` | the rest of the block is `f`'s last argument [G1] | the function named | — |

What matters for Stitchwort:

- **Three families.** (1) *Bind sugar*: Lean, Haskell, Idris, Scala's
  `for`, F#, OCaml, Gleam: the rest of the block becomes a function passed
  to a bind; the kernel or core language sees `bind`. (2) *Return sugar*:
  Rust, Roc, Zig, Swift, Kotlin: an early `return` from the function, picked
  by its declared type. (3) *Handlers*: Koka, Effekt, Unison, Frank: an
  ordinary call that performs an operation, and a handler somewhere outside.
  Stitchwort's `Abort` is family 3. Mock-ups A and B are family 1; C and D
  borrow family 2's look for family 3's mechanism.
- **No effect language has an operator for "the value of this `Option`, or
  give up".** Koka has `unjust`/`expect` (`maybe<a> -> exn a`) [K2], Effekt
  `value` and `option { … }` [EF2], Unison `Optional.toAbort` and
  `toOptional!` [U1]: library functions, as `Option.orAbort` and
  `Abort.toOption` are. Their only sugar is general: Koka's `with`,
  Unison's `do`. So Stitchwort today is where the state of the art is for
  its family; the friction Matt names is the family's.
- **Family 2 depends on the declared type, and the closure is the
  function.** Rust: `?` "can only be used in functions whose return type is
  compatible" [R5], and in a closure the compiler says "the `?` operator can
  only be used in a closure that returns `Result` or `Option`" [R6]. A
  block-scoped version, `try { }`, has been unstable for years and is still
  split over what type the block has [R7]. Rust converts errors with
  `From::from` and has no `Option`-to-`Result` conversion [R8]; Roc
  documents none, and writes the mapping, `x ? f` [RC1].
- **Lifting a step out of an expression is where bind sugar bites.** Idris
  lifts `!e` "as high as possible" [I1]; Lean's authors chose "always … to
  the enclosing do block" instead, to be more predictable [L2], and still
  have to refuse a nested action in an `if` branch, since lifting it would
  run it unconditionally [L3]. OCaml's `let*` and Gleam's `use` have no
  nested form and no such rule: a step is a statement.
- **`do` grows.** Lean's has `return`, `let mut`, `for`/`break`/`continue`
  and `try`/`catch`, elaborated through `StateT` and `ExceptT` (CPS
  versions in the implementation) [L1][L2]. That is a language for
  imperative code inside a pure one, which Stitchwort does with abilities.
  Lean also has `let some x ← e | fallback` [L1], candidate F inside `do`.
- **Proofs about bind code in Lean** are by the monad laws as `simp`
  lemmas, with `cases` and `induction` [L2][L4]; for larger programs, a
  Hoare logic (`Std.Do`, `mvcgen`, Lean 4.22, August 2025) that turns a
  triple into pure conditions, already being replaced by `vcgen` in 4.35
  (October 2026) [L5][L6]. For `Option` alone none of that is needed:
  `bind` on a known constructor computes.
- **Roc changed four times in about a year**: `Task` with backpassing; a
  `!` suffix that meant `Task.await` (April 2024) [RC3]; `try` and `return`
  keywords (November 2024) [RC4]; then `Task` removed, `!` "no longer an
  operator but just a suffix" on effectful functions' names, `?` returning
  early "just like Rust", and calls with parentheses (alpha2, January 2025)
  [RC5]. Roc 0.1.0's tutorial has `e?`, `e ? f` and `e ?? default` [RC1].
  The backpassing deprecation date (August 2024) is **[unverified]**.
- **Optional chaining** (`?.` in Swift, Kotlin, C#, JavaScript) exits only
  its own chain. Stitchwort's `x.map .field` and `|> .flatMap (.get
  column)` cover it; not pursued.
- **Not verified:** Lean's exact rule for a nested action under `fun`;
  Verse's failure contexts; what a typed-error `Raise` in Kotlin's Arrow
  compiles to; any criticism of OCaml's or F#'s forms in a primary source.

## 3. What works today (probes)

Probe files: `lane-5285/probe/src/Probe/*.sw` in the scratch folder, checked
with the release binary. All **[measured]**.

**Day 4 in each style.** All four check and pass the puzzle's example
(answer 240) and the empty case:

```
def part1Abort (naps: List Nap): Option Nat := Abort.toOption (() =>
  let (guard, guardNaps) := naps.groupBy .guard |> .toList |> .maxBy (((_, guardNaps)) => guardNaps.sumBy .length) |> .orAbort
  let minute := mostAsleepMinute guardNaps |> .orAbort
  guard * minute)

def part1Row (naps: List Nap): {Abort} Nat :=
  let (guard, guardNaps) := naps.groupBy .guard |> .toList |> .maxBy (((_, guardNaps)) => guardNaps.sumBy .length) |> .orAbort
  guard * (mostAsleepMinute guardNaps).orAbort

def part1Fail (naps: List Nap): Result Nat Text := Fail.toResult (() =>
  let (guard, guardNaps) := naps.groupBy … |> .maxBy (…) |> .orFail "nobody slept"
  let minute := mostAsleepMinute guardNaps |> .orFail "no minutes"
  guard * minute)
```

So mock-up D exists today as a word: `need e` is Idris's `!e`, and
`e.orAbort` is mock-up C's `e?`. What neither mock-up has today is the
implied handler.

**Other facts the designs rest on:**

- `.orAbort` inside a lambda passed to `List.map`, under one handler, gives
  up on the whole block: `Abort.toOption (() => keys.map (key => m.get key
  |> .orAbort))` checks. A `flatMap`-based form can't do this.
- `.orAbort` with no handler and no `Abort` in the row is `E-ABILITY`, "this
  may perform `Abort`, which isn't allowed here … add `Abort` to the
  function's type, or handle it". A handler given a block instead of a
  thunk (`Abort.toOption ((m.get a).orAbort + 1)`) gets the same error:
  there is no automatic thunk.
- A `let` whose pattern may not match is `E-LET-REFUTABLE` ("use `match` to
  say what happens otherwise"), and `let Some x := e else None` is
  `E-PARSE`. Both spellings are free.
- A recursive call inside the lambda of an `Option.flatMap`, and inside a
  handler's thunk, passes the termination check (`allBind`, `allAbort` in
  `Probe/Rec.sw`). So the formatter's `laysAllKinds` could be written
  either way.
- `Option.flatMap`'s function is pure: `(f: a → Option b)`
  (`crates/elab/src/std/Option/Option.sw:6` **[read]**). `Result.flatMap`
  too (`Result/Result.sw:17`). `List.map` and `List.flatMap` take any row.
- There is no `Monad` or `Functor` interface in std (`grep` for `interface
  (Monad|Functor|Applicative)` finds nothing), and no ability that carries
  an error of any type: `Fail`'s is `Text`.
- `!` is the token `¬`: boolean not and the proposition `Not`, told from a
  binary use by spacing (`crates/syntax/src/negation.rs` **[read]**). `?`
  is a goal, "anywhere an expression can" go, and `f ?` is `f` applied to a
  goal **[measured]**. `<-` is a token already (the direction mark in
  `rewrite a, <- b`).

**Proofs: the same function three ways.** `viaMatch` (the staircase),
`viaChain` (`flatMap`/`map`) and `viaAbort` (`toOption` over two
`.orAbort`s), each `m.get a` then `m.get b` then `x + y`:

- `cases` proves `h: f m a b = Some v ⊢ m.get a ≠ None` for all three, and
  proves the three equal to each other. For proofs `cases` can finish,
  the style makes no difference.
- By hand, after `match e: m.get a with | Some x => ?`, the hypothesis
  left over is:

  | Style | `h` in the `Some x` case |
  |---|---|
  | `flatMap`/`map` | `(m.get b).map (y => x + y) = Some v` |
  | staircase | `(match m.get b with …) = Some v` |
  | `Abort` | `Std.Effect.foldComp (x => Some x) (Std.Effect.handlePlus (Abort.%elim (u k => None)) (o k => k (Std.Effect.sigReply Std.Effect.sigId o (Std.Effect.runPure (Call (Std.Effect.sigInject Std.Effect.sigId o) (y => Done y)))))) (Std.Effect.bind (Abort.need (m.get b)) (y => Done (x + y))) = Some v` |

  The `Abort` line is `Abort.toOption (() => need (m.get b) + x) = Some v`
  with the handler unfolded; nothing folds it back. The same happens after
  a `rewrite` with an induction hypothesis (`sameAbort` in `Probe/Rec.sw`:
  the goal is an instance of `Abort.toOptionNeed`, printed as `foldComp …`).
- std has the lemmas to avoid that: `Abort.needEqSome`, `ensureEqSome`,
  `thenEqSome` read a block that gave `Some v` one step at a time, and
  `Abort.toOptionThen` turns a block into `Option.flatMap`
  (`Abort/Abort.sw` **[read]**). With them the leftover is `rest:
  Abort.toOption (arg => Std.Effect.bind (Abort.need (m.get b)) (y => Done
  (x + y))) = Some v`: readable, but in the vocabulary of `Effect.bind`
  and `Done`, not of the program. The `flatMap` form needs one lemma,
  `Option.flatMapEqSome`, and stays in the program's words.

So: proofs about a handler block are possible and have a library, but the
`flatMap` form is the one whose goals read like the source. The formatter's
proofs chose the staircase; none chose `Abort`.


## 4. The candidates, against Stitchwort

Every design answers three questions, and they can be chosen separately:

1. **The mark on a step:** a method (`.orAbort`, today), a postfix `?`, a
   prefix `!`, or the binding arrow itself (`<-`).
2. **Getting in:** a handler call (today), a block keyword (`do`, `for`), a
   handler implied by the declared type, or nothing.
3. **What the kernel gets:** a handler over a computation (`Abort`,
   `Fail`), or the `flatMap` calls.

The third is the one that is hard to reverse, because proofs are written
against it.

| | Step | Getting in | Kernel gets | Exit lands at |
|---|---|---|---|---|
| A. `do` with `←` (Lean) | `←` | `do` | `flatMap` | the `do` block |
| **A′. `let p <- e` in any block** | `<-` | nothing | `flatMap` | the rest of the block |
| B. `for … in … =>` over `Option` (Scala) | `in` | `for` | `flatMap`/`map` | the `for` |
| C. postfix `e?`, implied handler (Rust, Roc) | `?` | declared type | handler | the function |
| D. prefix `!e`, implied handler (Idris) | `!` | declared type | handler | the function |
| E. `with handler` line (Koka) | `.orAbort` | one line | handler | the handler |
| F. `let p := e else alt` (Rust, Swift `guard`) | pattern + `else` | nothing | `match` | the rest of the block |
| G. comprehensions over any monad | `in` | brackets | `flatMap` by type | the brackets |

### A′. `let p <- e` (recommended)

**Meaning.** In a block, the statement `let p <- e` followed by lines
`rest` is `e.flatMap (p => rest)`, for `e` an `Option` or a `Result`. The
block's type is the `Option` or `Result` itself, so the last line is one:
`Some (guard * minute)`, or another `Option`-valued call. Nothing else is
new. `p` is any pattern a lambda takes, so it must match every value (`let
(guard, guardNaps) <- …`). The arrow may be used in any block, including a
`match` arm's and a lambda's; what it skips on `None` is always the rest of
*that* block, which is visible on the page.

- **Elaboration.** A syntactic lowering to the method call
  `e.flatMap (p => rest)`, by the library's full names once `e`'s type is
  known (`Std.Option.flatMap`, `Std.Result.flatMap`), as comprehensions
  lower to `List.flatMap` (D3793). A final bind whose rest is literally
  `Some r` (or `Ok r`) lowers to `e.map (p => r)`, so the usual hand-written
  nest and its rewrite are the same term with the same hash, as with
  comprehensions. The two differ only up to a case split otherwise (`pair`
  and `pairMap` in `Probe/Rec.sw`, equal by `cases` **[measured]**).
- **How the exit is chosen.** By `e`'s type, which picks `Option.flatMap`
  or `Result.flatMap`; the declared type isn't consulted. `Option` and
  `Result` only: a `List` there is an error that points at comprehensions,
  so "`<-`" never means a loop. No `Monad` interface is needed or added.
- **Inference and order.** The lowered term is a method call on `e`, which
  is what the elaborator already does for `x.flatMap (…)`, including the
  queued `.field` when `e`'s type isn't known yet (postponement.md §5.5
  **[read]**). The expected type flows into `rest` through `flatMap`'s
  result exactly as it does in today's hand-written nest. No new item kind,
  no retry.
- **Proofs.** Goals show `Option.flatMap`/`map`, the best-reading of the
  three forms in §3; `Option.flatMapEqSome`, `Result.flatMapEqOk` and
  `cases` apply unchanged. Recursion in `rest` passes the termination check
  (§3).
- **Errors.** `e` not an `Option`/`Result`: "`<-` reads an `Option` or a
  `Result`; this is a `List Nat` (for lists, a comprehension)". The last
  line not an `Option`: today's `E-TYPE-MISMATCH` from `flatMap`, with a
  note "a block that binds with `<-` ends in an `Option`: `Some (…)`". A
  pattern that may not match: `E-LET-REFUTABLE`, as for `:=`. An effect in
  `rest`: `E-ABILITY` with a note to use `.orAbort`/`.orFail` there.
- **Formatters.** Rust: a `let` statement with another operator; one line
  of layout. `tools/fmt`: refuses a file containing one, as it does
  comprehensions; moving it into a slice is scope, Matt's (D3688). The
  formatter's own source could use it whatever its slices accept.
- **Syntax budget.** No new keyword; `<-` exists as a token. The Unicode
  spelling `←` would be a thirteenth entry in D1200's fixed list.
- **`.orAbort` stays** as it is, for `{Abort}` code.
- **Limits.** (1) `rest` must be pure, because `Option.flatMap`'s function
  is; in a `{Fail}` or `{IO}` function, use `.orFail`/`.orAbort`, as now.
  Making `flatMap` take any row, as `List.map` does, would lift this later.
  (2) No bind inside an expression: `guard * (<- mostAsleepMinute g)` isn't
  proposed. Lean's nested `(← e)` needs a lifting rule with known
  surprises (§2). One `let` per step. (3) A step inside a loop needs the
  ability: `keys.map (key => let v <- m.get key; …)` exits only the
  lambda. (4) `Result` steps must share an error type; no conversion.

### A. `do` with `←`

A′ with a keyword in front. Lean needs `do` because a Lean term has no
statements; Stitchwort's blocks already do. A `do` would buy a place to
hang more (`return`, `for`, mutable variables, `try`), which is how Lean's
`do` grew into a second language inside the first (§2); Stitchwort has
abilities for those. If Matt wants the block marked for readers, `do` is a
cheap addition to A′, and the elaboration is the same.

### B and G. `for` over `Option`; comprehensions over any monad

```
def solvePart1 (naps: List Nap): Option Nat :=
  for (guard, guardNaps) in naps.groupBy … |> .maxBy (…), minute in mostAsleepMinute guardNaps => guard * minute
```

Same kernel term as A′. Against it: comprehensions.md §4.4 decided "an
`Option` isn't a source", because one syntax would show different
functions in goals, and brackets that always give a `List` are easy to
read. A `for` without brackets that gives an `Option` (or `Result`, or
whatever has a `flatMap`) undoes that the day after it was decided. It also
reads as a loop where there is none, puts every step on one line or in one
bracket, and can't interleave ordinary lines (a `match` between two steps,
as in `formatWithin` in §5). G in full (any type with `flatMap`) needs
either an interface over type constructors, which std doesn't have, or
Scala's dispatch by method name, which §4.4 turned down.

### C. Postfix `e?`, the handler implied by the declared type (runner-up)

**Meaning.** `e?` is `e.orAbort` on an `Option` and `e.orFail` on a
`Result _ Text`. A definition whose declared result is `Option T` and whose
body uses `?` is wrapped in `Abort.toOption`; `Result T Text`, in
`Fail.toResult`; with `{Abort}` or `{Fail}` in its row, nothing is wrapped.

- **Elaboration.** The `?` itself is trivial: a method call, no lifting,
  because in an ability language `need e` is an ordinary call and
  evaluation order does the rest. This is C's real strength over every
  `flatMap`-based form: `f (a?) (b?)`, `xs.map (x => (g x)?)` and `?`
  under an `if` all mean what they say, and exit the function (through the
  lambda, if the lambda's row allows it; else `E-ABILITY`). Rust's `?`
  exits only the closure (§2).
- **The implied handler is the risk.** Matt's mock-up ends in `guard *
  (mostAsleepMinute guardNaps)?`: a `Nat` where the declared type says
  `Option Nat`. So the body is checked against `T`, not `Option T`, when
  the handler is implied, and against `Option T` when it isn't. That has
  to be decided before the body is elaborated, since the expected type
  flows in. The choices:
  - *by the presence of a `?` in the body's text*: adding one `?` to a
    working function changes the type of its last line, and a `?` that
    sits under an explicit handler inside the body triggers it wrongly;
  - *by trying one and then the other*: the catch-and-retry that
    postponement.md §5.11 removed;
  - *Rust's way*: the body is always an `Option T`, the last line keeps
    its `Some`, and the implied handler is "`None` if it gave up". This is
    sound and order-independent, and loses the mock-up's last line.
- **Proofs.** Every such function's body becomes a handler over a
  computation. §3 shows what that does to goals. The lemmas exist, and
  `cases` copes; but these are exactly the functions kept in `Option` for
  the sake of proofs (§1), and they would all move to the form whose goals
  read worst. A printer that folds `foldComp … handlePlus …` back to
  `Abort.toOption (…)` would help and is worth having anyway (§7).
- **Syntax.** `?` is the goal. `e?` must be told from `e ?` by spacing,
  as `-x` and `!x` are told from binary uses today. Juxtaposition makes it
  bind oddly: in `xs.get i?` the `?` belongs to `i`, so real uses are
  bracketed, `(xs.get i)?`, and a pipeline has to be wrapped whole, as in
  the mock-up's `(… |> .maxBy (…))?`, where `|> .orAbort` needs no
  bracket. Rust and today's Roc write calls with parentheses, so their
  `f(x)?` has no such question (§2).
- **Errors.** A `?` on an `Option` in a `Result` function needs a message:
  "use `.orFail "…"`". `Result` with an error that isn't `Text` has no
  ability to stand on (§3), so no conversion story either.
- **Formatters, `.orAbort`.** As A′ for the formatters. `.orAbort` and
  `e?` would be two spellings of one thing; one should go.

### D. Prefix `!e`

C with a different mark. `!` is `¬` (§3): `!found` is "not found" today,
and `!m.isEmpty` is in use. Idris can afford it because its boolean not is
the function `not`. Not a candidate while `!` negates. `need e` is the same
thing in a word, and exists.

### E. A `with handler` line

Koka's `with`: the rest of the block becomes the handler's thunk (§2).

```
def solvePart1 (naps: List Nap): Option Nat :=
  with Abort.toOption
  let (guard, guardNaps) := naps.groupBy … |> .maxBy (…) |> .orAbort
  let minute := mostAsleepMinute guardNaps |> .orAbort
  guard * minute
```

The honest version of C's implied handler: explicit, so no inference
question; general, so it serves every handler (`Fail.context "line 3"`,
`State.runThen`, `Each.collect`); the same term as today's wrapper. It
fixes "getting in" and leaves each step's `.orAbort`. Worth having on its
own merits if handler thunks keep nesting, but it doesn't answer Matt's
complaint, and it leaves the proof picture as it is for `Abort`.

### F. `let p := e else alt`

```
def solvePart1 (naps: List Nap): Option Nat :=
  let Some (guard, guardNaps) := naps.groupBy … |> .maxBy (…) else None
  let Some minute := mostAsleepMinute guardNaps else None
  Some (guard * minute)
```

Rust's `let … else` and Swift's `guard let` (§2): `match e with | p => rest
| _ => alt`. It is the staircase laid flat, so it is what the formatter's
38 sites would use with no change to their terms or proofs, and it takes
any pattern and any way out (`else Err "outside slice 6a"`, `else
Fail.fail …`). But each step pays twice (`Some` and `else None`), which is
the friction Matt named, and the `else` can't see what didn't match, so an
`Err` can't be passed on. A good small feature beside A′ (it would replace
`E-LET-REFUTABLE`'s "use `match`"), not the answer to this question.
D3795's rule carries over: a pattern that may not match is never silent, so
no "`else None` implied".

### Comparison

| | A′ `<-` | C `?` | E `with` | F `else` |
|---|---|---|---|---|
| Day 4 part 1 | 3 lines, no nesting | 2 lines, two brackets | 4 lines | 3 lines |
| Marks per step | 0 | 1 (+ brackets) | 1 (`.orAbort`) | 2 |
| Getting in | free | free (implied) | 1 line | free |
| Kernel term | today's `flatMap` | handler | handler | `match` |
| Goals (§3) | program's words | `Effect.bind`/`foldComp` | same as C | elided `match` |
| `Result` | yes, same error type | `Result _ Text` only | via `Fail` | no forwarding |
| Step inside a loop or helper | no (use the ability) | yes | yes | no |
| With other abilities | no (pure rest) | yes | yes | yes |
| Elaboration risk | none new | the implied handler | none | none |
| New syntax | `let p <- e` | `e?`, spacing rule | `with` statement | `else` on `let` |

## 5. Real sites, before and after

For A′ and C. C is shown as in Matt's mock-up (the last line unwrapped).

**AoC 2018 day 4, `solvePart1`** (`Day04.sw:119`):

```
-- now
def solvePart1 (naps: List Nap): Option Nat :=
  let sleepiest := naps.groupBy .guard |> .toList |> .maxBy (((_, guardNaps)) => guardNaps.sumBy .length)
  sleepiest |> .flatMap (((guard, guardNaps)) => mostAsleepMinute guardNaps |> .map (minute => guard * minute))
-- A′
def solvePart1 (naps: List Nap): Option Nat :=
  let (guard, guardNaps) <- naps.groupBy .guard |> .toList |> .maxBy (((_, guardNaps)) => guardNaps.sumBy .length)
  let minute <- mostAsleepMinute guardNaps
  Some (guard * minute)
-- C
def solvePart1 (naps: List Nap): Option Nat :=
  let (guard, guardNaps) := (naps.groupBy .guard |> .toList |> .maxBy (((_, guardNaps)) => guardNaps.sumBy .length))?
  guard * (mostAsleepMinute guardNaps)?
```

**AoC 2024 day 24, `Gate.fire`** (`Day24.sw:92`):

```
-- now
def Gate.fire (gate: Gate) (values: Values): Option Bool :=
  values.get gate.left |> .flatMap (left => values.get gate.right |> .map (right => gate.operation.apply left right))
-- A′ (the same term as now)
def Gate.fire (gate: Gate) (values: Values): Option Bool :=
  let left <- values.get gate.left
  let right <- values.get gate.right
  Some (gate.operation.apply left right)
-- C
def Gate.fire (gate: Gate) (values: Values): Option Bool :=
  gate.operation.apply (values.get gate.left)? (values.get gate.right)?
```

This is C at its best: one line, and it reads as the pure call.

**The formatter, `laysAllKinds`** (`tools/fmt/src/Fmt/LaysKinds.sw:81`, proved code):

```
-- now
def laysAllKinds (docs: List Doc) (kinds: Kinds): Option Kinds := match docs with
  | [] => Some kinds
  | [doc, ..rest] =>
    match laysKinds doc kinds with
      | None => None
      | Some after => laysAllKinds rest after
-- A′
def laysAllKinds (docs: List Doc) (kinds: Kinds): Option Kinds := match docs with
  | [] => Some kinds
  | [doc, ..rest] =>
    let after <- laysKinds doc kinds
    laysAllKinds rest after
-- C
def laysAllKinds (docs: List Doc) (kinds: Kinds): Option Kinds := match docs with
  | [] => kinds
  | [doc, ..rest] => (laysAllKinds rest (laysKinds doc kinds)?)?
```

Under A′ a proof's case split on `laysKinds doc kinds` goes through as
before (`same` in `Probe/Rec.sw` proves the `flatMap` and staircase forms
equal by that split **[measured]**). Under C the recursive call is under a
handler; the same split leaves the `foldComp` goal of §3.

**The formatter's driver, `formatWithin`** (`tools/fmt/src/Fmt/Slice6a.sw:281`, a `Result`):

```
-- now
def formatWithin (source: Text): Result Text Text := match lex source with
  | Err message => Err message
  | Ok lexed =>
    match lexed.leaves.find (leaf => !leaf.token.kind.within6a) with
      | Some leaf => Err "outside slice 6a: `${leaf.token.text}`"
      | None =>
        match lexed.tidied with
          | Err message => Err message
          | Ok tidied =>
            if tidied.fourth.within6a then Ok tidied.fourth.printed6a
            else Err "outside slice 6a: a construct slices 1 to 5a, 4b, 4c and 6a don't have"
-- A′
def formatWithin (source: Text): Result Text Text :=
  let lexed <- lex source
  match lexed.leaves.find (leaf => !leaf.token.kind.within6a) with
    | Some leaf => Err "outside slice 6a: `${leaf.token.text}`"
    | None =>
      let tidied <- lexed.tidied
      if tidied.fourth.within6a then Ok tidied.fourth.printed6a
      else Err "outside slice 6a: a construct slices 1 to 5a, 4b, 4c and 6a don't have"
-- C
def formatWithin (source: Text): Result Text Text :=
  let lexed := (lex source)?
  match lexed.leaves.find (leaf => !leaf.token.kind.within6a) with
    | Some leaf => Fail.fail "outside slice 6a: `${leaf.token.text}`"
    | None =>
      let tidied := lexed.tidied?
      if tidied.fourth.within6a then tidied.fourth.printed6a
      else Fail.fail "outside slice 6a: a construct slices 1 to 5a, 4b, 4c and 6a don't have"
```

The A′ form shows why the arrow belongs to blocks and not to a `for`:
ordinary lines and a `match` sit between the two steps.

## 6. Recommendation

**End state.** Two ways to write code that may give up, with a clear line
between them, the same line comprehensions and `Each` have:

- **`let p <- e`** for a function that returns an `Option` or a `Result`
  and takes its steps one after another. It means `flatMap`, the kernel and
  the proofs see `flatMap`, and the lint that finds the hand-written nests
  rewrites them to the same term.
- **`Abort` and `Fail`** for code that gives up from inside helpers and
  loops or alongside other abilities, with its row in its type. Unchanged.
- The `Abort` docs stop saying it is "as `do` over `Option` does in Lean"
  (`Abort/Abort.sw:1`): that is now `<-`.

**The problem, the change, what it should do**, in plain words: a function
that looks three things up and gives up if any is missing is a nest of
lambdas today; with the change each lookup is one `let` line with an arrow;
about 57 places in `aoc/` and 72 in the formatter and std (the `flatMap`
lines and the `None => None` and `Err => Err` arms above; an upper bound,
since not every arm is a plain pass-through) **[measured counts, estimated
fit]** can be written flat, with no change to what the kernel checks.

**Decisions for Matt**, in order; the orchestrator numbers them.

1. **Add `let p <- e`, meaning `flatMap` on `Option` and `Result`?**
   [rec: yes] This reopens comprehensions.md §4.4's line that `Option`
   has its direct style in `Abort`. The evidence for reopening: one AoC
   program uses `Abort`; 57 places write the nest or the staircase instead;
   the goals in §3.
2. **Or mock-up C, `e?` over `Abort`/`Fail` with the handler implied?**
   [rec: no; if yes, Rust's way: the last line keeps its `Some`, so the
   declared type never changes what the body is checked against] The two
   aren't exclusive in principle, but two new marks for one job is one too
   many.
3. **The last line: written `Some (…)`, or wrapped for you as in mock-up
   A?** [rec: written] Wrapping means the block's last line has type `T`
   in a block of type `Option T`, the same order question as C's, and an
   `Option`-valued last call (`laysAllKinds rest after`) would need a mark
   to say "don't wrap".
4. **`do` in front?** [rec: no] Blocks are already blocks. Yes if you want
   readers warned that a block may stop early.
5. **Spelling of the arrow:** `<-`, with `←` added to the Unicode list
   [rec: both, as every other operator has]. Alternatives if `<-` looks
   too like `rewrite`'s: `let? p := e`, or OCaml's `let* p := e`.
6. **`tools/fmt`:** refuses it for now, as comprehensions [rec: yes]; a
   slice later is your call (D3688).
7. **Later, separately:** `let p := e else alt` (F) and a `with handler`
   line (E). [rec: file both, schedule neither until a lane asks]

**Calls I made (reversible):** `Option` and `Result` only, a `List` is an
error; the pattern must match every value; no bind inside an expression;
`rest` is pure for now; the lint starts as a hint.

**The strongest case against A′.** It is a second direct style, the thing
§4.4 said the language wouldn't have. A newcomer must learn when to use
which, and the line ("pure and step-by-step" against "anything else") is
drawn by a limit of `flatMap`, not by a principle. The first time a step
moves into a `map` or needs `IO` beside it, the function is rewritten in
the other style, and its proofs with it. C has one style for every case,
reads shorter at the best sites (`Gate.fire`), and its weak point, goals
that show the handler's insides, is a printing problem that could be fixed
once in the printer and by lemmas, where A′'s limits are permanent. If
Matt's aim is that `Option` code should read as if the `Option` weren't
there, only C delivers it. I still pick A′ because the functions in
question are the ones kept in `Option` for their proofs, the kernel term
is the hard-to-reverse part, and A′ changes nothing there; but if the
handler printing is fixed first and C's last-line question is settled
Rust's way, the gap narrows to taste.

## 7. Findings (for tickets)

- **Goals don't fold a handler back.** After a case split or a `rewrite`,
  `Abort.toOption (() => …)` prints as `Std.Effect.foldComp (x => Some x)
  (Std.Effect.handlePlus (Abort.%elim …) …) …` (§3; `Probe/Rec.sw`,
  `sameAbort`). The goal is then an instance of `Abort.toOptionNeed` that
  nobody could recognise. A printer rule, or keeping the handler folded
  while computing, would help every proof about `Abort`/`Fail` code
  whatever is decided here.
- **A lint for the nests**, as `comprehension` is for lists: `x.flatMap (a
  => y.map (b => r))` on `Option` to the arrow form, same term.
- **`Option.flatMap` and `Result.flatMap` take a pure function**; `List`'s
  take any row. Making them alike would let `<-` (and today's nests) be
  followed by effectful lines.
- **Docs:** `need e` is already mock-up D and `.orAbort` mock-up C's step;
  the guide's `Abort` section shows only `ensure`.

## Sources

Fetched 30 November 2026.

- [H1] Haskell 2010 Language Report, §3.14: https://www.haskell.org/onlinereport/haskell2010/haskellch3.html
- [L1] The Lean Language Reference, `do`-notation syntax: https://lean-lang.org/doc/reference/latest/Functors___-Monads-and--do--Notation/Syntax/
- [L2] Ullrich and de Moura, "'do' Unchained", ICFP 2022: https://lean-lang.org/papers/do.pdf
- [L3] Functional Programming in Lean, "Additional Conveniences": https://lean-lang.org/functional_programming_in_lean/Hello___-World___/Additional-Conveniences/
- [L4] The Lean Language Reference, monad laws: https://lean-lang.org/doc/reference/latest/Functors___-Monads-and--do--Notation/Laws/
- [L5] Lean 4.22.0 release notes: https://lean-lang.org/doc/reference/latest/releases/v4.22.0/
- [L6] Lean 4.35.0 release notes: https://lean-lang.org/doc/reference/latest/releases/v4.35.0/ ; the `mvcgen` chapter: https://lean-lang.org/doc/reference/latest/The--mvcgen--tactic/
- [I1] Idris 2 documentation, interfaces, `!`-notation: https://idris2.readthedocs.io/en/latest/tutorial/interfaces.html
- [I2] Idris 2 desugarer: https://github.com/idris-lang/Idris2/blob/main/src/Idris/Desugar.idr
- [S3] Scala 3.4 Language Specification, ch. 6: https://scala-lang.org/files/archive/spec/3.4/06-expressions.html
- [S4] Scala 3 library, `boundary`: https://github.com/scala/scala3/blob/main/library/src/scala/util/boundary.scala
- [F3] F# language reference, computation expressions: https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/computation-expressions
- [O1] OCaml 5.3 manual, binding operators: https://ocaml.org/manual/5.3/bindingops.html
- [R3] The Rust Reference, statements (`let … else`): https://doc.rust-lang.org/reference/statements.html
- [R4] The Rust Reference, operator expressions (`?`): https://doc.rust-lang.org/reference/expressions/operator-expr.html
- [R5] The Rust Programming Language, ch. 9.2: https://doc.rust-lang.org/book/ch09-02-recoverable-errors-with-result.html
- [R6] rustc test suite, `try-on-option-diagnostics.stderr`: https://github.com/rust-lang/rust/blob/master/tests/ui/try-trait/try-on-option-diagnostics.stderr
- [R7] Rust unstable book, `try_blocks`: https://doc.rust-lang.org/unstable-book/language-features/try-blocks.html ; tracking issue: https://github.com/rust-lang/rust/issues/154391
- [R8] Rust std, `FromResidual`: https://doc.rust-lang.org/std/ops/trait.FromResidual.html
- [W1] The Swift Programming Language, error handling, optional chaining, control flow: https://github.com/swiftlang/swift-book/blob/main/TSPL.docc/LanguageGuide/ErrorHandling.md
- [W2] The Swift Programming Language, reference, expressions: https://github.com/swiftlang/swift-book/blob/main/TSPL.docc/ReferenceManual/Expressions.md
- [RC1] Roc tutorial (targets 0.1.0): https://www.roc-lang.org/tutorial
- [RC2] Roc language reference, operators: https://roc-lang.org/docs/main/langref/operators/
- [RC3] Roc Zulip, "draft article about ! syntax", 21 April 2024: https://roc-lang.github.io/zulip-export/stream/304902-show-and-tell/topic/draft.20article.20about.20.21.20syntax.html
- [RC4] Roc Zulip, "New `return` and `try` keywords", 4 November 2024: https://roc-lang.github.io/zulip-export/stream/397893-announcements/topic/New.20.60return.60.20and.20.60try.60.20keywords.html
- [RC5] Roc release alpha2, 29 January 2025: https://github.com/roc-lang/roc/releases/tag/0.0.0-alpha2-rolling
- [Z1] Zig language reference: https://ziglang.org/documentation/master/
- [KT1] Kotlin docs, null safety: https://kotlinlang.org/docs/null-safety.html
- [KT2] Kotlin docs, inline functions: https://kotlinlang.org/docs/inline-functions.html
- [K1] The Koka book, §3.1.5, §3.4.1, §3.4.5: https://koka-lang.github.io/koka/doc/book.html
- [K2] Koka std, `maybe.kk`: https://github.com/koka-lang/koka/blob/master/lib/std/core/maybe.kk
- [EF1] Effekt docs, effect handlers: https://effekt-lang.org/docs/concepts/effect-handlers
- [EF2] Effekt std, `option.effekt`: https://github.com/effekt-lang/effekt/blob/master/libraries/common/option.effekt
- [U1] Unison docs, error handling with abilities: https://www.unison-lang.org/docs/fundamentals/abilities/error-handling
- [FR1] Lindley, McBride and McLaughlin, "Do be do be do": https://arxiv.org/abs/1611.09259
- [G1] Gleam language tour, `use`: https://tour.gleam.run/advanced-features/use/

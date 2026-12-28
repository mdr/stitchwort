# Performance pitfalls

Part of the [proving guide](../proving-guide.md).

Checking compares terms by computing them. On unknown arguments, a cheap
program can be an enormous term.

- **Constants that unfold.** `(seed * 1103515245 + 12345) % 2147483648` on
  an unknown `seed`: `+` computes on both sides, and `%` would count the
  12345 down while checking (games/rogue/src/Rogue/Random.sw:11–14). The
  roguelike made `lcg` opaque for that reason. Whether it bites depends on
  the comparison: on a scratch file, `lcg seed < 2147483648` with `lcg`
  transparent checked in under a second. Watch any definition with a `%`
  or `/` by a large literal (`% 2147483648`, `% 16777216`) that proofs
  mention, and time the check.
- **A field read inside a lambda is a call.** `cave.height` is
  `cave.rows.length`, computed again whenever the lambda runs; hoist it into
  a `let` outside. In AoC 2021 day 15's run, moving `cave.height` out of the
  `level` lambda took the day from 31.7 s to 17.6 s (the AoC 2021 day 15
  notes, `aoc/NOTES-2021.md:3676`), and the proofs didn't change. Nothing
  warns about it, and hoisting by the compiler is parked (SW-1814).
- **Big normal forms.** A definition that is the whole search
  (`reachable`, day 18), a 130,321-element closed list (day 22), or a
  generator run under a handler (roguelike) is computed in full when a
  comparison isn't written identically: 10 s, more than 100 s, and
  `E-RESOURCE` respectively (aoc/NOTES-2024.md:5922–5924, 7272–7284;
  games/rogue/NOTES.md:283–305). Split the statement so the big term is a
  variable ([order-of-work.md](order-of-work.md), item 3), compare by name, or make it opaque.
- **A statement with no parameters is computed when it is declared.**
  `theorem t: countdown 0 N = countdown 0 N := byComputing` runs the whole
  loop before the proof is looked at: the kernel evaluates a closed
  statement in full. Measured 18 Dec 2026 on main's release binary
  (`countdown` counting down by `Succ`, `STITCHWORT_JOBS=2`): 1.07 s at
  N = 1,000,000, 10.2 s at N = 10,000,000, against 0.03 s for the same
  theorem with a parameter (`theorem t (k: Nat): countdown 0 k = countdown 0
  k`) or with no theorem at all. Glued kept types (D3680) did not change
  this. Give the theorem a parameter (state it for any count, as days
  usually do) or name the big value with a definition, and the call stays
  folded. Kept as is for now (D2448); the design and a patch that removes
  the cost are in [glued-closed-types.md](../proposals/glued-closed-types.md).
- **Leave rules no open arguments you could give.** On a scratch file with
  an opaque `lcg`, `rewrite lcg.unfold then …` took 25 s to check, and
  `rewrite lcg.unfold seed then …` and `unfolding lcg` took 0.2 s each (run
  30 Oct 2026; which step took the time wasn't established).
  `STITCHWORT_REWRITE_METRICS=1` prints what each `rewrite` did.
- **When `opaque` is honest.** Make a definition opaque when its proofs
  need its *name* and its *properties*, not its computation: a hash, a
  random generator, a search whose result is described by a spec. Then:
  `rewrite f.unfold x then …` takes one step into it; `unfolding f` after a
  theorem's type opens it for that theorem only
  ([syntax.md](../syntax.md#opaque-definitions)). It is honest when the
  comment says why and the report mentions it. It is not honest when it
  hides a definition so that a goal "can't be computed" into something
  false-looking: opacity never makes a false statement provable, but it can
  make a proof depend on a property you then never prove. If proofs need
  to unfold it everywhere, it shouldn't be opaque.
- **State facts about a `{Fail}` function through a named wrapper.**
  `Fail.toResult (() => x.traverse on) = Ok …` written inline is elaborated
  wrongly: the thunk's computation is wrapped as a value, so the right side
  comes out `Ok (Done …)`. Define a small wrapper,
  `def runExpr (on: Steps) (input: Expr): Result (Expr) Text :=
  Fail.toResult (() => input.traverse on)`, and state the facts about
  `runExpr`; that is how `exprOk` is stated just below it in
  `tools/fmt/src/Fmt/Walk.sw`. `tools/fmt/src/Fmt/MeaningProofs.sw` keeps
  its inline `Fail.toResult` statement against a named pure result
  (`declBindersAgree`, with `dropDeclBindersPure`).
- **A `{Fail}` step that never fails.** A step declared `{Fail}` whose body
  never fails won't evaluate under `Fail.toResult`, and `cases` hits its
  64-case budget on it; declare the step pure (no `{Fail}`). `mergeHeader`
  and `mergeBinding` in `tools/fmt/src/Fmt/Passes.sw` are pure for this
  reason.
- **Time it.** `time stitchwort check --no-cache NAMESPACE`. A proof
  namespace taking several seconds cold has something unfolding; halving
  the file (or replacing proofs with `?`) finds it. On day 23 one 100-line
  theorem took 16 s; split into lemmas, 2 s (aoc/NOTES-2024.md:7689).
  `stitchwort check --no-cache --timings NAMESPACE` prints, after the
  check, a table per namespace (a cached one is marked `(cached)`) and one
  of the declarations checked: elaboration, kernel and total milliseconds,
  evaluation steps and term nodes, slowest first, the 20 slowest by default
  (`--timings=50` for 50, `--timings=all` for every one; std's own
  declarations are in the table too). Its `components:` line counts what
  was elaborated against what came from the check cache, so an edit's
  rechecking shows at a glance. The theorem at the top is the one to
  split. A namespace the cache answers for has no rows, so add
  `--no-cache`.

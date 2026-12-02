# SW-5564 review: derived `f.time` (cost bounds stage 2)

Independent Opus review of `lane/SW-5564` (commits 24ed5999e, ee36cb91b),
2 Dec 2026. I read the whole diff and ran probe projects with the lane's
release binary (`check` and `test` only, `STITCHWORT_JOBS=2`). I didn't
run the cost audit, so where a finding says what `count_calls` gives, that
comes from reading `crates/core/src/reference.rs`, not from a run.

## Verdict

Mergeable. I found no soundness problem. Every generated definition goes
through `kernel::define_group`, so the worst a derivation bug can do is
give a wrong count, never accept a false theorem. The name, cache and
rewind behaviour held up in every probe. Both counter changes are
faithful to §6.1: they bring the counter closer to what a program runs,
and weren't bent to fit the derivation.

There are three places where `f.time` and the counter, or `f.time` and a
reader, disagree. None of them is in the audit's shapes. They should be
tickets, not merge blockers.

## Findings, most severe first

### 1. Medium: a constant's calls. `f.time` charges 0; the counter charges them at every use

`Walk::callee` (`time.rs:605`) treats an arity-0 definition as `Free`. The
counter's `eval` of `Term::Def` for an arity-0 definition evaluates its
body every time it is referenced (`reference.rs:381`, through `seen`), and
that body's calls are counted. The lane flagged this itself.

Probe (`H.Base`):

```
def add (a: Nat) (b: Nat): Nat := a + b
def k: Nat := add 2 3
def useK2 (n: Nat): Nat := k + k
```

`useK2.time 1` is 2. The counter gives 6: 2, plus 2 for each of the two
evaluations of `k`. Neither number is what a program does if the runtime
evaluates a constant once. So the audit would report a mismatch on any
pair whose body names a constant that makes calls.

Decide the model first: a constant is a value computed once (the
derivation's answer, and the counter then needs to charge nothing on
reference), or it is charged per use. Then make the two agree and add the
shape to `SHAPES`.

### 2. Medium: calls inside a proof argument. The counter counts them; the derivation doesn't

`app_cost` returns `None` for a call headed by a proof (`time.rs:738`),
which is right, since proofs are erased. The counter's `Term::App`
evaluates every argument strictly (`reference.rs:416-418`), including a
proof argument's own arguments. `seen`/`unfold` then freeze the proof
head, but the calls in its arguments have already been counted.

Probe (`E.Base`):

```
def double (n: Nat): Nat := n + n
def needsProof (n: Nat) (p: n ≤ n + 1): Nat := n
def caller (n: Nat): Nat := needsProof (double n) (Nat.leAddRight (double n) 1)
```

`caller.time 1` is 4, which is right for an erased proof. By my reading
the counter gives 6. The `decreasing :=` argument in the audit's
`digitsOnto` makes no calls, so the audit doesn't see this. The fix
belongs in the counter: evaluate a proof-marked argument under `in_type`,
or skip it.

### 3. Medium: what an `if` costs isn't what a reader expects (both sides agree)

Measured with `f.time`:

| Definition | `f.time` |
|---|---|
| `isZero (n: Nat): Bool := n == 0` | 4 (`==` is 3 calls) |
| `lt3 (n: Nat): Bool := n < 3` | 2 |
| `ifBool (b: Bool): Nat := if b then 1 else 2` | 2 (the `if` itself is a call) |
| `ifLt (n: Nat): Nat := if n < 3 then 1 else 2` | 5 |
| `viaMatch`, `match n with \| 0 => 1 \| _ => 2` | 1 |

The counter counts the same `Decidable.elim` and instance calls, so the
audit agrees. But `docs/syntax.md` (new section) says "a `match` or an `if`
counts only the branch taken" and that comparisons count as one call. A
reader would predict 2 for `ifLt`. The JS backend compiles
`Decidable.elim` as a conditional (`crates/js/src/expr.rs:361`), not a
call. This is a model question for stage 4, like D3873: either the `if`
and `==` glue is free, or the docs give its real cost. It changes every
bound with an `if` in it, `keepSmall`'s for one.

### 4. Low to medium: `List.map` and other effect-polymorphic std functions are out of scope, and the error is confusing

`xs.map (x => add 1 x)` with a pure lambda gives:

> why: it calls `List.map`, whose time isn't made: it calls `Effect.doneD`, whose time isn't made: it applies `Effect.now` to 4 arguments where it takes 0: a partly applied function, or one returned, is higher-order

That is consistent with the stage's scope, but:

- the docs say "Every pure definition `f` has a time function", and a
  first-order definition built on `map`, `filter` or a fold is pure to a
  reader;
- the reason given (partial application) isn't the real one (effect
  polymorphism);
- "1 arguments" is ungrammatical (`time.rs:743`).

Suggestion: refuse at `List.map` with "effect-polymorphic", and qualify
the docs' "every pure definition".

### 5. Low: generated definitions are attributed to the wrong item in a mutual group

For a mutual component, `ensure_named_times` runs before
`self.unit.module.item` is set (`module.rs:2821`; it is set only on the
single-item path at 2832). So `time_of` notes the new definitions
(`note_def`, `time.rs:233`) against whichever item was checked before, or
against none. `item_defs`/`def_items` feed `auto_eligible`,
`mark_unfinished`, `mark_relying` and goal reports. The range-based
fallbacks there (`defs..`) mostly cover new definitions, so I found no
visible effect. But mutual theorems about `isEven.time`/`isOdd.time` are
exactly where this would land.

### 6. Low: a refused group can leave declared definitions with no body

`time_of` declares every member (`time.rs:222`) before
`kernel::define_group` (229). If `define_group` refuses (termination, say),
the declared `f.time` definitions stay in the kernel without bodies. Same
if the second member's `declare_time` fails after the first succeeded.
They are never put in scope and the owner is recorded in `time_skips`, so
nothing can name them, and this isn't a soundness hole. Still, the
kernel's environment then holds orphan declarations, which the check
cache and `mark_unfinished` see. I couldn't trigger a refusal from a
probe: nested recursion through `attach.map` is refused earlier. Rewind
to a mark taken before the declarations, or declare and define in one
kernel call.

### 7. Low: refusals that aren't needed

`collect_callees` walks the arguments of proof calls and the bodies of
lambdas stored in data, and needs a time function for each callee it
finds (`time.rs:203-212`). `cost` charges neither. So a definition whose
proof argument mentions, say, `List.map` is refused although its time
doesn't depend on it. Likewise `storeFn (n: Nat) := [add n]` (a partial
application stored in data) is refused, though `cost` would charge it 0.
Skip proof-headed applications in `collect_callees`.

### 8. Low: repeated work on refused callees

`time_skips` records only owners the program named. A callee refused
while making another definition's time (`named = false`) isn't recorded,
so every named owner that reaches it walks it again. That is bounded by
the program, and paid only when `.time` is named.

## Checked and fine

- **Ill-typed or non-terminating time functions.** Each is declared with
  a computed type and defined through `define_group`, which runs the
  kernel's type and termination checks. A bad derivation is refused (and
  becomes `E-NO-TIME` with "the kernel refused it"), never admitted. The
  de Bruijn arithmetic checks out: `declare_time`'s shift by `n - k + j`,
  `Walk::param` and `cost_var`, and the up-front `shift(c, 0)` of the
  tree.
- **Name clashes.** A function can't be given a dotted name by hand
  (`def h.time` is `E-PARSE`, "expected a parameter"). A namespace named
  after a function is refused too (namespace parts are capitalised). So a
  user's `f.time` can only come from a local definition `time` inside
  `f`. There `named_time_owner` finds the key in scope and derives
  nothing, so the local definition wins and nothing is derived. A local
  variable that shadows a higher-order global (`def field (twice: R) :=
  twice.time`, inside a lambda too) reads the record field and gives no
  false `E-NO-TIME`.
- **Hashes.** `in_type`, `counted_body` and the type-former test all
  return early when no count is running, so evaluation outside the audit
  is unchanged. A project that names no `.time` makes no definitions. The
  only snapshot change is cost-pilot's, which now names them.
- **Across namespaces and the check cache.** In `p2`, `Q.A` proves
  `len.time xs = 2 * xs.length + 1`, `Q.B` uses `len.time` separately,
  and `Q.Top` imports both and restates A's theorem with its own
  `len.time`. This checks fresh, with only Top rechecked from cache, and
  with A edited. In `p1`, changing `double`'s body re-derived
  `double.time` in all three dependent namespaces (2 → 3).
- **Rewind.** A failing theorem and a declaration with an unknown name,
  both naming `len.time`, followed by a test and a theorem naming it:
  all fine.
- **The counter changes against §6.1.** "Types and type formers are free"
  follows from erasure: §6.1 counts calls a program makes, and a program
  never computes a type. "`decreasing` counted per step" follows from the
  runtimes running `f.%step x (y => f y)`. Stage 1's counter counted
  `f` once and the steps not at all (`.%` helpers are uncounted), which
  undercounted. Both changes make the oracle more faithful.
- **Probe cases from the brief.**
  - A call in a match scrutinee: `scrut.time 1 = 3`. The `.%match`
    helper adds nothing; the scrutinee's call is charged.
  - A `let` unused on one path: charged on every path (`unusedLet.time 0
    = 7`), as the strict counter and the runtime's "computed once,
    before the lines after it" both do.
  - Constructor arguments: `ctorArg.time 1 = 5`.
  - Partial application: refused with `E-NO-TIME`.
  - A lambda applied in place: `inPlace.time 1 = 4`, as strict
    evaluation gives.
  - `if h:` (`Decidable.elim` with lambdas): handled through cost
    parameters.
- **The `E-NO-TIME` boundary.** These were all refused:
  - an ability (`{Fail} Nat`);
  - a function in a record field, called through a parameter (`b.run n`)
    or a constant (`box.run n`);
  - a function parameter typed by an alias (`f: Fn`);
  - a function returned through an alias (`mk (n): Fn`, "type doesn't
    show its parameters");
  - a let-bound or pattern-bound function: `Walk::param` gives `None`
    for any variable that isn't one of the original parameters.

  I found no false acceptance.
- **Compile-time cost when nothing names `.time`.** A second `decl_refs`
  walk per declaration or group, with a `resolve` only for names ending
  in `.time`. Linear and bounded. The lane measured it within noise.

## Code quality, briefly

Clear module doc, small functions, and the stand-in pass so that a
refusal declares nothing (except as in finding 6).

`runs_step` is duplicated in `time.rs` and `reference.rs`; one shared
helper on `Def` would keep them in step.

In `term.rs`, the new `is_type_former_type` was inserted between
`count_lams`'s doc comment and `count_lams`. The `count_lams` doc
paragraph ("Implicit, type and proof lambdas count…") now heads
`is_type_former_type`'s doc, and `count_lams` has lost its doc. Move the
new function above that comment.

## Probes

The probes are in the review's scratch folder (p1 to p8). The ones quoted
above are reproduced inline.

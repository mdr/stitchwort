# Review of SW-7542: handler removal takes `State.run`

23 Dec 2026, Opus, independent of the lane. Commits 186069376a and
d3ffd834bb. Instructions are a step, native `--optimize`, from builds by
`dev/build-base`, over 1 million steps in finding 2 and 40,000 (20,000 for
some) in finding 3, whose figures run up to about 90 low: *before* is 0f1db3bf2d, *after* is 186069376a, *fixed* is
*after* with the fixes for findings 1 and 2, *rule* adds the rule in
finding 3.

**Verdict: merge after fixes.** Findings 1 and 2 must be fixed first. No
wrong answer was found. Finding 3 has a rule that works; finding 4 can be a
ticket.

## Findings

### 1. Some ordinary programs no longer compile (must fix)

```text
def step (x: Nat): Nat :=
  State.eval (Array.replicate 4 1) (() =>
    let cells := State.get ()
    State.put (cells.set (x % 1009 % 4) 1)
    x)

def main(): {IO} () := IO.print "${step (IO.args().length + 2)}"
```

- **Before:** prints 2. **After:** `run`, `run --machine` and `build` all
  stop with `internal error: the program isn't well formed after loops:
  Main.step: v23 is bound again while it's in scope`. With
  `STITCHWORT_DIRECT_HANDLERS=0` it prints 2.
- 5 of 100 random programs hit it after, none before.
- **Cause.** `T::comp`'s `let` rule drops a binding it has read in place,
  unless `mentions(&body, x)`. `mentions` also answers yes when `body`
  *binds* `x` again. Here the operation's argument has a `let` of its own in
  the same slot (`x % 1009 % 4` makes one), so the binding is put back
  around a body that rebinds it, and the validator refuses the program. The
  fault is older than this lane, but the five closed handlers I wrote in
  this shape don't reach it: they are lowered to a `bind` without the
  `let`s that code for an open row has.
- **Fix, tried:** in that rule, ask whether `body` reads the outer `x`,
  skipping the parts that bind the slot again (a 20-line `reads`). The
  program prints 2, and all five random programs agree with the reference
  runner.
- **Test:** the program above, with `agrees`.

### 2. A handler written directly inside `State.exec` is no longer removed: 95 to 3,003 (must fix)

```text
def go (n: Nat): Nat :=
  State.exec 1 (() =>
    let seen := State.get ()
    State.put (seen + runSrc seen (() => total n 0)))
```

`runSrc` is a handler for a closed row, `total` a loop of `n` operations.

- **Before** 95, **after** 3,003: 32 times slower. This is the regression
  the lane fixed for twins (`handler-inside`), at the handle site itself.
- **Cause.** `rewrite_sites` replaces a site and `continue`s, so it never
  looks inside the new code. That code holds the inlined original of the
  lambda, with its inner site untouched.
- **Fix, tried:** drop the `continue`, so the walk goes on into the new
  expression. It ends, because each step inlines a lambda written inside the
  one before, and calls become twins. **Fixed: 95.**
- It also gains where nothing was removed before: the same program with
  `State.exec` inside goes 3,322 before, 3,321 after, 76 fixed; two of them
  in sequence go 6,786, 3,468, 153.
- **Test:** the program above, asserting `stats(..).folds == 0`.

### 3. The slower shapes: a rule fixes the caught ones

More everyday shapes are slower than the log's two:

| Shape | Before | After | Rule |
|---|---:|---:|---:|
| `caught-each-step` | 9,225 | 12,141 | 9,232 |
| four `Fail.toResult` a step | 37,082 | 48,979 | 37,066 |
| `Fail.toResult` in a `forEach` | 10,509 | 13,459 | 10,570 |
| `xs.forEach (add 3)` | 3,753 | 5,960 | 3,802 |
| `partly-applied` | 9,430 | 13,079 | 13,095 |
| `[1, 2].forEach (k => xs.forEach (add k))` | 8,676 | 13,135 | 13,208 |
| **a record holding `add k`, called each step** | 3,741 | 6,435 | 6,440 |

The last is the worst I found among them: 72% slower.

- **The rule.** A twin that calls itself, directly or through others, isn't
  worth making if the twins on that cycle start more residual folds than
  they answer operations in place. A fold started costs about 2,900 and an
  operation answered saves about 3,300. Such a twin is refused in `twin_of`,
  so the call of the loop is one residual fold around all of it, as before
  the lane. Refusing one may expose another, so the pass runs again until
  none is refused; each round refuses at least one more, so it ends.
- **Size:** 102 lines in the prototype; about 80 if it shares the call
  graph `finish_tables` already builds. All in `handlers.rs`.
- **What else it affects:** none of the 25 programs I measured lost a gain.
  Mixed loops keep theirs: two `modify`s around a caught call is 15,469
  before and 12,205 with the rule; `Emit` inside a `State` loop is 14,655
  and 8,673. 40 random programs gave the same output with the pass on and
  off. It applies to parsers too, which I didn't measure: check expressions
  and scan.
- **It doesn't reach the last three rows.** There the loop calls a partial
  application, which `entry` never finds, so the fallback fold runs each
  time. The pass can't see that when compiling. They need entries for
  partial applications. Such an entry must check the number of arguments
  held: a table is by arity, and a function of two parameters found through
  a partial application holding one would be given one argument too many. I
  estimate 30 lines, also touching `opt.rs` and `prune.rs`; not tried.

### 4. Small

- The `declined` line "it has no state, no clause of it resumes last, or its
  row may hold other abilities" covers three reasons in one. It is true for
  every kind I tried, but doesn't say which.
- The module comment's sentence "It is identified by its two lambdas" is now
  joined to a rewrapped paragraph; it needs reflowing.

## The depth limit

`deep.sw` natively: 15 million deep finishes; 17 million stops with
`E-RESOURCE`, "ran out of resources: it recursed more deeply than allowed",
"the recursion was deepest in `Probe.deep` (15999999 frames pending)". The
machine says the same at 2.1 million. Clear enough. Before, 17 million
finished, using 1.1 GB. In `aoc/` and `games/rogue` a search finds two uses:
a test of 2024 day 21 (a `filter` with a set of things seen) and `withSeed`.
Neither looks deep, but I didn't follow their callers or run them. The
examples that use `State` I only listed.

## Checked and found sound

- **The two forms are interchangeable (read).** `state_handler` and
  `state_fn` in `effect.rs` differ only in wrapping the state's function,
  and `k`'s result, in `Done`; the machine and native code share them.
  Fusion strips `Done` from the closed form's clauses, so both return the
  bare result. An aborting clause's result is replaced by `Raised` in the
  residual dispatch. No path was found where a wrapper is kept or lost.
- **The unreachable arm (read, and run).** An operation there would be of
  the empty row, which has none. `Partial` beside `State`, `Fail` inside and
  outside, a row-generic function at the empty row and at `State`'s, stored
  and partly applied functions, and one in a record all agree.
- **`?`.** Reached at the same place with the pass on and off. A `?` whose
  value is never read is skipped by the machine and native code but not by
  the reference runner; that is so with the pass off too.
- **Sites inside twins (read).** A residual fold isn't taken for a site: its
  lambdas aren't a convention's. Twins are keyed by body, constants and
  convention, so each is made once and the allowance bounds them; tables
  asked for by inner sites are finished with the rest, since `pending` is
  taken after the loop. An entry whose inner handler has a residual fold or
  raises gives the right answer: the inner site consumes its own `Raised`.
- **Memory.** Nested handlers that abort, records with arrays, functions and
  big numbers, 200 against 4,000 rounds: the same output as before, and 3.3
  MB at both sizes. On the machine, `array-state` makes 3,000 array copies
  with the pass off and none with it on.
- **Random programs.** 212 generated programs, 208 of them with twins, compared with
  the reference runner on the *fixed* build: the machine and native code with
  `--optimize`, each with direct entries on and off, and native code without
  it. No difference. They mix `get`, `put`, `modify` and `update` on five
  state types (a `Nat`, a list, a record with a function in it, a function, an
  array), nested `State.eval`, `Fail.toResult` inside and outside, a second
  handler that may stop, and computations stored in lists and partly applied.
  Before that, 20 ran on the *after* build itself, also with the pass off: 18
  agreed and 2 were finding 1. The sample is smaller than planned because the
  machine was loaded.
- **Tests.** The lane's would catch a wrong form, a lost inner site in a twin
  and a wrong reason. They miss findings 1 and 2: no operation's argument
  has a `let`, and no site is written directly inside another.

## Not checked

- Cycles, compile time and executable size.
- expressions, scan and other parsers, with the fixes or the rule.
- The JavaScript backend (it doesn't use this pass).
- The allowance running out part of the way through nested sites: read, not
  run.
- The *rule* build natively beyond the measured programs' outputs.
- No cargo tests were run, as briefed.

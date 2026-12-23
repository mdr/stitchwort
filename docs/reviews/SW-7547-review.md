# SW-7547 review: named conditions that skip the right side

Reviewer: Fable, 23 Dec 2026, independent of the builder (Opus). Branch
`lane/SW-7547` at `55af95d6af`, against its merge base `bcc21bd77f`.
"Base" below is a compiler built from that commit with `dev/build-base`;
"new" is the worktree's `target/release/stitchwort`.

## Verdict

**Merge**, with M1 filed as a follow-up to schedule soon and the two small
text fixes (L2) made on the way in.

- Nothing was found that the change accepts and shouldn't, and no term the
  kernel rejects.
- Nothing was found that checked before and no longer checks, including at
  the resource limit.
- The four routes agree on every probe.
- One run-time regression was found (M1): a named condition with eight or
  more `∨` operands is 2.5 times slower than on main, because the optimiser
  stops removing the delayed side's function. It is a constant factor on wide
  conditions, against the lane's fix of conditions that never finish, so I
  don't think it should hold the merge. It does contradict the performance
  log entry as written.

## Findings

### M1 (medium, run time): wide `∨` conditions keep a closure per evaluation

`Decidable.orElse` and `andThen` are inlined about seven levels deep. Past
that the call stays, with its right side as a closure that is allocated and
applied on every evaluation. On main both sides were plain strict values, so
there was nothing to remove.

Reproducer (native, 3 M turns, instructions retired by the built program):

```
import Std (List)
def loop (i n acc: Nat): Nat := match i with
  | 0 => acc
  | Succ j => loop j n (if h: j = 0 + n ∨ j = 7 + n ∨ j = 14 + n ∨ j = 21 + n ∨ j = 28 + n ∨ j = 35 + n ∨ j = 42 + n ∨ j = 49 + n then acc + 1 else acc)
def main(): {IO} () :=
  let n := IO.readAll().length
  IO.print "${loop 3000000 n 0}"
```

`STITCHWORT_DUMP_IR='*' stitchwort build --native FILE -o BIN` shows, on new,
`if Std.Decidable.orElse(Std.Nat.decEq(v3, …), λ4[c0 = v3, c1 = v1](v0) => …)`
inside `Main.loop`; on base the loop has no `λ` and no `apply`.

| Condition in the loop | base | new | closures in the IR (new) |
|---|---|---|---|
| 6 equalities joined by `∨` | 0.935 G | 0.974 G | 0 |
| 7 | 1.070 G | 1.301 G | 0 |
| 8 | 1.193 G | 2.966 G | 1 |
| 12 | 1.692 G | 3.776 G | 1 |
| 30 | 3.962 G | 12.618 G | 5 |
| 9 clauses `(j ≠ c ∨ n = d)` joined by `∧` | 1.775 G | 0.881 G | 0 |
| 10 such clauses | 1.953 G | 6.505 G | 6 |
| 12 terms `(i % 5 = a ∧ n = b ∧ j ≠ c)` joined by `∨` | 5.783 G | 23.856 G | 49, IR 1,001 lines against 368 |
| 16 such terms | 22.633 G | 30.974 G | 270, IR 7,662 lines against 484 |

The last two rows also show the right side being copied once per way the
left side can fail, so the IR grows much faster than the condition.

Not affected, and faster than main: `∧` chains of `≠` up to 30 (5.635 to
4.464 G), membership in a literal list of pairs (12 items: 8.282 to 6.637 G),
tuples of numbers, short lists, derived records.

One more shape is slower without any closure:
`if h: (i, n, "a") = (i, n + 1, "a") ∨ (j, [n]) = (j, [n])`, 1.641 to 1.986 G
(21 percent). I didn't find why; the IR is nested `if`s on both.

Suggested follow-up ticket: the optimiser always removes a function passed
straight to `Decidable.andThen` or `orElse` (or shares the right side as a
join point instead of copying it). The performance log entry says "the
optimiser removes the function, so a condition is nested `if`s", which is
true only up to seven operands.

### L1 (low, checking cost): long closed `∧` chains and literal lists cost more to check

Instructions for `check --no-cache` of a one-declaration file. About 5.25 G
of each figure is loading std (a five-operand file costs 5.24 G on base and
5.33 G on new).

| Shape | base | new |
|---|---|---|
| `byDecision` on 400 closed `≠` joined by `∧` | 11.32 G | 12.93 G |
| the same, 700 | 22.01 G | 29.02 G |
| the same, 750 | 24.41 G | 32.83 G |
| the same, 760 | `E-RESOURCE` | `E-RESOURCE` |
| 400 closed `=` joined by `∨` | 9.95 G | 10.32 G |
| the same, 860 | 24.00 G | 25.44 G |
| the same, 900 | `E-RESOURCE` | `E-RESOURCE` |
| `[0..399].map (+ 1) = [1..400]` | 8.88 G | 9.95 G |
| 60 lists of 8, `≠` | 8.34 G | 9.16 G |
| `if h:` on 400 open `≠` joined by `∧` | 29.77 G | 30.56 G |
| the same, 800 | 87.76 G | 80.40 G |
| `∧`/`∨` tree, depth 11, closed | 17.43 G | 17.99 G |
| `∉` a literal list of 400 | 15.86 G | 16.43 G |
| `∈` a literal list of 1,000 | 12.07 G | 12.37 G |

The worst is the closed `∧` chain: 26 percent more at 400 and 44 percent
more at 750, net of loading std, and the gap grows with the length. The
limit itself ("a value was too large to write out") is reached at the same
length on both, to within 10 operands. Everything else is within 5 percent,
except literal list equality (about 25 to 30 percent net).

### L2 (low, text): two stale comments, one overstated log line

- `examples/accept/cases-decision.sw:15` says "`Decidable.or` decides left to
  right", and `examples/accept/auto-parts-as-written.sw:4` says
  "`Decidable.and` fits". The instances are now `orElse` and `andThen`; the
  lane changed the same sentences in `auto.rs`.
- `docs/performance/log.md`: "the optimiser removes the function" needs
  "for up to seven operands" until M1 is fixed.

### L3 (low, test): the new test has no case where the right side is needed

`run::the_right_side_of_a_named_condition_is_skipped` is sound: I ran its
program by hand. On base every one of its six expressions is `E-RESOURCE` on
`--machine`, and the four conditions are on `--native` too; on new both
routes print `0 1 1 0` and `0 1`. Two gaps, neither serious:

- Its first line would also pass if the right side were never run at all.
  Only the last expression (two equal lists) needs a right side. The
  JavaScript twin has a "needed" run; this one doesn't.
- The two list comparisons pass on base's native route, so only `--machine`
  tests them.

### L4 (low, not reproduced): a lemma stated on `Decidable.and` no longer matches a condition's term

A proof that rewrote the unfolding of `if h: a ∧ b` with a lemma whose
statement spells out `Decidable.and da db` would find no match now, since
the term is `Decidable.andThen da (_ => db)`. The two are equal by
computation (the builder's `byComputing` probes show it), and nothing in std,
`aoc/`, `games/`, `tools/` or the examples does this (grep), so I didn't
build a reproducer.

### Aside, not this lane

`docs/syntax.md` says `i >= xs.length || xs.getLt i == x` works. On base and
new alike,
`def useLeftOr (xs: List Nat) (i x: Nat): Nat := if xs.length <= i || xs.getLt i == x then 1 else 0`
(with `import Std (List, Text)`) is `E-TYPE-MISMATCH`: "expected
`¬(xs.length ≤ i)`, but this has type `Unit`". Worth a ticket.

## The five questions

### 1. Can it accept something it shouldn't, or make a term the kernel rejects?

No, as far as reading and probing show.

- The delayed `()` is bound with `Ctx::define`, so its slot evaluates to the
  constructor and never to a variable. No value computed under it can mention
  it, so nothing read back from a value refers to it either. The only way the
  body can hold its index is a term that names the slot directly, and under
  the lambda that index is a variable of type `Unit`, which is well typed.
  A body would be wrong only if a type in it depended on the slot being
  `()`, and `delayed` is set only when nothing after the binder (later
  binders and the result) mentions it.
- `delayed` is read from the written type and looked up by position; a type
  written through a nickname just takes the old path.
- `cx.reset(mark)` runs on every exit, so the definition never outlives the
  search.
- Every term found is still checked by the kernel.

Probes, all accepted by the kernel, with the same answers on `run`,
`--machine`, `--native` and `--js`: a user's instance with `Unit → Decidable
q`; with `∀ [u: Unit] => Decidable q`; with `∀ [auto u: Unit] => Decidable
q`; with `Unit → Unit → Decidable q`; with a dependent `(u: Unit) → Decidable
(q u)` (not delayed); with `Unit → ∀ (h: p) => Decidable q` where the inner
decision is found under a real binder after the defined one; an instance with
`[auto t: Unit]` and one with `[auto t: Option.IsNone None]` used on the
right of `∧` and `∨`; all of these nested in each other, under `let`s,
`match` arms and a lambda. The kernel term for the mixed case is
`Decidable.andThen (Nat.decEq x 2) (_ => Imp.dec … (_ h => Decidable.andThen
… (_ => Decidable.orElse … (_ => AutoU.dec ([auto u: _] => …)))))`.

### 2. Does anything that checked before no longer check?

Nothing found.

- A file of 30 theorems and definitions (unfolding conditions on `∧` and
  `∨` by cases, `==` on lists, pairs, a record, a three-constructor type and
  a record holding `List (List Nat)`, a pair and an `Option`; `byDecision`
  with an open variable on the right, `1 = 1 ∨ n = 5` and `¬(1 = 2 ∧ n =
  5)`; membership): byte-identical output from base and new.
- 14 examples about decisions (7 accept, 7 reject, among them
  `auto-parts-as-written`, `decide-premise-under-binders`, `and-undecidable`,
  `auto-membership-absent`): identical output.
- Limits: see L1. Same threshold for `∧` and for `∨`.
- `tools/fmt`: `checked 150 namespaces of fmt`, 74 s, 1,318 G instructions.
- AoC, each with `--no-cache`: `Aoc.Year2026.Day09` (16 namespaces, 40 s),
  `Aoc.Year2025.Day02` (7, 23 s), `Aoc.Year2020.Day20` (4, 13 s): all checked.

### 3. Do the routes agree?

Yes. One program (a right side that uses the left's proof, `i < xs.length &&
xs.getLt i == x`; named `∧` and `∨` with a right side that never finishes;
lists of lists with a 300,000-element member; a pair of a long list and a
list of `Text`; `Text`; a list of records holding a long list; a three-level
mix of `∧`, `∨` and `¬`) prints the same seven lines on new's `run`,
`--machine`, `--native` and `--js`, and they equal base's `--js`. Base's other
three routes fail with `E-RESOURCE`, as the ticket says.

`Text.decEq` is unchanged in source; only what it depends on moved, which is
why the pin changed. Its value is still the decision of whether the two
character lists are equal, which is what the native computes, so the new pin
is right. The native is in use on new: the record workload with a `Text`
field costs 3.41 G, against 7.54 G when the same compiler is pointed at
base's std and the pin doesn't match.

That last figure matters for the builder's numbers: comparing by
`STITCHWORT_STD_DIR` with the new compiler turns off every native whose pin
changed, so a "before" figure taken that way is too high for any program
that compares `Text`. The entries in the performance log read as lists of
numbers, so they are probably unaffected; I compared against a real base
compiler throughout.

### 4. Is anything slower at run time?

Yes: M1. Otherwise faster or equal: short lists 1.139 to 0.914 G, a derived
record 3.396 to 3.408 G, `∈` with `∧` and `∨` 1.846 to 1.418 G, generic
`[auto eq: DecEq a]` code over pairs of lists 15.357 to 13.707 G, `Text`
pairs 13.988 to 13.284 G.

`lower::derived_equality_of_nested_lists_is_specialised` passes (1.3 s) and
`lower::the_library_s_determined_fields` passes (30.2 s).

### 5. Comments, docs, the test

`docs/syntax.md` is right in all four places changed. The comments in
`auto.rs`, `Decidable.sw` and `ListOptionPair.sw` are right; the doc of
`decide_under` says "a `()` that `X` doesn't mention", and the test is in
fact that nothing after the binder mentions it, which is the stronger and
correct condition. Stale comments and the log line: L2. The test: L3.

## What I ran

- `dev/build-base --out …/review-7547` (registers the worktree
  `/private/tmp/claude-550/s/318779087158/scratchpad/review-7547/base-bcc21bd77f`).
- `task test:one -- -E 'package(stitchwort-rt) & binary(it) & (test(lower::derived_equality_of_nested_lists_is_specialised) | test(lower::the_library_s_determined_fields))'`:
  2 passed.
- `stitchwort check` in `tools/fmt`, and of three AoC days, with
  `STITCHWORT_JOBS=2`.
- Probe files, generators and outputs under
  `/private/tmp/claude-550/s/318779087158/scratchpad/review-7547/` (`p/` for
  checking and routes, `perf/` for run time, `ex/` for the examples).

## What I didn't check

- The examples suite, the hash snapshots, the language server's goal display
  and the wasm build: the verifier's.
- The lane's two CLI tests through cargo: I ran their programs by hand on
  both compilers instead.
- Run time on `--machine` and JavaScript for M1's shapes (answers only).
- Why the three-part pair condition under M1 is 21 percent slower.
- AoC and `tools/fmt` checking cost against base (they were only checked on
  new).
- Whether the kernel has a rule making every `Unit` equal to `()`; the
  argument in question 1 doesn't need one.

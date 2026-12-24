# SW-7580 review: a state handler beside operations that never resume

Independent review of `lane/SW-7580` (five commits, `404304c5a9` to
`4c330bd9e9`), 23 Dec 2026, about 20 minutes. Read-only on code; nothing was
built. Compilers compared: `base-d967471901` (before) and `base-3cdb2d566b`
(after), each with its own runtime library.

## Verdict

**Merge.** I could not make the change give a different result, a different
order of effects, or a crash. Nothing below blocks; four follow-ups are worth
tickets (tests for the conservative side, a guard comment on what "empty"
means, the runtime library sharing a crate with the optimiser, and a build
blow-up that was there before).

## What was run

Six hand-written probe programs and three generated ones, each on nine
routes: `run`, `run --machine`, `build --native`, `build --native --optimize`
before and after, and `run --js` after. All nine outputs were byte-identical
for every program. Expected values for the awkward lines were worked out by
hand from the tree's reading (the handler's fold performs an outer operation
as soon as the program does; a state operation waits for the state), and
matched.

The probes are in
`/private/tmp/claude-550/s/318779087158/scratchpad/review-7580/t/`
(`a1.sw` to `a5.sw`, `d1.sw`, `grow.py`, `run.sh`); that folder is scratch,
so the ones worth keeping are described under "Tests" below.

| Probe | What it tries | Handler removed? |
|---|---|---|
| `a1` | An ability `Ask (a: Type)` whose answer is `a`, at `Empty` and at `Nat` (handled by resuming twice); an ability with one operation that never resumes and one that resumes twice; an answer type `Never = MkNever (e: Empty)`, empty but not without constructors | no, on every line (correctly declined) |
| `a2` | State-like handlers of the program's own that resume twice, run code after resuming, fail from a clause, get their state late (`let go := handle …` then a state that may itself quit), apply the result twice (`go 1 + go 5`), or return it unapplied to be called three times | no (declined) |
| `a3` | `State`, `Counter` and `Fail` nested in all four orders with the catch inside, between and outside; `IO` in the row with prints either side of the failure; a catch inside the state's computation (`retry`) | yes, 14 twins before, 38 after |
| `a4` | Three failing abilities (one with three operations) and functions with smaller rows in other orders called from larger ones, under five handler orders and seven starting states; one row-polymorphic function used at a failing row, a resuming row, both together and none; the same ability nested inside itself; the handler passed as a function | yes |
| `a5` | A type indexed by a row-carrying type with a number field the runtime doesn't store, matched in a function that gets a copy for failure rows (the `determined.rs` path) | yes |
| `d1` | A non-tail recursion under `State` beside `Fail`, 1,000 to 20 million deep | yes |
| `g1`-`g3` | Generated: K failing abilities, F functions over shuffled subsets of them calling each other, handlers in random order with the state handler at a random depth | yes |

AoC 2024 day 17: the repo has no input for it (only days 1 to 10 are in
`aoc/inputs/2024`), so it was run on `aoc/examples/2024/day17.txt`: same
output and exit status before and after, on `run` and `run --machine`.

## 1. Same results

**Found sound.**

- *What counts as never resuming* (`FinalRows::all_final`): every constructor
  of every part of the row's operation type must have an answer that
  evaluates, with the constructor's fields as free variables, to a data type
  with no constructors. Anything else is "not known": a type variable, an
  answer that depends on a field, an indexed family with any constructors, a
  recursive type without a base case, `Never` above, a type not fully
  declared. `a1` confirms the three I could write down are declined, and that
  `Ask Empty` reached through a type variable is declined too. A type that
  becomes empty after substitution is only seen once the substitution has
  happened in the term being lowered, which is the right side to err on.
- *Row variables*: a row variable is not a failure row. A function over any
  row gets one copy per combination of "this row parameter is a failure row"
  (a bit per row parameter), chosen at each call from the actual row
  (`is_final` on the argument). `a4`'s `poly` and `polyLoop` at `{Quit}`,
  `{Flip}` (resumed twice), `{Quit, Flip}` in both handler orders and the
  empty row all agree.
- *Handlers that do something else*: a clause that resumes twice, runs code
  after resuming, or fails itself is not Tail or Abort, and the handler is
  left on the runtime (`a2`, no twins).
- *State given late, stored or passed on*: `FinalRows::site` needs
  `bind fold (go => go s)` with `go` used once and `s` plain. `a2`'s `late`
  shows the order that matters is kept: with a program that quits before
  touching the state, and a state that would itself quit with 77, the answer
  is the program's `err 1`; with a program whose first operation is a state
  operation it is `err 77`. Applying twice and returning unapplied agree.
- *Several failing abilities, moved between rows* (`maps.rs`): 70 cells in
  `a4`, each naming which ability's handler caught and with what, agree. A
  wrong side in a renaming would show as the wrong handler's thousand.
- *The same ability twice*: `a4`'s `same` (a `Counter` inside a `Counter`,
  `Quit` beside both) agrees.

**One thing to write down (low).** "No values" is read as "a fully declared
data type with no constructors". That is right today: std has three such
types (`Empty`, `Void`, `Effect.NoOp`), and `Array` and `Float` are records.
If a type is ever given to the runtime as a constructor-less declaration with
native values, an operation answering it would be taken as never resuming and
its continuation dropped, silently. A sentence at `all_final` saying so, and
ideally a test that fails when a constructor-less type gains a native
representation, would keep that from happening by accident.

## 2. Which state survives, and order

**Found sound.** `a3` prints, for each of the four nestings of `State`,
`Counter` and `Fail`, the states left and the error text (which itself quotes
both states at the point of failure): identical on all routes, and equal to
the hand reading (a handler outside the catch keeps its state, one inside
loses it). With `IO` in the row the prints before the failure appear, those
after don't, in the same order everywhere. `retry` (a catch inside the
state's computation, where the inner block changes the state and then fails)
keeps the inner changes, as the tree does.

Not tried: `Partial` in the row. I could not write, in the time, a program
where non-termination and a failure compete in an order the change could
alter; by the code, a state that calls a definition which isn't a
constructor, literal, lambda or native arithmetic within four unfoldings is
not "plain", so the site is declined.

## 3. `crates/core/src/determined.rs`

**It affects lowering only.** `Replay::assume_ctor` became
`Replay::assume_constant` (evaluate a closed term, substitute it for a
variable of the replayed context). Its one caller is
`crates/rt/src/lower.rs:834`; nothing in the kernel, the elaborator or the
caches calls it, and the module's own doc says the kernel never reads this
module. The other crates that mention the module use `ctor_determined` and
the like, which the diff doesn't touch.

The one way I could see it going wrong: the copy for failure rows stands one
canonical row (`Ops Void (o => Void)`) in for every failure row, so a replay
that unified that row against a particular one (`{Quit}`) would call a live
branch impossible. The checker rules the program out first: matching a value
whose type index mentions a row variable against a constructor with a
particular row is `E-INDEX-STUCK` ("types aren't taken apart by matching").
With the index a variable (`a5`), the copy `Probe.depth[0][Ops][Total]` is
made and its rebuilt number field is right on every route.

## 4. Resources

- **Union-find's memory** reproduced: 29.2, 102.9 and 73.9 MB at 200,000
  nodes (before, after, plain twin). At 50,000: 10.5, 39.1, 27.8; at 800,000:
  93.0, 169.7, 155.2. After minus plain is 11, 29 and 14 MB: it doesn't grow
  with the array (which at 800,000 nodes would add tens of MB if a second
  copy were alive), so it is not an array held past a change.
  `run --machine --profile` at 20,000 nodes says "array copies: none" before,
  after and for the plain twin, and reports 7 twins, 0 residual folds, 0
  operations routed to the effect runtime. The plain twin's own 74 MB is the
  same shape, so the cost is that of ordinary recursion, as the log says. I
  did not find what makes a frame of the handled convention dearer than the
  plain twin's.
- **Depth limit**: 20 million deep, after: `run`, `build --native` and
  `build --native --optimize` stop with `[E-RESOURCE] ... recursed more
  deeply than allowed ... deepest in Probe.down (15999999 frames pending)`,
  exit 2; `run --machine` the same at 1,999,999 frames (also at 3 million);
  `run --js` finishes. Before, all finished. No crash on any route. This is
  the user-visible cost of the change and is in the log; it is the same
  trade SW-7542 made for `State` alone.

## 5. Growth

Copies for failure rows are per function and per set of row parameters (a
bit each, canonical row), so a function has at most 2^(row parameters)
copies however many different failing rows it is used at. Renaming twins are
per function, convention and renaming, and can multiply with the number of
distinct (smaller row, larger row) pairs.

| Program | Lowered functions, before / after | Optimised executable, before / after | Build |
|---|---|---|---|
| 3 abilities, 4 functions | 17 / 22 | 1.97 / 1.87 MB | |
| 5 abilities, 12 functions | 39 / 58 | 2.74 / 2.29 MB | |
| 6 abilities, 40 functions (507 lines) | 111 / 207 | 5.81 / 3.96 MB | 9.2 s, 485 MB / 10.5 s, 531 MB |

So about twice the functions, smaller executables, and 14% more build time
on the worst I generated. No blow-up attributable to the change.

**Was there before (medium, its own ticket):** 8 abilities and 120 such
functions (`python3 grow.py 8 120 4`, 1,364 lines) did not build in 100 s on
*either* compiler, each at 6.0 GB resident when stopped. I did not find which
phase; it is not this lane's, but rows of eight abilities moved between
orders is exactly the code this work invites.

*Followed up in SW-7623:* [SW-7580/grow.py](SW-7580/grow.py) is a
reconstruction of `grow.py` from this description (the original was scratch
and is gone), so its programs are like these, not the same. The time was
mostly in checking `main`; the figures are in the
[performance log](../performance/log.md).

## 6. `foreach` and `list` 3 to 4% up

Reproduced: `foreach` 434 to 449 instructions a step, `list` 434 to 448.
What I can show:

- The program's own machine code is identical. Disassembling both `foreach`
  executables and normalising addresses, the first 9,154 lines (every
  `_Probe.*` and `_Std.*` function) are the same instruction for
  instruction; the first differences are two `adr` offsets, and everything
  else that differs is in Rust functions of the runtime library.
- The runtime library is not the same code. `libstitchwort_standalone.a` is
  33.46 MB before and 33.67 MB after, and the linked executables hold
  different sets of out-of-line functions: after has
  `thread_local ... stitchwort_rt::text::Units ... get_or_init_slow` as a
  function of its own where before has none, and before has nine
  `hashbrown ... reserve_rehash` instances that after arranges differently.
  The library is built from `stitchwort_rt`, the crate this lane edited, so
  the compiler made different inlining choices in it.

So it is the runtime library's code, not the lowered program. I could not
show which function carries the 15 instructions (that needs a per-function
count on both). **Worth a ticket:** while the runtime library and the
optimiser share a crate, any optimiser edit can move every benchmark by a
few percent with no change to generated code, which makes the performance
log noisy at exactly the level it reports.

## The departure from the design's §8

The design asked for marked operations and a primitive for the fold's
result; the lane reads the answer types when lowering and reuses the empty
row's form with a computation as the result. I think that is the better end
state: the decision is made from the kernel's own evaluation of the answer
type, it covers a user's abilities with no marking, and std core and the
runtime are untouched. Its cost is that three recognisers go by the shape of
what the elaborator and optimiser emit (`FinalRows::site` and `first`,
`final_forward`, and `maps.rs` running a mapping's optimised code
symbolically). Each gives `None` on anything unexpected, so a change
upstream costs speed, not correctness, and the `has_twin` assertions catch
it. Two small notes: `given_state` builds a `bind` with `Refl` in its four
type positions ("which nothing reads"), which is fine while such terms never
reach anything that evaluates types, and deserves that sentence where the
terms are consumed too; and `maps.rs`'s fuel and rule caps (20,000 steps, 64
rules) fail closed.

## 7. Tests and comments

The new tests cover what is removed well (the builder's mutation runs show
each mutant caught by at least one). What I saw no test for is the
*declining* side, where a mistake would be silent and wrong:

- an ability with one operation that never resumes and one that does (a
  mutant of `all_final` that accepts when *any* operation is final);
- an answer type that is a parameter, at `Empty` and at a type with values;
- a state given late that would itself fail, against a program that fails
  first (a mutant of `plain` that always says yes);
- three failing abilities moved between rows in different orders (a wrong
  side in `maps.rs`), if `other_handlers_beside_failures_agree` doesn't
  already do it: I didn't read that test's body;
- the depth message on each route.

`a1`, `a2` (the `late` line) and `a4` are ready-made for the first four.
Comments: the module docs of `final_rows.rs` and `maps.rs` say why, not
what, and read well cold.

## Not checked

- `handlers.rs`, `lower.rs` and `specialise.rs` were not read line by line;
  `final_rows.rs`, the `fusion.rs` diff and `determined.rs` were.
- `Partial` in the row; quotient types as answers; the real day 17 input.
- Whether `Value::var` in `all_final` takes a level or an index (either way
  the variables are distinct and free, which is all emptiness needs).
- Compile time on large real programs (the whole AoC project): the
  verifier's or Overmind's.
- Cycles, and which runtime function accounts for item 6.

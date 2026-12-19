# SW-7337 review: `Rebuild`'s read-backs share one environment

19 Dec 2026, Fable review lane. Reviews commit `13e9b95399` on
`lane/SW-7337` (`crates/core/src/check.rs`, `Rebuild::read_back`). No code
changed by this review. Tags: **[read]** seen in code; **[measured]** a
command run for this note; **[derived]** reasoning from what was read.

## Verdict: merge

The change is what it says: the same values, verdicts and kernel step
counts, with one environment where there were many copies. No fixes
needed. Two notes for the record, neither blocking:

1. One corner can lower an *elaborator* step count by a step or so
   (never a kernel one, never a verdict): section 2, "The one place a
   count could move". Not seen on any probe.
2. The main checkout's release binary
   (`/Users/agent/repos/mdr/stitchwort/target/release/stitchwort`, built
   20:24) is **not** a baseline for this lane: it gives different steps
   from the lane's parent commit on 25 std declarations. The comparison
   below uses a binary built from the parent commit instead. See
   "Findings".

## 1. Is the lazily built environment always the right one?

Yes. **[read]**

- `Rebuild.rho` is `&'r [Value]`, a shared borrow held for the whole life
  of the `Rebuild`. Nothing in `impl Rebuild` writes it, and the borrow
  checker stops anyone else writing the slice while the `Rebuild` lives.
  There is no depth or level field beside it: `read_back` takes its level
  from `self.rho.len()` each time. So there is no place where a `Rebuild`'s
  `rho` or depth changes; a `Rebuild` never goes under a binder (function
  types are read back and evaluated whole, by the machine).
- All five constructions pass a slice that outlives the `Rebuild` and is
  not touched meanwhile: `substitute_in` and `refine_in` (a local
  `identity` vector from `identity_in`), `substitute` (a local `env`),
  `reread` (a local `identity`), `reread_in` (the caller's `env`, borrowed
  for the call). Each `Rebuild` is a local of its function and dies at the
  return.
- This is the difference from `Ctx`, whose `Slots` must drop its shared
  environment in `changed()` because its vector is mutable. `Rebuild` has
  nothing to invalidate.
- Interior mutability inside a `Value` (a glued call's kept unfolding) is
  behind an `Rc` that a clone shares, so a copy made at the first read-back
  and one made at a later read-back hold the same cells. `eval` made its
  copy with the same conversion (`env.into()`, that is
  `Env::from(&[Value])`, `closure_env::build`), so the values in the
  environment are the same clones either way.
- Order inside `read_back` is unchanged where it matters: the read-back
  (`quote_folded`/`quote`) runs first, so a budget error there leaves
  `shared` unset; an error in the evaluation leaves it set and correct.

## 2. `eval` against `eval_shared`

`eval(g, env, t)` is `run(g, Control::Eval(Rc::new(t.clone()), env.into()))`
and `eval_shared` is the same with the `Env` passed in (`value.rs:1289`,
`1294`). **[read]** The machine is the same; the only difference is that
closures made by different read-backs of one `Rebuild` now hold the *same*
`Env` node (and its extensions share its blocks), where each read-back had
a node of its own. Within one read-back the closures already shared one
node. So the question is who can tell two equal environments apart by
identity. Every reader of an environment's identity or reference count
**[read]** (`grep` for `ptr_eq`, `address()`, `is_shared()`,
`unshared_copy`, `strong_count` over `crates/core/src` and
`crates/elab/src`):

| reader | what it does | effect of sharing |
|---|---|---|
| `value::same_closure_layer` (`value.rs:9414`) | closures with the same body `Rc` *and* the same environment node are identical at once | needs the same body `Rc<Term>`. Two read-backs quote two fresh terms (no quote memo, no term interning; `Value::Pi`/`Lam` are the only holders of a closure, and both are read back by applying the closure), so closures from different read-backs never share a body. Unchanged. |
| `elab::check::same_value` (`check.rs:545`) | a kept context is "the same" if its function types have the same body `Rc` and environment node | same argument: needs the same body `Rc`. Unchanged. |
| `value::ShapeCache` (`value.rs:8976`) | remembers a closure's hash by (environment address, body address) | a distinct body is a distinct key; the same key means the same closure. The closure is kept alive while its address is a key. Unchanged. |
| `identical_within`'s `seen` set (`value.rs:9376`) | past 64 pairs, a pair of parts at the same two addresses is skipped | see below. |
| `env_metrics::record` (`value.rs:2306`) | counts shared against unshared extensions | a counter under `STITCHWORT_ENV_METRICS`, no behaviour. |
| `test_levels::below`, `elab::trace` | walk each environment once, by address | a debug check and a yes/no walk with no budget; fewer repeats, same answers. |
| `eval_ends` (`value.rs:2445`) | evaluates a cast's ends in `unshared_copy()` | untouched by this change; it is called by the machine with whatever environment it has, as before. |
| `Env::drop`/`take_node` | frees values when the last holder goes | section 3. |

Nothing mutates an environment in place when it is uniquely held
(`Env::extend` always builds a new node; the only `Rc::get_mut`s are in
`take_node`, when the last holder frees it), so the machine cannot behave
differently for a count of 1 against a count of 2.

**`Unchanged` and `Rebuild`'s own memos.** `Unchanged` never looks at an
environment: it turns every closure down. `Rebuild`'s memos are keyed by a
constructor's fields (`fields.is_shared()`) and a spine
(`spine.shared_key()`), both reference-count tests, and the shared `Env`
holds one more clone of each of `rho`'s values for the rest of the
`Rebuild`'s life (before, such a copy lived only during an evaluation, and
after it only if the result kept a closure). That cannot flip a test
**[derived]**: the extra holder only adds to the count of an allocation
`rho` already holds, and an allocation reachable from a value being
rebuilt *and* held by `rho` already had two holders. An allocation only
the rebuilt value holds is not in the shared `Env`. (And a memo that is
filled but never hit changes nothing: the memo only saves visits of a
part reached twice.)

**The one place a count could move.** `identical_within` charges a step
per pair, then, past 64 pairs, skips a pair whose two addresses it has
seen. When two closures are compared, the values of the variables their
bodies use are pushed as pairs of *slots* in the two environments. With a
copy per read-back these were slots in two different nodes; with one node
they are the same slot on both sides, and the same pair for every two
closures compared in that walk. A repeated pair is still charged its one
step but its children are not walked. For a value against its own clone,
`same_layer` pushes no children at all except for a function or function
type (one closure pair, settled at once): a variable, a constructor
(`Rc::ptr_eq` on fields), a spine, a call, an equation and a sum all stop
on a pointer test. So:

- For the kernel's four entry points (`substitute_in`, `refine_in`,
  `substitute`, `reread`) `rho` holds only variables and the case's
  constructor value (`identity_in` replaces every other slot by its
  variable). No slot is a function, so no children either way: **kernel
  step counts are identical, not just on the probes.** **[derived]**
- For `reread_in` (the elaborator's `families.rs:669`), `rho` is the
  elaborator's context, where a `let` slot can hold a lambda or a function
  type. If one goal has two function-typed parts read back separately,
  both mentioning such a `let`, and they are later compared in one walk of
  more than 64 pairs, that walk is a step shorter per repeat. Same answer
  (a pair already compared, by the invariant `identical_within` documents),
  a lower count only, elaborator budget only. Not seen in 14,783
  declaration rows below or the lane's 2,051.

No answer can change: every identity test above is a shortcut for "equal
contents", and a node's contents never change while a second holder can
see them (`closure_env.rs`'s invariant).

## 3. Lifetime, memory, drop order

- **Lifetime.** `shared` lives until the `Rebuild` is dropped, at the
  return of the entry point that made it. `rho` is borrowed until then
  anyway, and holds the same values, so nothing is kept alive longer: the
  shared `Env` holds clones of values `rho` already owns. **[read]**
- **What results pin.** A closure in a result pinned a whole copy of the
  context before (the closure's environment is the whole `rho`), and pins
  the one shared node now. The set of values kept alive by a result is the
  same; the number of nodes and reference counts is lower. The lane
  measured peak memory unchanged (470 MB and 495 MB).
- **Drop.** Dropping the `Rebuild`'s handle when results still hold the
  node is a count decrement. When nothing else holds it (no read-back made
  a closure), `Env::drop` takes the node apart through `drop_nested`, which
  is bounded, and the values it frees are clones whose originals `rho`
  still holds, so that is decrements too. Field order doesn't matter: no
  other field of `Rebuild` refers to the environment.
- **Freed work.** Before, n read-backs built and freed n nodes of
  `rho.len()` values; now one. That is the gain measured.

## 4. Tests and probes run

**The named core tests** **[measured]**, in the worktree:

`STITCHWORT_TEST_THREADS=2 NEXTEST_TEST_THREADS=2 nice -n 15 nix develop -c
task test:one -- -E 'package(stitchwort-core) & binary(it) &
test(/rebuild::|kernel::|refine|subst/)'`: **111 passed**, 423 skipped,
0.8 s, including the lane's
`rebuild::reread_function_types_share_one_environment`.

**Probes** **[measured]**: `STITCHWORT_JOBS=2 nice -n 15 BIN check
--no-cache --timings=all --std-dir <worktree>/crates/elab/src/std FILE`,
the whole output compared after blanking the millisecond columns and
sorting the rows: exit status, messages, each unit's nodes and
declarations, and every declaration's steps, nodes, read-back and frames
(the library declarations each file pulls in are rows too).

- "before": `13e9b95399^` built in a scratch worktree through kache
  (`cargo build --release -p stitchwort-cli`, 30 s).
- "after": the worktree at `13e9b95399`'s code, rebuilt for this review
  (the binary found there was 10 s older than `check.rs`), copied to
  scratch.

| `examples/accept/` file | exit | declaration rows | result |
|---|---|---|---|
| `fin-table-deep.sw` | 0 | 2,591 | identical |
| `indexed-families.sw` | 0 | 795 | identical |
| `case-tree-chains.sw` | 0 | 634 | identical |
| `cases-refined-earlier-hypothesis.sw` | 0 | 2,590 | identical |
| `impossible-case-indexed-hypothesis.sw` | 0 | 516 | identical |
| `nested-data-shapes.sw` | 0 | 2,745 | identical |
| `function-induct-nested.sw` | 0 | 1,186 | identical |
| `vec-library.sw` | 0 | 2,697 | identical |
| `cast-ends-tested-once.sw` | 0 | 515 | identical |
| `opaque-nickname-lambdas-erased.sw` | 0 | 514 | identical |

14,783 rows in all (many the same library declarations met again), no
difference in any column but the times. Each binary gave the same counts
on a second run of `fin-table-deep.sw`, so the counts are deterministic.

Not run: the lane's own 400-constructor probes (the lane measured them),
the guard test without the change (the lane reports it failing with a
copy per read-back, and by reading it must: each `eval` made a new node),
and anything broader.

## Findings

- **Main's release binary is not the lane's parent.** Asked to compare
  with `/Users/agent/repos/mdr/stitchwort/target/release/stitchwort`
  (built 20:24), I first got 25 differing rows on `fin-table-deep.sw`, all
  library declarations: steps a little higher in main's binary
  (`Std.Omega.Fact` 1,182,583 against 1,182,097, `Std.Text.dropSpacesHead`
  6,372 against 5,949) and one read-back (`Std.List.permRefl` 3 against
  1). A binary built from `13e9b95399^` agrees with the lane's on every
  row, so the difference is between main's binary and main's code, not
  this change: no commit under `crates/` separates the lane's base from
  `main`. Main's binary looks stale by one or more of the evening's merges
  (SW-7321 or SW-7331 by the kind of rows), or was built another way.
  Worth one look by the orchestrator before the next comparison against
  it; a verifier that runs that binary may be testing older code.
- **Comment worth a line (optional, not a fix).** `Rebuild.shared`'s doc
  could say why it never needs dropping, unlike `Slots.shared`: `rho` is a
  shared borrow for the `Rebuild`'s life. The next reader will ask.

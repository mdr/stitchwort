# SW-7236 kernel review: the pending one-call lives in its frame

Reviewer: Fable, 18 Dec 2026. Commit reviewed: `c52aa529f6` on `lane/SW-7236`
(`crates/core/src/value.rs`: `DefCall`, `def_call_arg`, `def_call`,
`def_call_args`, `Frame::DefCallArg`, `Frame::DefCallLast`; `docs/core.md`,
"A call is one application"). It reworks SW-6505, reviewed in
[SW-6505-kernel-review.md](SW-6505-kernel-review.md).

## Verdict

**Merge.** Read against SW-6505's code, the machine makes the same
transitions with the same values: same arguments, order, icity and
environments, the same single `Unfold` with an equal spine, the same number
of frames and steps. I found no soundness problem. Three notes follow, none
blocking: the tests don't exercise the new code directly (N1, worth a small
follow-up lane), one liveness case is still worse than before SW-6505 (N2,
performance only), and a doc sentence is slightly too strong (N3).

This review is by reading; I ran no tests or probes (no doubt needed one).
The lane's runs (core `it`, soundness, hash_stability, import_cost) are the
evidence that the corpus agrees.

## What I checked

**1. The argument walk.** `def_call` counts the `App` nodes from the term's
root down to the `Def`, passing through `Loc` and `Ann` and nothing else (a
`let`, a lambda or any other node between applications makes it return
`None`, so such a term never becomes a `DefCall`). The outermost `App`
holds argument `count - 1`, the next one down `count - 2`, and so on.
`def_call_arg(term, count, k)` skips `count - 1 - k` `App` nodes from the
root and returns the next one's argument and icity, passing through the
same two wrappers. That is the entry `written[k]` of SW-6505's array, which
the old `Vec` copied from. Edges: `count = 2`, `k = 0` skips one and takes
the inner argument, `k = 1` takes the root's; `count = 8`, `k = 7` takes the
root's, `k = 0` skips seven and takes the eighth `App`'s, which is the one
directly on the `Def` (or on wrappers around it). `next` calls the walk
only for `k < count`, so it never reaches the `Def`; the `unreachable!` is
unreachable, since the frame's `term` is the same immutable `Rc<Term>`
`def_call` walked and `count` is the number it counted. `count as u8` is
safe: `count <= DEF_CALL_MAX = 8`. Icity comes from the same `App` node as
the argument, in `def_call_args` and again in `resume` (which pushes the
value with the icity of argument `spine.len()`, the one the frame was
waiting for, because the spine is untouched while the frame waits).
Arguments that are themselves calls are just `Rc<Term>`s here; they get
their own `def_call` when evaluated.

**2. Order and environment.** Unchanged from SW-6505. `def_call` takes the
quick arguments in order until one isn't, then `def_call_args` continues
from `spine.len()`, which equals that index because only `Elim::App`s are
pushed, one per argument. Each argument is evaluated in the call's
environment: `call.env.clone()` for a middle one, `call.env` moved for the
last. The first non-quick argument gets `quick` called on it twice (once in
`def_call`, once in `def_call_args`), as in SW-6505; `quick` has no effects.
Nothing is evaluated twice or skipped. The erased-parameter test still
indexes by `call.spine.len()`.

**3. `DefCallLast`.** It is pushed only when `spine.len() + 1 == count`,
that is for the last argument, and only on the branch that is neither quick
nor erased. Its `resume` pushes the value with the stored icity and returns
`Control::Unfold(id, spine)`. SW-6505's `resume` pushed the value, called
`def_call_args`, found no argument left and returned the same
`Control::Unfold`. So everything downstream of the unfold (opaque, frozen,
erased and glued definitions, dictionaries, natives, floats, the arity
tests in `unfold_now`) sees what it saw. Resources: one `push` at the same
point either way (so the depth limit is hit at the same frame), one
`resume`, the same steps; nothing moved, so D3447 isn't even needed. If
that `push` fails the error propagates as before.

**4. Frame size.** `const _: () = assert!(size_of::<Frame>() <= 64)`
(value.rs:1800) is unchanged and unconditional on 64-bit targets, so the
build itself proves `DefCall` inline and `DefCallLast` fit.

**5. What is dropped.** `DefCallLast` drops the term and the environment
before the last argument is evaluated. After that point SW-6505 used
neither: only `id`, the spine and the icity. No other code reads these
frames: `Frame::DefCallArg`/`DefCallLast` appear only where they are
pushed, in `resume`, and in `resume_rare`'s list of frames it doesn't
handle; `note_deepest` (the "recursed too deeply, unfolding …" message)
counts only `Unfolded`, `UnfoldedNative` and `Scrutinee` frames. Dropping
the environment earlier changes reference counts, which the kernel reads in
a few places (`Shared::into_unique`, `Spine::push`'s `make_mut`,
`Values::is_shared` and `Spine::shared_key` for conversion's memo,
`env_metrics`); all are reuse-or-copy and memoisation choices that don't
change values, and the counts are now what they were before SW-6505 for a
last argument (`AppFun` held no environment either).

## Findings

**N1 (tests, low-medium; follow-up, not blocking).** No kernel-level test
exercises the new code. `crates/core/tests/it/def_call.rs` (SW-7229) has
three tests: two apply `sum8`/`sum9` to number literals, which are all
quick (`Term::Nat`), so neither `DefCallArg`, `DefCallLast` nor
`def_call_arg` runs; and a sum is symmetric, so they couldn't see two
arguments swapped even if it did. The third covers an erased non-quick
first argument of two, which takes no frame either. A wrong walk would be
caught today only indirectly, by the corpus (soundness examples, hash
snapshots, std), which is strong evidence but not a pinned test. Missing,
all small and in that file:

- `a_non_quick_argument_lands_in_its_own_position`: definitions that
  return their `k`-th parameter (or a positional value such as a list of
  the parameters), arities 2, 3 and 8, with non-quick arguments (`IdNat n`
  or `plus a b`) in each pattern: first only, last only (`DefCallLast`
  straight from `def_call`), a middle one only, all of them (`DefCallArg`
  seven times then `DefCallLast` at arity 8), and alternating.
- `a_call_through_locations_and_annotations_takes_the_same_arguments`:
  the same with `Loc` and `Ann` wrapped around inner applications and
  around the `Def`.
- `a_stuck_call_reads_back_with_each_arguments_icity`: a call that stays
  neutral (a case stuck on a variable, or an opaque definition) with mixed
  implicit and explicit non-quick arguments; `quote` gives back the
  arguments in order with their icities.
- `nine_non_quick_arguments`: the first eight as one call, the ninth
  applied after, with a position-sensitive result.
- While running: a non-quick argument followed by a non-quick erased one
  (`DefCallArg`, then the erased push and the unfold with no further
  frame), and a non-quick last argument after an erased one.

**N2 (performance, low; a ticket).** One liveness case is still worse than
before SW-6505. While a program runs, a non-quick argument whose every
later argument is non-quick and erased (the common shape `get xs (f i)
proof`, proofs last) is evaluated under `DefCallArg`, which holds the
environment. Applied one at a time, the outer application took the
`AppErased` path, which holds no environment, and the inner one `AppFun`,
which holds none either, so the environment was free while that argument
ran. `DefCallLast` only covers the literally last argument. Trailing
*quick* arguments are not a regression: `AppArg` held the environment for
them before too. The five benchmarks are back at the baseline, so this
shows in none of them; a fix would be to use `DefCallLast` when every later
argument is quick or erased, storing nothing but pushing those onto the
spine first (the erased placeholders can go on at once; quick ones need the
environment only to be read now). Values are unaffected.

**N3 (doc, trivial).** `docs/core.md`'s new sentence is accurate except
for "so the environment is freed when the nested applications would have
freed it", which is false in N2's case. Either fix N2 or say "while its
last argument is evaluated". "Allocating nothing more" is right as written
(the spine's own allocation is "the spine so far"). The performance log
entry's status line says "in review"; it wants "merged" when it is.

## Not done

- No tests run and no probes written: nothing I read left a doubt that
  one would settle, and the lane's worktree binary was not rebuilt by me.
- I didn't re-measure allocations or peak heap; the figures are the
  lane's.
- I didn't re-review SW-6505's own argument (when one call equals nested
  applications); this change doesn't touch it.

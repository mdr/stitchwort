# SW-7254 kernel review: `DefCallLast` for an argument followed only by quick or erased ones

Reviewer: Fable, 18 Dec 2026. Commit reviewed: `d37e42f83d` on `lane/SW-7254`
(`crates/core/src/value.rs`: `Spine::set_arg`, `quick_def`, `is_quick`,
`rest_ready`, `def_call_args`, `Frame::DefCallLast`, `resume`; `docs/core.md`,
"A call is one application"). It answers N2 and N3 of
[SW-7236-kernel-review.md](SW-7236-kernel-review.md).

## Verdict

**Merge.** The call unfolds with the same spine, at the same step, with the
same number of frames as before; the only things that moved are *when* the
later quick arguments' values are made (before argument `k` is evaluated,
not after) and what the waiting frame holds. `quick` reads nothing that
argument `k`'s evaluation can change, so the order can't matter. I found no
soundness problem. Four notes, none blocking: N1 (a wording limit of "holds
no environment"), N2 (tests worth adding in a small follow-up), N3 and N4
(doc wording).

This review is by reading; I ran no tests (no doubt needed one). The lane's
runs are the evidence that the corpus agrees.

## What I checked

**1. Taking later quick arguments first.** `quick` returns `Option<Value>`,
not a `Result`: it takes no step, pushes no frame, charges no budget and
can't fail. Case by case, what its answer depends on:

- `Var`: a clone of `env.var(ix)`. The environment is immutable and the
  same `call.env` is used either way. A value headed by a metavariable or a
  glued call is cloned as it is, unforced, and shares its cells with the
  environment's copy, so a later solution or forcing is seen identically.
- `Nat`, `Sort`, `Refl`: constants. `Chars`: `chars::value` of the
  registered text representation, a builtin that doesn't change in a run.
  `Ctor` with no fields: `native::ctor`, which reads only `builtins().nat`.
- `Lam`: a closure over `env.clone()`, the same environment.
- `Def`: `quick_def`, which reads the definition (`arity`, `proof`,
  `opaque`, `fold`, `assumption`, `body`: immutable behind `&Ev`) and the
  machine's modes: `erasure.active()`, `erasure.program_running()` and the
  transparency set (through `hidden`). It never unfolds anything and runs
  no native: the value is `erased()` or the bare `Neutral(Def)`.

So the one thing that could make "before `k`" differ from "after `k`" is a
mode changing while `k` is evaluated. Every writer of those modes is
bracketed: `Erasure::running` and `Transparent::set` are guards restored on
drop, held by callers outside the machine's run; `Erasure::stop`/`put_back`
are paired in `erase::in_own_view` (no early exit between them: the closure
returns a value, not `?`), `determined.rs` (a guard) and `machine.rs:92-99`.
A nested evaluation inside one of those brackets finishes or fails inside
it; no frame of this stack is resumed in between. If `k`'s evaluation
fails, the frame is dropped unread. So the modes at the resume of
`DefCallLast` are the modes at its push, and `quick` then would have given
what `quick` now gives. The same holds for the erased-parameter test
(`erasure.active()` and `erase::of_def`, a per-definition answer that is
cached once computed).

**2. `is_quick` against `quick`.** They agree exactly: the same six
unconditional forms, `Def` through the same `quick_def` (called with no
evaluation between `rest_ready` and the fill loop, so the same modes),
`Ctor` on `args.is_empty()`, `Loc` looked through (a loop for `quick`'s
recursion), and `Ann` not quick in either. This matters in one direction:
if `is_quick` said yes where `quick` declined, the fill loop's
`unwrap_or_else(erased)` would put the placeholder in a position that isn't
erased, silently. It can't today, but nothing but reading ties the two
functions together (N2, first item).

**3. The erased test.** `rest_ready` asks `erasure.active() &&
of_def(call.id).params.get(j) == Some(&true)` for position `j`;
`def_call_args` asks the same with `call.spine.len()`, which is `j` when it
gets there. The fill loop tries `quick` first and erases only on `None`,
the order `def_call_args` uses (a quick argument for an erased parameter
keeps its value in both). `of_def` out of resources returns an uncached
"erases nothing": then argument `k` wasn't erased either, non-quick later
arguments fail `rest_ready`, and the call takes the old `DefCallArg` path.

**4. The placeholder and `set_arg`.** The spine is made by `def_call`
(`Spine::new()`) and receives exactly one `Elim::App` per argument, in
order, so the application at index `k` is argument `k`; `k < count <= 8`,
so `k as u8` is exact. Calls of more than eight arguments never reach
here as one call (`def_call` declines; the inner eight-argument application
is its own call). `Loc`/`Ann` wrappers sit between applications and are
skipped by `def_call_arg` as before. `set_arg` keeps the icity pushed with
the placeholder, which is argument `k`'s. The spine has one owner (moved
from the `DefCall` into the frame), so `make_mut` doesn't copy; if it did,
the result would still be right.

Nothing can see the placeholder. `Frame::DefCallLast` is named in three
places outside tests: where it is pushed, `resume`, and `resume_rare`'s
list of frames it never gets. `note_deepest` counts only `Unfolded`,
`UnfoldedNative` and scrutinee frames. No code walks, clones or reads back
pending frames (`Stack` is touched only by `push`, `push_segment`, `pop`
and `counted().len()`); a resource error or the failed `push` drops the
frame and its spine through `Spine`'s ordinary drop. The `Kept` memo and
the `Unfolded` frame are made at `Control::Unfold`, after `set_arg`. There
is no `catch_unwind` in the file.

**5. Resources.** One `push` at the same point as before (the old code
pushed `DefCallArg` there), so the frame limit refuses at the same frame;
one `resume`; the same single `Unfold`. Between the old resume and its
unfold only `quick` calls and spine pushes ran, none of which is counted.
So steps, frames and budget errors are at identical points; D3447 isn't
needed. Allocation: the later arguments' closures and the full-length spine
exist while `k` is evaluated, earlier than before, against the environment
the frame no longer holds.

**6. Frame size.** `const _: () = assert!(size_of::<Frame>() <= 64)`
(value.rs:1843) is unchanged; the variant swapped an `Icit` for a `u8`.

**7. Reference counts.** `Control::Eval(arg, call.env)` moves the
environment, so `k`'s evaluation may now own it uniquely where
`DefCallArg` shared it. Every count-sensitive operation in the file is
reuse-or-copy, and the spine's clones of environment values keep those
values' own counts above one, so nothing is updated in place under the
spine. Same position as the last-argument case reviewed in SW-7236.

## Findings

**N1 (wording, trivial).** "Holds no environment" is true of the frame, but
a later quick argument that is a lambda is a closure over `env.clone()`,
so with a trailing lambda (`foldl xs (f i) (x => …)`) the environment stays
alive through the spine while `k` is evaluated. That is no worse than
before (`AppArg` held it, and `DefCallArg` after SW-6505), and the core.md
sentence ("freed no later than the nested applications would have freed
it") is right. Only the performance log's "Trailing quick arguments now
release the environment too" overstates it for lambdas. No code change
wanted.

**N2 (tests, low; a follow-up ticket).** The two new tests are good: the
`spread` test reaches `DefCallLast` at indices 0, 2, 3 and 4 with a
position-sensitive result, and the unit test covers a trailing `Var` and
the frame's shape. Missing, all small:

- `is_quick` and `quick` agree: a unit test over one term of each form
  (each quick form, each under `Loc`, a `Def` of each `quick_def` arm, a
  non-empty `Ctor`, an `App`, an `Ann`) asserting `is_quick(t) ==
  quick(t).is_some()`, plain and while running. This pins the one
  silent-wrong-value direction in 2.
- A trailing lambda that uses the environment, called by the definition
  (the closure made early is the right one).
- A trailing quick argument under `Loc`, and `Loc`/`Ann` around the inner
  applications, with a non-quick argument before it.
- Eight arguments, the first non-quick and seven quick after it, distinct
  values, position-sensitive.
- A call that stays neutral (fewer arguments than the arity, or stuck)
  taken through `DefCallLast` with `k` implicit and a trailing explicit
  argument: `quote` gives the arguments in order with their icities.

**N3 (doc, trivial).** core.md says "for an erased parameter while a
program runs"; the code tests `erasure.active()`, which is false for a
program run with erasure disabled. "While erasing" is exact.

**N4 (doc, trivial).** The performance log's SW-7254 entry says "in
review"; it wants "merged" when it is.

## Not done

- No tests run, no probes; the measurements are the lane's.
- I didn't re-review SW-6505's argument that one call equals the nested
  applications; this change doesn't touch it.

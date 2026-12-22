# SW-7417 review: closures and paps give up a shared value first

Reviewer: Opus, 22 Dec 2026. Commits reviewed: 065353d0db (the change),
2b37eee1bd (performance log), 9d09854dd5 (doc), on branch `lane/SW-7417`
(`git diff main...HEAD`). Precedents: SW-7407 (77e74b2fa9, cells) and
[SW-7425-review.md](SW-7425-review.md) (a pap's shared head).

## Verdict

**Merge after one fix: add the ordering test below.** The change is
correct. Every path gives up the kept shared value before it frees
anything it took out, and checks sharing at the moment that matters.
But the lane's new test passes even when that order is wrong, so a later
refactor could bring back nested frees, and stack overflows on long
chains, without any test failing. The test in §1.4 fails with a stack
overflow when the order is reversed and passes on the branch. I ran it
both ways. It is about 30 lines, so I haven't committed it here.

The trade is worth merging. Expressions gains −1.7%. Disk's +0.4% is
real but small: it comes from `free_chain`'s cell loop, which LLVM now
compiles as one loop shared with closures (§3). Nothing on disk's path
moves except `free_chain`. A follow-up can try to win it back.

## 1. Memory safety and drops

Everything here is safe Rust on `Rc`, so a value can't be freed twice or
leaked by these edits. Every kept value ends in `*v = Value::Erased` or
`drop(take(..))`, which drop it, and there is no `forget`. The real risk
is the invariant behind `take_owned_from`: dropping the kept value must be
a decrement only. If it ever frees the value, that free runs nested
inside the holder's drop, and repeated once per link of a chain it
overflows the stack. I checked each path for that.

### 1.1 Order: the kept value goes before anything taken out is freed

- **`Fun::drop`, one owned child** (closure, or pap whose head was given
  up or isn't deep): `owned_fields`, then `take` the child, then
  `give_up_shared(fields)`, then `free_chain(child)`. This is the same
  order as `Fields::drop`. After the child is taken, the only deep value
  left is the kept one (`Deep::One` means exactly one non-kept deep
  field), so `give_up_shared` drops just that value.
- **`Fun::drop`, work list:** `take_children`, then `give_up_kept`,
  then `free(&mut pending)`. `give_up_kept` covers both closures
  (captures) and paps (head and args). Without it, the kept value would
  be dropped by the field drop glue *after* `Drop::drop` returns, which
  is after `free`. That is exactly the nesting bug, and `give_up_kept`
  is what prevents it.
- **Inside `free`'s loop:** `take_children(&mut v)` keeps the value, and
  `v` is dropped at the end of the iteration, before the next pop.
  `Fun::drop` then runs on a closure or pap whose only deep value is the
  kept one. `owned_fields` skips it as shared (`Deep::None`), and the
  drop glue decrements it.
- **`free_chain`:** `v = child` keeps the child alive in a temporary
  while the old `v` drops. The kept value's other references, including
  any inside the child, are all still alive, so the drop is a decrement.
- `Fun::take_children` is only called on a `Fun` that is about to be
  dropped: from `value::take_children` (in `free`) and from `Fun::drop`.
  `Resume`, `StateRun`, `TranslateResume` and `Capture` use `take_from` or
  push directly. None of them calls `Fun::take_children` on an inner
  `Fun`, so nowhere does a kept value sit in a `Fun` that outlives a
  `free`.

### 1.2 When sharing is checked

- **A value shared only because this closure holds it twice**
  (`captures [x, x]`, count 2). `owned_fields` keeps the first copy
  (shared) and counts the second as owned. The second copy is shared too,
  but `kept_shared` is already set, so it is counted as the child. The
  child is taken, the first copy is given up (count 1), then
  `free_chain` frees `x`. On the work-list path, `take_owned_from` makes
  the same choice. With three copies, two go to the list: the first
  popped is still shared and only decrements, the second frees.
- **A pap whose head is also an argument** (count 2, both held by this
  pap). In `Fun::drop` the shared head is dropped first (count 1).
  `owned_fields(args)` runs *after* that, so it sees the argument as
  unshared and frees it as an owned child. That order is correct; the
  other order would keep a value nobody else holds. Inside `free`'s
  loop, `take_children` keeps the head and pushes every argument. Then
  `Fun::drop` drops the head (count 1), and the pop frees the argument.
- **A count that falls to exactly 1 after earlier drops.** Between each
  sharing check and its give-up there are only `mem::take`s, never a
  drop: `owned_fields`, then `take`, then `give_up_shared` in both
  `Fun::drop` and `Fields::drop`; `take_children`, then the end of `v`'s
  scope in `free`. So a value seen as shared is still shared when it is
  given up. Something freed later can bring the count to 1, but by then
  the kept copy is already gone.
- `Value::default()` is `Erased`, so a head taken in `Fun::drop` is no
  longer deep or shared. Later `is_deep`/`is_shared` checks and
  `give_up_kept` see nothing there.

### 1.3 Long chains

Every path above is a loop or a work list, and `free_chain` now handles
closures with a kept capture without a work list. The lane's test frees
million-link chains of four shapes, each with and without an outside
reference, and checks the final count. I also ran SW-7407's, SW-7425's
and the older chain tests (§4).

### 1.4 What the new test does not catch

In `chains_capturing_a_shared_value_are_freed_without_recursing`, the
shared value's other references are in the *rest of the chain*. If the
give-up happened after the child was freed, freeing the child would
release the whole rest of the chain first. The late give-up would then
free one small two-cell value, nested one level deep, never once per
link. So the test passes whichever order the code uses. It also passes
on `main`, where these chains took a work list. That's fine for a test
against recursion, but it means nothing checks the new order.

**Fix:** add a test where the kept value's only other reference is
*inside what is taken out*, so that a wrong order recurses once per link:

```rust
/// SW-7417: a closure or pap whose shared value's only other
/// reference is inside what it takes out gives that value up first;
/// freed the other way round, each link would free the next nested.
#[test]
fn a_kept_value_shared_only_with_what_is_taken_out_is_given_up_first() {
    for kind in 0..4 {
        let mut next = Value::Fun(Rc::new(Fun::DoneK));
        for i in 0..1_000_000u64 {
            let held = Value::data(7, [next.clone()]);
            next = match kind {
                // One owned capture beside the kept one: `free_chain`.
                0 => Value::Fun(Rc::new(Fun::Closure {
                    lambda: 0,
                    captures: vec![next, held].into(),
                })),
                // Two: the work list (`give_up_kept`).
                1 => Value::Fun(Rc::new(Fun::Closure {
                    lambda: 0,
                    captures: vec![next, held, Value::data(8, [Value::Nat(i)])].into(),
                })),
                // A pap of an unshared deep head (work list), and of a
                // head that isn't deep (`owned_fields`).
                2 => Value::Fun(Rc::new(Fun::Pap {
                    head: Value::Fun(Rc::new(Fun::Global(0))),
                    args: vec![next, held].into(),
                })),
                _ => Value::Fun(Rc::new(Fun::Pap {
                    head: Value::Tag(0),
                    args: vec![next, held].into(),
                })),
            };
        }
        drop(next);
    }
}
```

Measured: it passes on the branch (0.31 s). It aborts with "has
overflowed its stack" when `Fun::drop` is changed to call
`free_chain(child)` before `give_up_shared(fields)` and `free(&mut
pending)` before `give_up_kept()`. The lane's test still passes with
that change.

A smaller gap: the comment on the test's kind 2 says "a head that owns
nothing". `Value::Fun(Fun::Global)` owns nothing, but `is_deep` counts it
as deep, so that pap takes `Fun::drop`'s work-list path, the same as
kind 3. The test still covers that path, but no pap in it reaches the
`owned_fields` path for a head that isn't deep. The extra test's kind 3
(`Value::Tag` head) does.

## 2. Behaviour

- **Results, messages, hashes:** the change touches only the runtime's
  drop code. Values, their order of evaluation and every output are
  unchanged. No compiler, term or hash code changes. The lane reports
  that every benchmark run matched `expected.txt`.
- **Allocation traces:** the order in which a kept cell is `dec`'d moves
  earlier, relative to its neighbours taken out of the same closure or
  pap. Machine and native use the same `rt` drop code, so their traces
  move together. `alloc_trace::*` in `stitchwort-rt::it`, including the
  `a_mapped_list_is_reused_in_place_and_freed` snapshot, passes
  unchanged (§4). I didn't run the `crates/native` trace comparisons
  (`n1`…`n4`). They compare machine and native on the same runtime, so
  they can't diverge from this change. The verifier can run them.
- **Call counts:** a `dev` probe only. A pap with a shared head whose
  args then go down the work list now counts as `Free::Pap` with a work
  list, as before.

## 3. Disk's +0.4%

I built `stitchwort-standalone` at the merge base (21801313b8) and at the
lane commit (065353d0db) in two modes: the dev shell's incremental
release build (no wrapper, as `build:base` builds) and a non-incremental
release build. Then I compared the `rt` objects with `llvm-objdump`.

| function (instructions) | base, incr. | lane, incr. | base, non-incr. | lane, non-incr. |
|---|---:|---:|---:|---:|
| `Fields::drop` | 142 | 142 | 214 | 214 |
| `free` | 106 | 106 | 166 | 166 |
| `free_chain` | 212 | 146 | 211 | 146 |
| `Fun::drop` | 136 | 150 | 137 | 209 |
| `Fun::take_children` | 127 | 135 | 407 | 503 |

`Fields::drop` and `free` are byte-identical between base and lane in
both modes, apart from addresses. The functions sit in the same codegen
units at the same offsets. Disk frees no closures or paps, so the only
code on its path that changed is **`free_chain`**. On main, the `cell`
flag led LLVM to compile two specialised loops: the cell loop
special-cases the first field and walks fields with a post-incremented
pointer, and the closure loop is separate. On the lane, both arms now
call `owned_fields` on a slice, so they join and share one scan, which
counts an index, a byte offset and a pointer (three updates per field),
plus a branch to reach it. That is one or two more instructions per cell
taken by `free_chain`. Disk frees long cell chains, so this is a
plausible real cost of about 0.4%, not layout noise. The code that
changed is on disk's path, and the lane saw it in every round.

**A possible fix, unmeasured:** compute the child inside each arm of
`free_chain`'s `match`, through a small `#[inline(always)]` helper over
`owned_fields`, so that LLVM inlines a scan into each arm and the cell
arm gets its old specialised loop back. It adds code to `free_chain`,
and only `instructions.py` on disk and expressions can tell whether it
pays (it may cost expressions a little). Not a condition for merging.

**Measurement caveat (a tooling finding).** `dev/build-base` unsets the
compiler wrapper but keeps the dev shell's
`CARGO_PROFILE_RELEASE_INCREMENTAL=true`. So `build:base` produces the
incremental release build: 175 `rt` codegen units, against 16
non-incremental. The Taskfile's own note says that build runs about 3%
more instructions than the distributed one. Its summary still calls it
"the build users get". A lane worktree builds through kache, which
strips the flag, so a release build there is non-incremental. If one
side of a comparison came from `build:base` and the other from the
worktree, the modes differ. The log says "`task build:base` of main
against a release build of 065353d0db". Bridge's exact 0.00% suggests
the two builds matched here, but the log should say how the lane build
was made. `build-base` should export
`CARGO_PROFILE_RELEASE_INCREMENTAL=false` (a one-line fix, outside this
lane's scope). The shapes above are the same in both modes, so §3's
conclusion holds either way.

## 4. Tests run (worktree, release, `nice -n 19`, 2 threads)

- `stitchwort-rt` unit tests (`package(stitchwort-rt)`):
  `chains_capturing_a_shared_value_are_freed_without_recursing`,
  `pap_chains_are_freed_without_recursing`,
  `closure_chains_are_freed_without_recursing`,
  `shared_fields_are_freed_without_recursing`,
  `a_long_list_is_freed_without_recursing`,
  `a_deep_array_chain_is_freed_without_recursing`, and the §1.4 test
  (added temporarily): 7 passed.
- The §1.4 test and the lane's test with the give-up order reversed
  in `Fun::drop`: the §1.4 test aborted with a stack overflow; the
  lane's test passed. Reverted.
- `stitchwort-rt::it`: `alloc_trace::*` (5, including the trace
  snapshot) and `partial_handlers::*` (4): 9 passed.

## 5. Follow-ups

1. Add the §1.4 test (fix before merging, or the first follow-up).
2. `free_chain`: try per-arm scans to win back disk's 0.4% (§3),
   measured on disk and expressions.
3. `dev/build-base`: build non-incrementally, as its summary promises
   (§3 caveat).
4. The new test's kind 2 comment: "a head that owns nothing" takes the
   work list like kind 3, since `Fun::Global` is deep (§1.4).

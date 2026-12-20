# SW-7407 review: keeping one shared field in a cell being freed, `SmallVec` work lists and prim arguments, one ASCII lookup per text

Reviewer: Opus, 20 Dec 2026. Commit reviewed: 77e74b2fa9 (branch
`lane/SW-7407`, `git diff main...HEAD`, base eac7e0d5c9).

## Verdict

**Merge.** I found no use-after-free, double free, leak, wrong count or
stack-depth regression, and the observable results are unchanged: program
output, leak detection, the alloc-trace snapshot and `--profile` all
behave as before. Only diagnostics shift, as expected: the order of
`dec` lines in an alloc trace, and the call-counts walk statistics.
Octopus's +0.7% is real (I reproduced it). It comes from the free path,
which now checks whether each deep field is shared and calls
`take_owned_from` out of line. Against expressions −8.5%, bridge −5.9%,
disk −2.5% and scan −2.0%, it is not a reason to hold the change. I tried
forcing inlining as a fix and it made the other four worse (below), so I
changed nothing. Three small follow-ups are listed at the end; none
blocks the merge.

## 1. The rule "keep the first shared field and give it up with the cell"

The invariant that makes it safe: a kept field `K` has at least one
other strong reference when it is checked, and that reference is not
dropped before the cell drops `K`. Dropping `K` is then only a decrement,
never a nested free. I checked each path where it is checked and where it
is dropped:

- **`Fields::drop`, `Deep::One`:** take the child, then `give_up_shared`
  (drops `K`), then `free_chain(child)`. Nothing runs between the check
  in `owned_fields` and the drop of `K`.
- **`Fields::drop`, `Deep::Many`:** `take_owned_from` pushes the rest,
  `give_up_shared` drops `K`, and only then does `free` run. `owned_fields`
  and `take_owned_from` make the same choice, because no count changes
  between the two calls.
- **`Fields::drop`, `Deep::None`** (the only deep field is `K`): `K`
  stays and is dropped with the slice when `Rc` drops it, straight after
  `Fields::drop` returns, with nothing in between.
- **`free`'s loop:** `take_children` (into `take_owned_from`), then `v`
  goes out of scope at the end of the loop body, before the next pop.
  `v`'s own `Fields::drop` checks again and gets `Deep::None`, because
  `K` is still shared.
- **`free_chain`:** `owned_fields`, take the child, then `v = child`
  drops the old `v` before the child is looked at. The same `Deep::None`
  holds as in the loop.

The cases:

- **0 shared fields:** `owned_fields` behaves as `deep_fields` did, so
  this path is unchanged.
- **1 shared field, no others:** `Deep::None`, a plain decrement. Before,
  this went through `free_chain` to the same decrement.
- **1 shared field and unique fields:** `K` stays; the unique fields are
  freed after it is given up.
- **2 or more shared fields:** only the first stays. The rest go to the
  work list, as before.
- **Aliasing** (`(K, K)` with a count of exactly 2, both references in
  this cell): field 0 stays, and field 1 becomes the `One` child. Giving
  up field 0 takes the count to 1, and `free_chain` then frees `K`
  iteratively. This is the "chain of cells each holding the next twice"
  case. The lane's test covers it at 2,000,000 levels, and so does my
  probe below at 10,000,000 levels, on both the machine and native code.
- **`K` also reachable from a taken child** (`(K, C)` where `C` holds
  `K`): `K` is given up first (count 2 to 1), and the walk of `C` frees
  it later on the work list. The ordering comments in `Fields::drop` and
  `free_chain` state exactly this.
- **Cycles:** values are immutable and reference-counted, and in-place
  reuse only writes fields of a unique cell with values built before it,
  so a cell can't reach itself. The change doesn't alter that.
- **Weak references:** none exist (`Rc::downgrade` isn't used), so
  checking only the strong count is enough.
- **Reuse paths** (`sw_drop_reuse`, `sw_empty_cell`, the machine's
  `CtorReuse`): these overwrite the fields of a unique cell with `Erased`
  and drop the old values one by one, which doesn't go through
  `take_owned_from`. They are unchanged.
- **Error exits and handler frames:** `sw_release_up` and
  `sw_release_down` drop values normally. `Capture`, `Resume`,
  `StateRun`, `TranslateResume`, `Fun` and `Delay` changed only their
  work-list type, and they still use `take_from`, which takes every deep
  value. Only cells use the new rule.

There are no panics on these paths: drop code doesn't unwind, apart from
allocation failure, which aborts.

## 2. Deep structures

Freeing is still iterative. A kept field is only ever decremented, so
nested drops are bounded to the one level they were before. The probe
(`deep2.sw`, 10,000,000 levels each, with each structure dropped in a
single drop from a pattern match):

| Structure | Main, machine | Main, native | Lane, machine | Lane, native |
|---|---|---|---|---|
| Chain, each cell holding the next twice (`Node t t`) | ok | ok | ok | ok |
| Left spine tree | ok | ok | ok | ok |
| `List Nat` | ok | ok | ok | ok |
| List of lists | ok | ok | ok | ok |
| List of records sharing one list field | ok | ok | ok | ok |
| `List Char` from 10M chars of `"aé"` (ASCII and non-ASCII) | ok | ok | ok | ok |
| `List Char` from 10M ASCII chars | ok | ok | ok | ok |
| `"".toList` | ok | ok | ok | ok |

All runs gave the same output, with no signals and no stack overflow.
Peak memory was within 3% (2.82 to 2.97 GB), which is noise for a run
like this. A run at 3,000,000 levels with the structures kept alive to
the end also agreed.

## 3. Allocation tracer, leak tests, `--profile`

- **Alloc trace:** the same `alloc`, `dec` and `free` events happen;
  only the position of a kept field's `dec` moves earlier, to when its
  cell is freed. `leaks()` looks only at allocations against frees, so it
  means the same. The one alloc-trace snapshot
  (`a_mapped_list_is_reused_in_place_and_freed`) didn't change, and the
  lane's new `a_shared_item_is_given_up_with_its_cell` checks the new
  order.
- **Native leak tests:** `n4::every_error_exit_in_a_handler_frees_everything`
  and `handler_traces_are_the_same` compare native code with the machine,
  and both use the same runtime, so the shift happens on both sides. Both
  pass.
- **`--profile`** prints time per definition and has no memory lines.
  The cli `run::`, `copy_model` and `profile` tests pass.
- **Diagnostics that do shift** (call-counts builds only):
  - `hit_walk`'s walk and item counts drop, because kept fields are
    never walked.
  - `hit_free`'s `deep` flag is now true for a cell whose only remaining
    deep field is the kept one.
  - `WALK_GREW` still counts walks with more than 4 values at once, but
    its doc ("outgrew its first allocation") and the report line
    ("outgrew 4 at once") now describe a list that holds 8 inline. A
    one-line doc follow-up.

## 4. `SmallVec` sizes

- **`WorkList`** (`[Value; 8]`, 192 bytes): large walks spill to the
  heap through `SmallVec`'s own growth. In the 10M-level probes above,
  the list of lists and the list of records spill: each cons cell has
  two unique deep fields, and the walk pops the tail first, so the
  pending heads pile up to millions, as the heap `Vec` did before. `free` borrows the list,
  so a spilled buffer is freed when the caller's frame ends. Each
  `Fields::drop`, `Fun::drop`, `Delay::drop` and `ArrayItems::drop` frame
  now carries 192 bytes more stack, but these frames nest only to a fixed
  depth, so that is fine.
- **Prim arguments** (`[&Value; 4]` / `[Value; 4]`): an operation with
  more than 4 arguments spills. `eval_owned` already took `IntoIterator`
  and collects into its own `SmallVec<4>`, and the `IntoIter` drops any
  arguments left over if it returns early.

## 5. `chars_of`

- The `RefCell` borrow is held for the whole text. Nothing inside it
  calls `char_value` or `with_ascii` again: `Value::data` touches only the
  alloc-trace and census thread-locals, and building the list drops
  nothing. So a second borrow can't happen.
- Shapes changing between programs on one thread: the cache is keyed by
  the `char_` tag and rebuilt on a mismatch, as before.
- Non-ASCII characters: `ascii.get(code)` is `None` for 128 and above,
  so they get a fresh cell, exactly as `char_value` makes them. The probe
  mixes `é` in.
- Empty text: the result is `nil`, as before. One small difference: an
  empty text (or one with no ASCII) now builds the thread's table of 128
  ASCII cells if it isn't built yet, where before nothing was allocated.
  That is 128 extra allocations, once per thread. It could show in an
  alloc trace whose first conversion is of an empty text, but no test
  depends on it. Optional fix: return `nil` before `with_ascii` when the
  text is empty.

## 6. Octopus +0.7%

Instruction counts, `instructions.py --runs 2` (**measured**):

| Program | Main eac7e0d5c9 | Lane | Lane + forced inlining (experiment) |
|---|---:|---:|---:|
| scan | 23.09 G | 22.63 G (−2.0%) | 22.70 G |
| expressions | 38.24 G | 34.97 G (−8.6%) | 35.14 G |
| bridge | 22.90 G | 21.54 G (−5.9%) | 21.70 G |
| disk | 31.98 G | 31.22 G (−2.4%) | 31.53 G |
| octopus | 9.15 G | 9.21 G (+0.7%) | 9.20 G |

I profiled with `dev/profile_check.py` on a 3×3-tiled cavern, which
never syncs, so the program runs to its step limit. I sampled 25 s of
each binary, about 18,500 samples each, and compared busiest-thread self
samples:

- **Freeing:** `free` 404 on main became `free` 190, `take_owned_from`
  431 and `take_from` 73 on the lane, so about +290 samples (+1.6%).
- **The drop path as a whole:** `drop_glue` total went from 1,865 to
  2,039 and `Fields::drop` total from 1,555 to 1,758.
- **Partly offsetting:** `mi_malloc` went from 549 to 455 and `mi_free`
  from 750 to 670. `sw_prim` self rose from 75 to 187, but its total only
  from 809 to 844: the `SmallVec` collect costs a little more inline than
  the heap `Vec`'s allocation saved.

Octopus's frees are mostly cells whose deep fields are all unique (the
`(Position, Nat)` lists and grid rows), so the new rule finds nothing to
keep. It only adds an `is_shared` load per deep field and an out-of-line
call: `nm` shows `take_owned_from` and `take_from` as separate symbols on
the lane, where main had `take_from` inlined into `free`.

The experiment: `#[inline(always)]` on `take_owned_from` and `#[inline]`
on `take_from`, built in the scratch checkout. It took octopus only to
9.20 G and cost the other four 0.3 to 1.0%, so I didn't keep it. The
general-performance rule favours the change as it stands.

## Follow-ups (none blocking)

1. **`sw_prim` and `sw_test` could skip the collect altogether.**
   `args: *const *const Value` points at `n` live, aligned, non-null
   pointers, so `std::slice::from_raw_parts(args.cast::<&Value>(), n)`
   is already the `&[&Value]` that `charge_prim` and `eval` want, with no
   copy, `SmallVec` or `Vec`. That would remove `sw_prim`'s added self
   time on octopus. It needs measuring.
2. **`WALK_GREW`:** reword its doc and report line for the 8-slot inline
   list, or change the threshold to `> 8`, so that "grew" means spilled
   again.
3. **Optional:** in `chars_of`, return `nil` before building the ASCII
   table when the text is empty.

## Tests run (reviewer, in the lane's worktree, all passed)

- `stitchwort-rt` lib (with `dev-features`, so the alloc-trace test is
  in): 90 passed.
- `stitchwort-rt` `it`, excluding the heavy sweeps: 179 passed, 5
  skipped.
- `stitchwort-native` `it`, excluding `examples_agree` and `aoc`: 132
  passed, 19 skipped, including
  `n4::every_error_exit_in_a_handler_frees_everything`.
- `stitchwort-cli` `running`, `run::`, `copy_model` and `profile`: 55
  passed.
- `stitchwort-standalone`: 5 passed.
- The probes above (`deep.sw` at 3M levels, `deep2.sw` at 10M levels),
  on the machine and native code, main against the lane. The outputs
  agreed.

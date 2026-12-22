# SW-7425 review: a pap keeps one argument inline

Reviewer: Opus, 22 Dec 2026. Commits reviewed: a6c54db168 (inline
arguments) and eb8ed2ebab (shared-head free), with f2514e2cde's tests
(branch `lane/SW-7425`, `git diff main...HEAD`). Precedent:
[SW-7420-review.md](SW-7420-review.md).

## Verdict

**Merge.** No fixes needed. `Held<N>` is SW-7420's `Captures` with the
inline count made a const parameter. It still has no constructor that lets
a caller pick inline or boxed, only a count, so each pap's layout follows
from its argument count wherever it was made. Native code never reads a
pap's arguments. The shared-head free gives up the head before it frees
any argument, the same order `Fields::drop` uses for its kept shared
field, so nothing is freed while nested. Results matched `main` on every
probe and test I ran, on both machine and native.

## 1. Memory safety and drop correctness

**Construction.** Every `Fun::Pap` in the workspace is built in one of
these places:

| Site | Builds by | 0 / 1 / 2+ arguments |
|---|---|---|
| `machine.rs` `Instr::Pap` | `From<Vec>` | inline / inline / the vector's buffer becomes the slice |
| `machine.rs` apply, under-application | `from_exact(regs.drain(at..))` | `build`: inline, or `collect` into a slice (one allocation, as `drain().collect()` was) |
| `native_abi::sw_pap` | `read_from(args, n)` | `build`, reading each pointer once |
| `native_abi` slow apply, under-application | `From<Vec>` | as `Instr::Pap` |
| `direct::handlers::entry` | `from_exact(captures.iter().cloned())` | clones, as the old `(&[Value]).into()` did |
| `probe_layout`, tests | `From<Vec>` | as above |

`build`'s inline path raises `len` only after each slot is written. So if
`next()` panics partway (it can only panic in `from_exact`, on an iterator
whose `len()` overstates its items; `Drain` and `Cloned<slice::Iter>` are
exact), `Held::drop` drops only the slots that were written. An
understated `len()` leaves values in the iterator, which the iterator's
own drop frees. Neither case is UB. `read_from` reads each `args[i]`
exactly once, as its SAFETY note says. `sw_pap`'s caller gives up the
values, as before.

**Reads.** All reads go through `Deref`/`DerefMut`: `machine.rs:653`,
`native_abi.rs:2504` and `:2648`, the census, `take_children`, and the
new drop path. `len <= N` picks the union arm in `deref`, `deref_mut` and
`drop`, and nothing changes `len` after construction (the field is
private and has no setter). Inline, exactly `len` slots are initialised.
Boxed, the `Box<[Value]>` has length `len`. For `N = 1`, the inline arm
is 24 bytes and the boxed arm 16, and the boxed arm never reads the
remaining 8. No `Clone` exists for `Fun`, so there is no clone path to
check. Paps are shared by `Rc`.

**Drop: the new shared-head path (`value.rs`, `impl Drop for Fun`).**
- `fun_freed(self)` still runs first, on the whole pap, so the census sees
  the same sizes it saw when the pap was made.
- `head.is_shared()` (strong count > 1) is checked, then the head is
  dropped straight away with nothing in between, so the drop only
  decrements and never runs `Fun::drop`. Weak counts don't matter: a
  strong count above one means no free.
- It also holds when the head's other reference is inside the pap's own
  arguments (`pap h [h]`, or `h` deep inside `args[0]`). The head is given
  up first, so the reference left is in the argument, and `free_chain` or
  the work list frees it later, iteratively. This is the ordering rule
  `take_owned_from`'s doc states for cells, and here it holds by
  construction.
- `Deep::None`: returns. The non-deep arguments are dropped by `Held`'s
  drop glue, and they own nothing more (`is_deep` is false).
- `Deep::One(at)`: the argument is taken out and passed to `free_chain`.
  A pap is not a case `free_chain` follows (`Some(_) => break`), so a
  chain of paps goes to `free`'s work list one level at a time. In
  `free`, the popped pap is unique, `take_children` moves out its head
  and arguments, and its later `Fun::drop` sees only `Erased` fields.
  There is no recursion.
- `Deep::Many`: falls through. The head is now `Value::Erased` (the
  derived `Default`), which `take_from` skips, and the arguments go to
  the work list as before. No value is dropped twice: `mem::take` leaves
  `Erased` in each slot that was taken.
- Paps with an unshared head take the old path unchanged.

`pap_chains_are_freed_without_recursing` covers 10⁶-deep chains for all
three `Deep` cases (one argument, a scalar beside it, a cell beside it)
and checks that the head's strong count returns to 1. That rules out a
leaked or extra decrement of the head. It passes on `main` too, since
`main` freed paps by work list, so it guards against regressions rather
than proving a fix.

## 2. Layout

- `Fun` is `repr(u8)`: tag at byte 0, then `Pap`'s `head` (24 bytes) at 8
  and `args: Held<1>` (32 bytes) at 32, which totals 64. That is the same
  size as `Closure` (tag, `u32` lambda at 4, `Held<2>` at 8 for 56 bytes).
  The `size_of::<PapArgs>() == 32` and `size_of::<Captures>() == 56`
  asserts, with `Fun <= 64`, pin this. `a_value_is_three_words` still
  holds.
- Native code (`crates/native`) touches a `Fun` only through
  `FUN_KEY_MASK` (`n1/runtime.rs:63`, the apply cache's first-word key).
  The runtime defines the constants it uses (`FUN_GLOBAL`,
  `FUN_CLOSURE`, `FUN_CAPTURES_AT`), and none of them names a pap field.
  `n1.rs`'s only `Pap` handling is `Instr::Pap`, which calls `sw_pap`. A
  pap's first word is its tag byte plus padding (`head` starts at 8), and
  that byte never matches a cached `Global`/`Closure` key. The diff
  doesn't change this. `sw_apply_prepare` and the slow apply read
  arguments as `&[Value]` in Rust.
- `probe_layout` still checks the closure's boxed captures at
  `FUN_CAPTURES_AT`, its inline captures at the same place, the global's
  index, and the pap's variant byte. It has no pap-argument check, and
  needs none, since nothing reads pap arguments at an offset.
  `native_abi::tests::the_layout_probe_passes` passes.

## 3. Behaviour unchanged

- No code matched on `Box<[Value]>` and survived the type change: anything
  that called `into_vec`, `Box` methods or `Vec::from(args)` would no
  longer compile. All remaining uses are slice uses through `Deref`, and
  their semantics are the same: `held.len()`, `held.to_vec()`,
  `held.iter().cloned()`, `matches!(&args[..], [..])`.
- Over-application and under-application are unchanged: each still builds
  the full argument list, then a new pap, from a `Vec` or `Drain`.
- Debug output: `Held`'s `Debug` is `debug_list`, which prints the same
  `[a, b]` as `Box<[Value]>`'s. So messages such as "applied {f:?},
  which isn't a function" read the same.
- No equality or printing of function values involves pap arguments.
- Hashes: runtime only. No term, IR or cache format changes.
- Census: `fun_sizes` now counts a pap's arguments as a second allocation
  when there are more than one. Before, the threshold was
  `INLINE_CAPTURES` (2), so a two-argument pap's real second allocation
  went uncounted. The new figure is more accurate, and the census output
  for paps changes as a result (diagnostic only).
- Call counts: a shared-head pap with no deep arguments now records
  `hit_free(Pap, walked = false)`, where it used to record `true` (the
  head was pushed). The free-path counts are diagnostics, and no test
  pins pap frees (grep of `crates/*/tests` and `call_counts.rs`).
- Allocation-trace order is unchanged: the trace records only cell events,
  and the shared head is only a decrement. The arguments are freed in the
  same order as before (`free_chain` keeps `free`'s order).
  `n2b::closure_error_exits_make_the_machines_allocation_trace` and
  `a_free_takes_the_last_child_first_and_a_cell_before_its_children`
  pass.

Probe (`a.sw`: 400,000 one-argument paps `add4 j` kept in a list, then
applied once, twice and over-applied; direct paps of 2 and 3 arguments;
`map` with a three-argument pap). It printed the same on `main` and the
lane, natively and on `--machine`: `sum = 160000280800000` and `1234
9876 [1231, 1232, 1233] [4000, 5000]`. `/usr/bin/time -l` (two runs
each, including checking): peak memory 116.3/114.0 MB → 103.5/101.7 MB
native, and 113.8/113.6 → 100.9/101.3 MB on the machine, about −11%,
which fits one 40-byte allocation fewer per pap.

## 4. The measured claim

The log entry attributes −0.23 to −0.29% to the inline arguments and
**−2.14 / −2.29%** to both commits together. Most of the gain comes from
the shared-head free. That is plausible: expressions frees 5.3M paps,
almost all with a shared head (a global's function value from
`function_value`, or a twin), and −1.9% of 33.86 G is about 120
instructions per pap. Before, every such free made a `WorkList`, pushed
the head, popped it, and ran `take_children` on a shared `Fun`. Its one
deep argument (often a closure or a list cell) then went through `free`'s
general loop instead of `free_chain`'s, and it pays at every link of
whatever chain that argument heads. I didn't rerun the benchmark: the
lane may not, and the verifier's tiers don't measure it. Nothing in the
diff is specific to the benchmark. `INLINE_PAP_ARGS = 1` is the only
count that fits in 64 bytes beside a head, and the shared-head rule
applies to every pap, as `Fields::drop`'s rule applies to every cell.

## Findings

No blockers or majors.

- **Minor (no change asked).** The census table row
  (`value_census.rs:36`) reads "(in the closure)" in its last column,
  which now also covers paps. It is accurate enough.
- **Note.** The inline-only commit's gain on expressions (−0.25%) was
  smaller than one malloc/free pair per one-argument pap would suggest
  (3.33M paps). It may be worth a profile if someone revisits paps, but
  not a merge question.

## Tests run (in the worktree, one at a time, `nice -n 19`, 2 threads)

- `package(stitchwort-rt) & kind(lib)`: `value::tests::*` (12, including
  the two new tests), `native_abi::tests::the_layout_probe_passes`,
  `native_aot::tests::the_layout_is_words_in_order`, and
  `direct::handlers::tests::*` (5). 19 passed.
- `package(stitchwort-native) & binary(it)`:
  `n4::runtime_values_take_the_apply_fast_paths`,
  `n1::text_fold_as_a_function_value_runs_natively`,
  `handler_direct::a_function_value_with_no_entry_runs_by_the_fold`,
  `n2b::closure_error_exits_make_the_machines_allocation_trace`. 4 passed.
- The probe above, on `main`'s and the lane's release binaries, natively
  and on the machine: the same output.

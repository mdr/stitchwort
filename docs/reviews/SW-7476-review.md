# Review of SW-7476: freeing cells by a short path

Opus, 22 Dec 2026. Branch `lane/SW-7476` at 0f6f601437, against `main`.
Settled beforehand and not reviewed: the two limits (64 MB and 16 MB) and the
speed.

**Verdict: merge.** Four low findings, none needed first.

## What I found by reading

No use after free, double free or leak found.

1. **The unsafe code.** `give_up` (`crates/rt/src/cell_cache.rs`) takes a cell
   only when its strong count is 1 and it has no weak reference, and forgets
   the value before it writes the count words, so nothing else can reach the
   cell while they hold links. `pop` puts both counts back to 1 before the
   fields are read, so `free_emptied`'s assertion and the lists' invariant (weak
   count 1) hold. Each owning field is read out once. While cells wait, the only
   foreign code that runs is `drop(v)` on another kind of value, which can't
   reach them (they had no other reference) and never calls back into the
   cache. Pointers are rebuilt from integer addresses, as elsewhere in
   `native_abi.rs`. A panic can't unwind through it: `sw_release_words` is
   `extern "C"`, which aborts.
2. **Kinds of value.** `Value::owns` (`crates/rt/src/value.rs:464`) names the
   variants that own nothing and says true for any other, so a variant added
   later is dropped, not leaked. The five it names hold no pointer.
3. **Shapes.** A shared cell is only decremented, through the `Rc<[Value]>`
   itself and only when others remain, so no field is dropped there. A cell
   reached twice from one parent is decremented, then taken. No constructor
   has a cell of no fields (`Value::data` makes a `Tag`), and `put` would free
   one. Over eight fields goes to `free_emptied`.
4. **Drop sites.** `drop_value_untagged` calls it only behind an inline test for
   a count of 1. `unpack` has a second call, for a unique cell with fields the
   instruction doesn't name, but it is never reached: `Unpack` names every field
   (`crates/rt/src/code.rs`, at the instruction and where it is emitted). A field
   an arm doesn't use is named with no register and goes through
   `drop_value`, once. Both sites passed the same words to `sw_drop_words`
   before. The old path is kept by traced code, function values
   (`drop_fun`), the text fold, the effect runtime's error exits, and wide
   frames' `sw_release_down`: correct, only slower.
5. **Depth.** Cells take no stack. Any other kind of value goes to its own
   `Drop`, whose work list then frees everything below it, cells included, so
   there is one level of nesting at most.
6. **Room.** Push and pop, native and Rust, move `room` by `block_bytes(n)`; a
   refused cell leaves it. The lists go back to the executor on every exit
   (`finish`), are emptied when a crossing fails, and are freed when the executor
   is dropped. Nothing is kept across runs or threads. Lent with no room (a
   trace recording), the test against the limit can't pass.
7. **Counts and limits.** Steps, frames and ticks aren't touched.
8. **clang.** Helper prototypes come from the same Cranelift signature
   (`parameter_types`, `crates/native/src/c_backend.rs:373`), so the order can't
   differ. Generated C reaches memory through types that may alias, so the lists
   are read again after the call.

## Findings

None high or medium.

- **Low: the cache's switch no longer switches it off.** `cell_cache::ENABLED`
  is documented as the one switch, off meaning "the lists stay empty", and
  `caches_cells` tests it. `release_last` doesn't, so with it off freed cells
  would fill 16 MB that nothing takes from. Test it in `release_last`.
- **Low: dead code in `unpack`.** The `trace_refcounts` test around
  `release_last` can't be true, since traced code returned at the top of the
  function. The whole `partial` block around it is never reached either (point 4;
  it was so before this branch). Remove the test, and perhaps the block.
- **Low: the call-count report undercounts.** `release` never calls `hit_free`,
  so frees by cell size now leave out most of native code's. Count them in
  `release`, or say so at `Free`.
- **Low: a profile script misses the new name.** `dev/profile_causes.py`'s
  memory pattern lists `sw_drop_words` but not `sw_release_words`, where
  `release` may be inlined.

## Runs

All release builds.

- `crates/native/tests/cell_cache.rs`: 6 of 6 pass, before the faults and after
  undoing them.
- **AddressSanitizer**, the same 6 tests, all Rust code and dependencies
  instrumented (the stable compiler with `RUSTC_BOOTSTRAP=1` and
  `-Zsanitizer=address`): clean. It doesn't see inside generated code, nor a use
  of a cell that is on the list, since that memory is still allocated.
- **Poisoned cells**, for that gap: a temporary edit made `put` fill a cell's
  fields with `0xDD` as it lists it, so reading one as a value would give a bad
  tag and address. The 6 tests pass. disk, const-fold, scan, bridge, matcher and
  dijkstra print the expected output with `--native`; disk, const-fold and
  dijkstra with `--optimize`. Cells that native code lists itself were not
  poisoned.

Not Miri: it needs a nightly compiler, which the repo's shell doesn't have.

## Planted faults

Each was run against `tests/cell_cache.rs`, then undone.

| Fault | Caught by |
|---|---|
| A match moves a field to a register and also releases it | `a_run_frees_its_cached_cells_however_it_ends` (crash) |
| Native code releases a last reference twice | the same test (crash) |
| A cell with two references put on the list while one is still held | `release_frees_each_kind_of_value_once`, `release_does_not_recurse` |
| `pop` leaves the weak count holding the number of fields | five of the six (bytes left behind) |
| `Value::owns` says an array owns nothing | `release_frees_each_kind_of_value_once`, `release_does_not_recurse`, and the run test |
| `unpack`'s partial path doesn't erase the fields it moved | nothing, and 7 named tests of `tests/it` pass too: the path is never reached (point 4) |

The third is close to one of the lane's own. The first two are caught only by a
crash in one test, but that test runs untraced native code, which matters: the
allocation-trace tests turn the new path off, so they can't check it.

## Not checked

Speed and the two limits (settled); x86-64; a `value-census` or `call-counts`
build; the rest of the test suites; the interpreter, which doesn't use this path.

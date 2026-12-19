# Review: SW-7117, unsafe code for the chunked environment's node

19 Dec 2026, Fable, paper lane. Read: `docs/proposals/persistent-environment.md`
(the design, SW-7112), `docs/reviews/SW-7116-env-newtype.md` (stage 1's
review), `crates/core/src/value.rs` at `5860d8c140` (`Value` :25, `Closure`
:905, `Values` :923, `Env` :970, the size assertions :1081, `Frame` :1843,
`enter`/`extend` :2410, `eval_ends` :2549, the bounded drops :1096-1230),
`crates/core/src/check.rs` (`Slots` :38), `crates/core/src/env_metrics.rs`,
and the SW-7101, SW-7278 and SW-7299 entries of `docs/performance/log.md`.
No prototype branch or patch exists: the design is the note's §2(b) only.

Labels as in the design note: **[measured]** run for this review, with the
command; **[read]** seen in code or in a cited source; **[derived]**
arithmetic shown; **[estimated]** a guess, with its reasoning. Two things
were run, neither a cargo build or a test: a 60-line one-file `rustc` probe,
and one `check` of the SW-7299 deriving probe with the environment counters
on (§3.2).

## Verdict

**Don't allow the unsafe code: it isn't needed, and the construction the
note sketches is undefined behaviour as written.** The same node (one
allocation per extension, a 16-byte pointer, `Value` still 56 bytes) can be
built in safe Rust. Stage 2 can start with no trust decision beyond the one
any change to the evaluator's variable lookup already asks.

1. **The sketch is wrong.** The note builds the node by allocating memory
   itself and calling `Rc::from_raw`. The standard library says a pointer
   given to `Rc::from_raw` must have come from `Rc::into_raw`; anything else
   "is undefined behavior" [S1]. `Rc`'s allocation has its two counters in
   front of the value, in a layout the library doesn't promise. The honest
   unsafe versions are a hand-written reference-counted pointer (its own
   counts, `Clone`, `Drop`, `Deref`: 80 to 120 lines that touch unsafe, not
   20) **[estimated]**, or a crate, and neither crate found fits (§2.5).
2. **A safe construction gives the same layout.** Make the node generic in
   its last field, `Node<T: ?Sized> { spine, tail: T }`, build
   `Rc<Node<[Value; N]>>` with `Rc::new`, and let it coerce to
   `Rc<Node<[Value]>>`. This is the supported way to make a custom
   slice-tailed type [S2], and the coercion through `Rc` is in the standard
   library [S1]. The tail's length is a run-time number from 0 to 31, so
   `extend` picks the `N` with a 32-arm `match` (a macro). A probe with
   `#![forbid(unsafe_code)]` compiles on the repo's toolchain (rustc 1.99.0),
   prints `Env 16`, and reads back every variable of 300 environments built
   one on another, with siblings sharing their blocks **[measured]** (§2.1).
3. **The estimate** (29.7 s to about 19 s at depth 400) is the figure for
   stages 2 and 3 together and sits at the hopeful end. For stage 2 alone,
   expect about 21 s, somewhere in 19 to 23.5 s **[estimated]** (§3.1).
4. **Deriving would gain too.** On SW-7300's probe (400 constructors), 47% of
   the 4.25 M extensions are of environments 32 or longer, and they copy
   565 M values, 133 per extension; chunking would cut that to about 40 M
   **[measured, derived]**. Expect 14.9 s to about 11 to 12.5 s
   **[estimated]** (§3.2).

## 1. Soundness of the unsafe design

### 1.1 What the unsafe code would have to be

Three ways to get a slice-tailed node behind one 16-byte pointer with
unsafe code:

| way | what it is | problem |
|---|---|---|
| the note's: allocate, write, `Rc::from_raw` | about 20 lines | undefined behaviour by the documented contract [S1]; it might work today and break with a library update, silently |
| allocate a `Box` of the node by hand, then `Rc::from(box)` | about 25 lines; sound if the layout is right | `Rc::from(Box)` moves the value "to a new, reference counted, allocation" [S1]: two allocations and a copy per extension, so no better than the safe fallback |
| a hand-written counted pointer | `NonNull` to a `#[repr(C)]` header (count, spine) followed by the values; own `Clone`, `Drop`, `Deref`, `get_mut` | sound if every invariant below holds; 80 to 120 lines |

Only the third does what the note wants. Its invariants:

| # | invariant | enforced where |
|---|---|---|
| 1 | **Layout.** The allocation's layout is the header's extended by an array of n values, padded to the alignment; the header is `#[repr(C)]` so the tail's offset is the computed one (Rust's default layout promises nothing). Freed with exactly the layout it was allocated with. | locally: one function computes the layout for both; a debug assertion can compare it with `Layout::for_value` of the finished node |
| 2 | **Length.** The length in the pointer equals the number of values written, and is at most 31. | locally, by construction |
| 3 | **Allocation.** A null return goes to `handle_alloc_error`; the size is never zero (the header is always there). | locally |
| 4 | **Counts.** The count starts at 1, `Clone` adds one (and aborts on overflow, as `Rc` does), `Drop` takes one and at zero drops the header and each value once, then frees. | locally, but this is `Rc` rewritten: the part most likely to be subtly wrong |
| 5 | **Aliasing.** Only shared references are given out, except `get_mut` when the count is 1 (the bounded drop needs it). Every pointer is derived from the allocation's pointer, never from a reference to the header (which would not cover the tail under Miri's borrow rules). | locally; only Miri checks the second half |
| 6 | **Dropping once.** The bounded drop moves values out of a uniquely held node and leaves cheap placeholders; no value is dropped twice or left behind. | **far away**: `detach`, `take_values`, `drop_nested` and `free_iteratively` (`value.rs:1096-1230`) reach into the environment; a new pointer type must give them a safe way in, and its soundness then depends on how they use it |
| 7 | **Panics mid-construction.** If cloning value k panics, the k-1 written are dropped and the memory freed (a guard); a wrong guard is a double drop. `Value::clone` only bumps counts, which abort rather than unwind, but the code must not rely on that silently. | locally |
| 8 | **Threads.** The type is neither `Send` nor `Sync`. | by the compiler: `NonNull` and the `Rc`s inside make it so, as long as nobody writes `unsafe impl Send`. `Value` holds `Rc`s today, so values cannot cross the checker's worker threads (`driver.rs:377`, `parallel.rs:879`), and that stays true. |
| 9 | **Drop check and variance.** A `PhantomData` of the node, so the compiler knows the pointer owns values. | locally |
| 10 | **32-bit.** The browser build has 4-byte pointers; the layout is computed, not assumed. | locally; the size assertions are already 64-bit only (`value.rs:1080`) |

Seven of the ten are local to one module. Number 6 is not, and number 4 is
a reimplementation of the standard library's most carefully reviewed type.

### 1.2 Could a bug corrupt kernel results silently?

Yes, and that is the reason to say no. The usual comfort about memory bugs
is that they crash. Here they often wouldn't:

- A length or offset one too large reads the next 56 bytes. In a heap full
  of value arrays those bytes are usually **another valid value**: a
  different variable. Nothing crashes; the kernel compares the wrong thing.
- A count one too low frees a node still in use. The allocator hands the
  same size of block to the next environment extension, so the stale
  pointer now sees **another environment's valid values**.

Either gives a conversion check the wrong variable, which can accept a
false proof or refuse a true one. And undefined behaviour need not show up
in a test: it can depend on the optimiser and the allocator.

The safe index arithmetic has the same failure in kind (block 3 read
instead of block 4 is a valid, wrong value), but there the mistake is
deterministic, the same on every run and machine, and a test against a
plain list finds it. That is the difference: in safe code the model test is
a complete check of the lookups; with unsafe code it isn't.

### 1.3 What would pin it, if it were allowed

- **Miri** over the module's tests (both borrow models). The repo pins
  stable 1.99.0 (`rust-toolchain.toml`) and has no nightly or Miri in the
  dev shell **[read]**, so this needs a second toolchain in the flake and a
  task, and someone to keep running it.
- **The property test against a `Vec<Value>` model** (the note's stage 2
  test 1), which is needed anyway.
- **A count test**: values that each hold a probe `Rc`; after building and
  dropping thousands of shared environments in random order, every probe's
  count is back to 1 (catches leaks and missed increments; a double drop is
  already undefined, so only Miri or the address sanitiser sees it surely).
- **The shadow mode** (the note's test 2) over the soundness set.
- **The existing fuzzers and the reference differential**: they check
  results, so they see a wrong value only when it changes an answer.

That is a standing cost (a nightly toolchain, a Miri task, a second review
whenever the module changes) to save, against the safe node, one copy of at
most 1.7 kB per extension.

## 2. The safe alternatives

At depth 400 there are 7.54 M extensions, 1.94 M of them of environments 32
or longer (the note's §1.2).

### 2.1 The same node, built safely (recommended)

```rust
struct Node<T: ?Sized> { spine: Option<Rc<[Values]>>, tail: T }
pub struct Env(Rc<Node<[Value]>>);          // 16 bytes

fn node<const N: usize>(spine: Option<Rc<[Values]>>, old: &[Value], last: Value)
    -> Rc<Node<[Value]>>
{
    let mut last = Some(last);
    let tail: [Value; N] = std::array::from_fn(|i| {
        if i + 1 == N { last.take().unwrap() } else { old[i].clone() }
    });
    Rc::new(Node { spine, tail })           // coerces to the unsized node
}
// extend: match tail.len() + 1 { 1 => node::<1>(..), …, 31 => node::<31>(..) }
```

- **Layout: identical to the unsafe design's.** One allocation per
  extension, a fat pointer carrying the tail's length, a tail lookup one
  load, as today. `size_of::<Env>() == 16` **[measured]**: the probe is
  `/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/SW-7117/node.rs`,
  compiled with `nix develop -c rustc --edition 2024 -O` under
  `#![forbid(unsafe_code)]`; its 20 lines of `Env` are the sketch above plus
  `level`, and it checks all 300 lengths and block sharing. (Its toy `Value`
  is 48 bytes; the real one keeps its 56 because `Env` stays 16.)
- **Cost over the unsafe version:** the array is built on the stack and
  moved into the allocation: one copy of at most 31 × 56 = 1,736 bytes, on
  average about 870 for a long extension and under 224 for the 73% that are
  of length 0 to 3. At roughly 20 ns for the long ones that is about 0.04 s
  at depth 400, 0.2% **[estimated]**; the optimiser may remove it. Plus 32
  small copies of `node` in the binary.
- **Panics, counts, aliasing, threads:** the compiler's. `array::from_fn`
  drops what it built if the closure panics.
- **The bounded drop stays safe too.** `impl Drop for Env`: when the count
  is 1, `Rc::get_mut` gives `&mut Node<[Value]>`; take the spine, swap each
  tail value for a placeholder onto the work list, as `Shared::free_nested`
  does with `Value::Refl` (`value.rs:128-135`). `take_values` becomes the
  same swap.
- **32-bit:** nothing to do.

### 2.2 The note's fallback: two allocations

`Env(Rc<Node>)` with `tail: Values`: 8 bytes, safe. Each extension makes two
allocations and frees two later; each variable lookup follows one more
pointer (node, then tail, then value). At about 20 to 40 ns for the extra
allocate-and-free pair, 7.54 M extensions cost 0.15 to 0.3 s at depth 400
(about 1%) **[estimated]**. The larger risk is ordinary code, where nearly
every extension is short and allocation is most of its cost, and where the
extra load is on the evaluator's hottest operation: 1 to 3% on tools/fmt or
an AoC day would not surprise me **[estimated]**. Dominated by 2.1.

### 2.3 Let `Value` grow to 64 bytes

`Env { spine: Option<Rc<..>>, tail: Rc<[Value]> }` is 24 bytes or more;
safe, one allocation, lookups as today. What grows with `Value`
**[read]**:

- `Frame::AppFun(Value, Icit)` and `AppTo(Value, Icit)` go from 64 to 72
  bytes and break `assert!(size_of::<Frame>() <= 64)` (`value.rs:1843`),
  whose comment records that frames of 104 bytes instead of 64 cost the
  text benchmarks 10%. They would need boxing, an allocation per
  application frame.
- `Elim::App(Value, Icit)` (`value.rs:551`), the element of every stuck
  computation's spine: 64 to 72.
- Every `Rc<[Value]>`: constructor fields, environments, type arguments;
  14% more memory each. `Vec<Value>` is written 505 times across `crates/`
  (53 in `value.rs`, 29 in the kernel's `check.rs`) and fixed value arrays
  42 times **[measured, `grep -rn`]**.

No measurement of 64-byte values exists; I'd guess 1 to 3% on ordinary
checks from memory traffic, plus the frame problem **[estimated]**. Since
2.1 keeps 16 bytes safely, the question is moot. So is the one way to make
room without growing (shrinking `Name`, an `Rc<str>` of 16 bytes in `Pi`
and `Lam`, to one word), which is a far larger change.

**Is 56 worth keeping?** Yes, on what the code records, but cheaply: it
costs nothing here.

### 2.4 A slab or arena index

`Env` as an index into a per-thread arena of blocks. Safe, and 8 bytes.
But environments are freed by reference count today; an arena needs its
own counts or a collector, a thread-local lookup on every variable read,
and a new meaning for `ptr_eq` and `address()`, which `same_closure_layer`
and the shape cache rely on. That is a redesign of the evaluator's memory
management for no gain over 2.1. Rejected.

### 2.5 What the persistent-vector crates do

- **rpds** `Vector` [S3]: a 32-way trie (`DEFAULT_BITS: u8 = 5`), no tail,
  no unsafe in the file. Nodes are `Branch(Vec<SharedPointer<Node>>)` and
  `Leaf(Vec<SharedPointer<T>>)`: every element sits in its own counted
  allocation, a push copies the path from the root, and the vector is
  three fields (root, bits, length), 24 bytes. Here that means a 64-byte
  `Value`, three or more allocations per extension, and a lookup through
  two levels and an element pointer. It is safe because it pays with
  allocations for what the note wants to avoid.
- **im** `Vector` [S4]: an RRB tree with head and tail chunks of 64. Its
  chunks come from `sized-chunks`, which uses unsafe internally and had
  RUSTSEC-2020-0041, "Multiple soundness issues in Chunk and InlineArray",
  including clones that were not panic-safe [S5]: the very class of bug in
  §1.1's row 7, in a widely used crate.
- **triomphe** [S6] has the constructor the note wants
  (`Arc::from_header_and_iter` for a header plus slice), but only for its
  atomic `Arc`: atomic counts on every environment clone in a
  single-threaded evaluator. **slice-dst** [S7] allocates the node as a
  `Box` and leaves moving it into another pointer to `Box`, which for `Rc`
  is the two-allocation route of §1.1.

None beats 2.1, and each adds a dependency to the trusted evaluator. The
note's own design (flat spine of full blocks plus a tail) is right for
"grow at one end, hundreds to low thousands long".

### 2.6 Summary

| option | unsafe | allocations per extension | `Value` | extra cost at depth 400 | verdict |
|---|---|---|---|---|---|
| hand-written counted pointer | 80-120 lines | 1 | 56 | none | no |
| **safe node by coercion (2.1)** | **none** | **1** | **56** | **about 0.2% [est.]** | **yes** |
| two allocations (2.2) | none | 2 | 56 | about 1%, more on ordinary code [est.] | only if 2.1 fails to measure well |
| `Value` 64 (2.3) | none | 1 | 64 | frames need boxing; 1-3% [est.] | no |
| arena (2.4) | none | 0-1 | 56 | redesign | no |
| rpds-style trie (2.5) | none | 3+ | 64 | large | no |

## 3. The estimates

### 3.1 Depth 400: 29.7 s to about 19 s

- **The copy count is right in kind.** 720 M values today to about 40 M is
  arithmetic on the measured buckets; nothing in it depends on the node's
  construction.
- **The 37% is not reconstructible from the log.** The SW-7101 entry gives
  about 1,000 samples in `extend` (clones and drops included) of about
  6,800, on the binary before SW-7101; the note's own caller table sums to
  565. SW-7101 took the run from 44.9 to 29.7 s, so those 1,000 samples are
  now about 22% of the run, not 37% **[derived: 1000 / (6800 × 29.7/44.9)]**.
  The note may count frees attributed elsewhere; it doesn't say.
- **A second route gives more.** Fit time = a × steps + b × values copied
  to depth 100 (1.30 s, 8.15 M steps, about 12.7 M copies from its buckets)
  and depth 400 (29.65 s, 129.4 M, 720 M): a = 0.133 µs per step, b = 17 ns
  per value copied, so copying-shaped cost at depth 400 is about 12.5 s
  (42%) **[derived]**. That lumps in everything that grows with depth:
  the checker's `Slots` rebuild (stage 3's 6%), `Term::mentions`, and cache
  misses in a 1.34 GB heap. The fit overshoots depth 200 (it predicts about
  6 s against 5.06 measured), so cost per copy is not constant; treat it as
  an upper bound.
- **So:** stage 2 alone removes between 22% × 0.95 (to 23.5 s) and about
  35% (to 19.3 s). **About 21 s, range 19 to 23.5 s [estimated].** The 19 s
  on the ticket is the note's figure for stages 2 and 3 together; credible
  for both, hopeful for stage 2 alone. The safe node changes none of this.
- **The risk the note names is the real one:** ordinary code, where 73% of
  extensions are of length 0 to 3. With 2.1 a short extension is what it is
  today plus a 16-byte spine field and one compare on lookup
  (`ix < tail.len()` first, so a tail hit reads nothing new). Stage 2's
  measurement on a tools/fmt namespace and an AoC day decides it.

### 3.2 Deriving (SW-7300)

Run for this review: the SW-7299 log entry's probe at N = 400, on a copy of
main's release binary (built 19 Dec 08:31, after SW-7299),
`STITCHWORT_ENV_METRICS=1 STITCHWORT_JOBS=2 nice -n 15 sw check --no-cache
--timings=5`, one run **[measured]**: 15.1 s user, 85.08 M steps, kernel
8.27 s, 468 MB.

| length extended | extensions | share | nothing else held it |
|---|---|---|---|
| 0-3 | 1,414 K | 33.2% | 2% at length 0, 57-72% at 1-3 |
| 4-31 | 839 K | 19.7% | 22-85% |
| 32-63 | 117 K | 2.8% | 66% |
| 64-127 | 234 K | 5.5% | 66% |
| 128-255 | 469 K | 11.0% | 66% |
| 256-511 | 1,181 K | 27.8% | 71% |
| all | 4,254 K | | 57.5% |

- **Values copied: 564,865,052**, 133 per extension, 6.6 per kernel step
  (depth 400 has 5.6). Nearly half the extensions (47%) are of
  environments 32 or longer, and they carry almost all the copies.
- **The same fix helps.** Chunked: 2.0 M long extensions × 15.5 plus about
  8.5 M for the short ones is about 40 M values, 93% fewer **[derived]**.
- **Time.** SW-7299's sample has the copy (`from_iter`) at 17% of the busy
  thread, about 2.5 s, which is only 4.5 ns per value: these environments
  are mostly unshared and freed at once, so they are warm in cache. Removing
  93% of it saves about 2.4 s, and the matching frees perhaps 0.5 to 1.5 s
  more: **14.9 s to about 11 to 12.5 s [estimated]**. Not the 8 s target on
  its own.
- **A cheaper local fix may exist, worth a look in SW-7300's profile.**
  Exactly 3,663 extensions at each length from 26 to 31, and a flat 66%
  unshared from there up, is a few thousand environments each grown one
  value at a time to 400 or more, the intermediates thrown away: n²/2
  copies for something that could be built once. Whatever applies those
  (a many-armed `NumCase`, a 400-fold application) could build its
  environment in one go. Chunking makes it n × 15.5 regardless.
- **Also for SW-7300:** `eval_ends` (`value.rs:2549`) still copies the whole
  environment three times per `J` through `as_slice`, and SW-7299 made each
  derived `at` reader a `J` cast. Those copies are `Env::from(&[..])`, not
  `extend`, so they are in neither the counters nor the 17%.

## 4. For stage 2's brief

Not decisions; things this review found that the lane should be told.

- Build the node as in 2.1; `crates/core` stays without `allow(unsafe_code)`
  outside `env_flag.rs`. Correct the note's §2(b) and §6, which describe the
  `Rc::from_raw` construction.
- `var(ix)` tests `ix < tail.len()` first. Consider letting the tail hold 1
  to 32 values (make the full block at the *next* extension), so the
  innermost variable is never behind the spine just after a boundary.
- `eval_ends`: the stage 1 review asked which of "copy" or "share" stage 2
  wants. With chunks there is a third: a fresh node with the same spine and
  a copied tail. It is not `ptr_eq` to the caller's, so step counts stay
  identical, and it costs at most 31 copies instead of three whole
  environments. Take that; sharing outright is a separate, measured change.
- The model test, the shadow mode and the boundary lengths are needed
  exactly as the note says: the index arithmetic is the remaining risk, and
  those tests check it completely because the code is deterministic.
- Add the count test of §1.3 anyway: it also pins the bounded drop.

## 5. The question for Matt

**D____: build the chunked environment without unsafe code? [rec: yes]**

- **The problem.** Checking a proof under hundreds of binders copies the
  whole list of variables in scope each time it adds one: 720 million
  copies on the depth-400 probe, 565 million on a 400-constructor type's
  derived declarations. The fix (stage 2) stores the list as shared blocks
  of 32 plus a short tail. The design asked for about 20 lines of unsafe
  code in the trusted evaluator to keep that in one allocation, and the
  ticket waited for your say on that.
- **The change.** Use a safe construction of the very same layout instead,
  which this review found and compiled, and drop the request. The unsafe
  version in the design note is in fact invalid as written, and a valid one
  is a hand-written reference-counted pointer of about a hundred lines,
  where a mistake could make the kernel read the wrong variable without
  crashing.
- **What it should do.** Depth 400 from 29.7 s to about 21 s with stage 2
  (19 to 23.5 s), about 19 s with stage 3 as well; deriving on 400
  constructors from 14.9 s to about 11 to 12.5 s (all estimated). The safe
  construction costs about 0.2% against the unsafe one (estimated). No
  results, hashes, messages or step counts change.
- **What trust it asks of you.** No unsafe code, no new dependency. What is
  left is what any change to variable lookup asks: the block-and-offset
  arithmetic is about ten lines in one module, tested against a plain list
  at every boundary length, run once in a shadow mode that checks every
  lookup over the soundness set, and reviewed by Fable before it merges.
  If the measurements show ordinary checks slower beyond noise, it comes
  back to you as the note already says.

If you would rather have the unsafe version considered anyway, the answer
to "is it sound?" is: it can be made so, but it needs Miri on a nightly
toolchain the repo doesn't have, and it buys nothing measurable.

## Sources

- [S1] Rust standard library, `std::rc::Rc`: `from_raw` ("Creating a
  `Rc<T>` from a pointer other than one returned from `Rc<U>::into_raw` …
  is undefined behavior"), `impl From<Box<T>> for Rc<T>` with `T: ?Sized`
  ("Move a boxed object to a new, reference counted, allocation"),
  `CoerceUnsized<Rc<U>> for Rc<T>`.
  https://doc.rust-lang.org/std/rc/struct.Rc.html (read 19 Dec 2026)
- [S2] The Rustonomicon, "Exotically Sized Types": "Currently the only
  properly supported way to create a custom DST is by making your type
  generic and performing an unsizing coercion."
  https://doc.rust-lang.org/nomicon/exotic-sizes.html
- [S3] rpds, `src/vector/mod.rs` on `main`.
  https://github.com/orium/rpds/blob/main/src/vector/mod.rs
- [S4] im, `im::vector` module documentation ("an RRB vector with smart
  head/tail chunking", branching factor 64).
  https://docs.rs/im/latest/im/vector/index.html
- [S5] RUSTSEC-2020-0041, sized-chunks.
  https://rustsec.org/advisories/RUSTSEC-2020-0041.html
- [S6] triomphe, `Arc` ("An atomically reference counted shared pointer";
  `from_header_and_iter`).
  https://docs.rs/triomphe/latest/triomphe/struct.Arc.html
- [S7] slice-dst 1.6.0 crate documentation.
  https://docs.rs/slice-dst/latest/slice_dst/

Not verified: that im's `Vector` still depends on `sized-chunks` in its
current release (from memory, not checked against its `Cargo.toml`); every
figure marked estimated; and the safe node's cost in the real evaluator,
which only stage 2's measurement can show.

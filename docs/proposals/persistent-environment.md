# A persistent evaluator environment: extending a closure without copying it

SW-7112, 16 Dec 2026, Opus, paper lane. Code read at `f9fe01a4d`; the
release binary of that commit run on the SW-7097 probes (one run each,
`nice -n 19`, `STITCHWORT_JOBS=2`); the SW-7097 `sample` profile re-read.
Nothing built. Status: proposed. Follows the SW-7101 entry of
[../performance/log.md](../performance/log.md) and §2.4 of
[cheaper-values.md](cheaper-values.md), whose step 0 counters this note
finally reads.

Labels: **[measured]** run or counted for this note, with the command;
**[profile]** from the SW-7097 `sample` of depth 400 (taken before SW-7101,
see §1.3); **[read]** seen in the code, with the place; **[derived]**
arithmetic on those, shown; **[estimated]** a guess at an effect, with the
reasoning.

## 0. Summary

- **The problem.** When the kernel checks a proof deep inside many binders
  (400 nested `let`s and hypotheses in the `if`-chain probe), every time it
  opens a function type or a lambda it copies the whole list of variables in
  scope to add one more. So each step costs more the deeper the proof is:
  0.16 µs per step at depth 100, 0.229 µs at depth 400 (after SW-7101). At
  depth 400 the copying, with the reference-count traffic and frees it
  brings, is about 37% of the busy samples, and rebuilding the checker's
  shared copy after each new binder about 6% more.
- **The change.** Give closure environments their own type, separate from
  constructor fields, and make it a *chunked* persistent sequence: full
  blocks of 32 values that are never copied again, shared by every
  environment built on them, plus a short tail of at most 31 values that is
  copied on each extension. Extending costs at most 31 value copies, whatever
  the depth; looking a variable up stays constant time (one extra load for a
  variable outside the tail). Then let the checker's context use the same
  type, so it never rebuilds a shared copy.
- **What it should do.** About 95% fewer values copied at depth 400 (720M
  to about 40M) **[derived, §4]**, so depth 400 from 29.7 s to about 19 s and
  0.229 µs/step to about 0.15, roughly flat with depth 100 **[estimated]**.
  Results, kernel terms, hashes and step counts are unchanged by
  construction; nothing user-visible changes. No decision from Matt is
  needed (D3447): it is an internal optimisation with identical results.
- **Trust.** The evaluator is trusted code, and a lookup off by one is a
  soundness bug. The design keeps all index arithmetic in one small module,
  behind four operations, tested against a flat `Vec` model and, once, with
  a shadow flat copy checked on every lookup over the soundness set. Fable
  reviews stage 2.

## 1. The problem

### 1.1 In everyday words

The kernel's evaluator keeps, for every function value it makes, the values
of all the variables that function can see. Today that list is one flat
array. Adding the function's argument when it is applied means making a new
array one longer and copying the old one into it. Inside a proof that sits
under 400 binders, that is 400 values copied (and later freed) for every
function type opened, every lambda compared, every argument's type
instantiated. Stepping through a chain of k binders copies about k²/2
values. That is why time per step still grows with depth after SW-7098 made
the step *count* quadratic rather than cubic and SW-7101 removed the
free-variable walks.

### 1.2 The measurements

Release `check --no-cache --timings=all`, user CPU over the run divided by
`Probe.f (equations)` steps (from the SW-7101 entry, **[measured]** there):

| depth | steps | user CPU | µs/step |
|---|---|---|---|
| 100 | 8.15M | 1.30 s | 0.160 |
| 200 | 32.4M | 5.06 s | 0.156 |
| 400 | 129.4M | 29.65 s | 0.229 |

The environment counters (`STITCHWORT_ENV_METRICS=1`, added by SW-4613's
step 0; `$S/sw check --no-cache --timings=5 d400.sw`, where `$S/sw` is a
copy of the release binary at `f9fe01a4d`) **[measured]**:

| extensions of length | depth 100 | depth 400 | of these, nothing else held the environment (d400) |
|---|---|---|---|
| 0-3 | 398K (73%) | 5.51M (73%) | 0-99.6% (length 1 almost all unshared) |
| 4-31 | 39K | 81K | 51-63% |
| 32-63 | 23K | 71K | 49% |
| 64-127 | 51K | 158K | 40% |
| 128-255 | 35K | 377K | 26% |
| 256-511 | - | 815K | 13% |
| 512+ | - | 523K | 28% |
| all | 546K | 7.54M | 30% |

Depth 400 under the counters: 34.0 s user, maximum resident set 1.34 GB.
The total of values copied isn't printed (`COPIED` is kept but not
reported); from the buckets, taking each bucket's middle and 600 for
"512+", it is about **720M values** at depth 400 **[derived]**, about 370
per long (≥ 32) extension, against 7.5M extensions and 129M steps. Each copy
is a 56-byte `Value` clone (a reference-count increment on what it points
to, usually a cache miss at this size) and, later, the matching drop.

### 1.3 Who extends long environments

From the SW-7097 profile of depth 400 (`sample`, taken on the pre-SW-7101
binary; SW-7101 changed no extension, so the split among callers holds),
samples under `value::enter`, by caller **[profile]**:

| caller | samples |
|---|---|
| `check::check_app` (codomain instantiated with the argument; `Closure::apply` inlined) | 281 |
| `Closure::apply` from conversion (both closures applied to a fresh variable) | 160 |
| `check::result_type` | 86 |
| `check::body_type` | 34 |
| `value::apply_step` (the machine applying a lambda) | 4 |

So the long extensions are almost all the **checker** applying a closure
whose environment is its own context (length k, shared through `Slots`'
copy since SW-7101): many different `Pi` and lambda closures made over the
same context, each applied once. The environment being extended is shared
(70-87% at lengths ≥ 64), and it is extended again and again by siblings.
The machine's own tail-call extensions (`let` chains, `enter` in
`apply_step`) are short.

### 1.4 The code

- `Values(Rc<[Value]>)` (`value.rs:882`) is both a closure's environment
  (`Closure.env`, `value.rs:864`; `type Env = Values`, `value.rs:1645`) and
  a constructor's fields (`Value::Ctor`).
- `extend` (`value.rs:2202`) collects `env + [value]` into a new
  `Rc<[Value]>`: O(len) clones and one allocation. Callers: `enter`
  (`Closure::apply`, `apply_step`), the `let` paths (`value.rs:2607, 2610,
  2910`).
- Variables are looked up as `env[env.len() - 1 - ix]` (`value.rs:2246,
  2471, 2504, 3523, 7501, 7547`), and by level as `env[level]` or
  `&env[..level]` in the case-tree typing code (`value.rs:3723-3822`).
- `Control::Tree` takes `env.to_vec()` (`value.rs:2625`), and `enter_run`
  (`value.rs:1359`) `closure.env.to_vec()`: both O(len) too, not in this
  profile's top rows.
- `same_closure_layer` (`value.rs:9082`) has a fast path on
  `Rc::ptr_eq` of two environments, and reads free variables by index.
- The checker's `Slots` (`check.rs:38`) is a `Vec<Value>` plus a shared copy
  made on the first evaluation after a change; `set` overwrites a slot (a
  case branch's matched variable becomes the constructor value).
- `Closure { .. }` is built in 12 places in `crates/core` and 6 in
  `crates/elab` (`grep -rn "Closure {"`; the `rt` and `native` matches are
  the runtime's own `Closure` type), and `Values::from`/`Values(` appears
  about 110 times across `core` and `elab`, most of them constructor fields.
  About 90 lines read a closure's environment (`closure.env`, `c.env`, its
  `len`/`iter`/`to_vec`), most in `elab/src/lift.rs`, `check.rs` and
  `matching.rs`.
- `Value` is 56 bytes **[measured, the counters' printout]**. `Value::Pi`
  holds a `Name` (16), a `Shared` (8), a `Closure` (24: `Values` 16, body 8)
  and two one-byte tags, so **any environment type over 16 bytes makes every
  `Value` 64 bytes**. That is a hard design constraint below.

## 2. Options

Costs are for an environment of n values, extended by one. "Copies" means
`Value` clones (with their later drops).

### (a) An append-only shared buffer with a length

How: `Env { buf: Rc<Buf>, len }`, `Buf` a fixed-capacity array plus a
filled count in a cell; a view sees `buf[..len]`. Extending writes in place
when `len == filled` and there is room, else copies into a new buffer. This
is cheaper-values.md §2.4.

- Lookup O(1), as today. Extend O(1) when this view is at the buffer's top,
  O(n) otherwise.
- Memory: values past a view's length stay alive while any view of the
  buffer does.
- Changes: `Closure.env`'s type; slices still work (`Deref` to
  `buf[..len]`), so few call sites change.
- Trust: `UnsafeCell` + `MaybeUninit`; the invariant "nothing below a view's
  `len` ever changes, the buffer never moves" carries soundness.
- **Verdict: doesn't fit the measured pattern.** §1.3: the long extensions
  are siblings, many closures over one shared context each applied once. The
  first sibling takes the top; every other one copies all n, as today. The
  counters' "unshared" share (13-28% at ≥ 256) is roughly the best case for
  in-place hits. Not recommended alone; kept as a possible stage 4 inside
  the tail of (b), where it is bounded anyway.

### (b) Chunked: full shared blocks plus a short tail (recommended)

How: the first `32·m` values live in m full blocks of exactly 32, each an
ordinary `Values` (so its drop is the existing bounded drop), listed in a
spine `Rc<[Values]>`; the remaining `t < 32` values are the tail. Blocks are
never changed or copied once full. A persistent vector with a tail, as in
Clojure's, but with a flat spine instead of a trie: at the depths that occur
(hundreds to low thousands) the spine is tens of pointers.

- **Lookup** by level l (index ix is level `len - 1 - ix`): `l >= 32·m`
  → `tail[l - 32·m]`; else `spine[l >> 5][l & 31]`. O(1): one load more than
  today for a variable outside the tail, the same for one inside it.
- **Extend**: t < 31 → copy the tail plus the new value (≤ 31 copies), share
  the spine (one count increment). t = 31 → the tail plus the value becomes
  a full block; the new spine is the old one plus it (copies m pointers, not
  values); the new tail is empty. Worst case per extension: 31 value copies
  or m pointer copies, whoever shares the environment.
- **Prefix** (the first l values, for the checker's `truncate` and for
  `&env[..level]` uses): share the first `l >> 5` blocks (copy that many
  pointers), copy at most 31 values into the tail.
- **Replace** one level (for the checker's `set`): copy the tail, or copy
  one block and the spine.
- **Iterate / `to_vec`**: walk the blocks then the tail; O(n), as today.
- **Memory**: no value is held that the environment can't see. Blocks are
  shared between every environment built on them, so peak memory should fall
  where today each sibling holds its own n-value copy **[estimated]**.
- **Layout under the 16-byte limit: a safe node** (corrected 19 Dec 2026,
  SW-7117; as built in `crates/core/src/value/closure_env.rs`). The node is
  generic in its last field, `Node<T: ?Sized> { spine: Option<Rc<[Block]>>,
  tail: T }`, with `Block = Rc<[Value; 32]>`. It is built sized, as
  `Rc::new(Node { spine, tail: [Value; N] })`, and coerced to
  `Rc<Node<[Value]>>`, which is what `Env` holds: a 16-byte fat pointer (the
  tail's length in it), one allocation per extension as before, a tail
  lookup one load as before. The tail's length is a run-time number, so a
  33-arm `match` (written by a macro) picks the `N`. The module is
  `#![forbid(unsafe_code)]`.

  This note first proposed about 20 lines of unsafe code here: allocate the
  node by hand and wrap it with `Rc::from_raw`. That is undefined behaviour
  (`Rc::from_raw` takes only a pointer that `Rc::into_raw` returned), and
  the valid unsafe version is a hand-written counted pointer of about 100
  lines; see [the review](../reviews/SW-7117-env-unsafe-review.md). The
  safe node costs one move of the tail (at most 1.8 kB) from the stack into
  the allocation.
- **As built, the tail holds 1 to 32 values** (none only in the empty
  environment), not 0 to 31: a full tail becomes a block at the *next*
  extension, so the innermost variable is always in the tail and `var(ix)`
  tests `ix < tail.len()` first. An environment of n > 0 values stands on
  `(n - 1) / 32` blocks. An extension copies the tail (1 to 32 values);
  one that finds the tail full also copies it into a new block (32 values)
  and copies the spine's m pointers.
- Changes: a new type and module (`env.rs` is taken by the global
  environment; `closure_env.rs`, say), `Closure.env: Env`, `Control::Eval`
  and the frames' environments, and every reader that slices it (`&env[..l]`
  becomes `env.prefix(l)` or an iterator; `env[env.len()-1-ix]` becomes
  `env.var(ix)`). Constructor fields stay `Values`.
- Trust: the index arithmetic is two lines, in one place, with no unsafe;
  `ptr_eq` must mean "same node" (same spine, same tail allocation), which
  implies equal contents because nothing reachable from a node ever changes.

### (c) A cons list with an index cache

How: `Rc<(Value, Env)>`, as smalltt; extend O(1); lookup walks ix links,
with skip pointers to make it O(log n) or O(n/32).

- Lookup is the problem: the probes' proofs mention the definition's
  parameter and the chain's early hypotheses from 400 binders down, on every
  step that reads them. Skip pointers that fix this are (b) in disguise.
- Drop of a long list must be iterative (the existing `drop_nested` could do
  it, at a cost on every free).
- Every slice use becomes a walk. **Not recommended.**

### (b′) A skew-binary random-access list, or an RRB vector

O(1) cons and O(log n) lookup (skew-binary), or O(log₃₂ n) everything
(RRB). Both persistent and safe. Lookup is a tree descent of several
dependent loads on the evaluator's hottest operation (every `Var`), against
(b)'s one; RRB's concatenation and slicing are unused here. **Not
recommended**; (b) is the same idea specialised to "grow at one end".

### (d) Split `Values` into an environment type and a fields type, first

Not an option on its own but a precondition for (a) and (b): constructor
fields are built once, read by position and never extended, so they keep
the flat `Rc<[Value]>`. Introducing `Env` as a newtype over today's
representation, with only the operations the evaluator needs (`var(ix)`,
`level(l)`, `len`, `extend`, `prefix`, `iter`, `to_vec`, `from`), turns the
~90 readers and 18 builders into calls of that API without changing any
behaviour. After that the representation can change behind it with no call
site touched. **Recommended as stage 1.**

### (e) Keep it flat, avoid the copy at `enter` in the common case

What a "common case" could be: the closure applied is the only holder of
its environment (`Rc::get_mut`, grow in place with spare capacity), or the
body doesn't mention its argument. The first is (a) restricted to unshared
environments: 13-28% of the long extensions **[measured]**, so it removes
at most a quarter of the cost. The second can't skip the slot (indices
would shift). **Not recommended**: the measured pattern is sharing.

## 3. Recommendation

(d) then (b), then the checker's context on the same type; (a) inside the
tail only if a measurement after stage 3 shows the tail copy still large.

## 4. Payoff

**Values copied** at depth 400 **[derived]**: today about 720M (§1.2). With
(b), an extension copies its tail, `len mod 32` values, about 15.5 on
average for the 1.94M extensions of length ≥ 32, and as today for the 5.6M
shorter ones (about 7M in all); block boundaries add about 1.94M/32 × 13
spine pointers (under 1M count increments). Total about 30M + 7M + 1M ≈
**40M values, about 5.5% of today's**.

**Time** at depth 400 **[estimated]**: the 37% under `extend` is copying,
the clones' count increments and the later drops, all proportional to
values copied, plus one allocation per extension, which stays. Taking 85-90%
of the 37% as proportional to values copied, (b) removes about 31-33 points;
stage 3 removes most of `Slots`' 6% (a bind becomes an extension, so the
shared copy is never rebuilt). Lookup's extra load for variables outside
the tail adds well under 1 point (about one `Var` per few steps, at about
1 ns each on 129M steps). So about 36-38% less CPU: **29.7 s to about
18.5-19 s, 0.229 to about 0.145 µs/step**. Depth 100's long extensions are a
much smaller share (its extensions are ≤ 255 long and 8% of the count) so it
gains a few percent, to about 0.15 µs/step: **roughly flat across depth**,
the goal. Ordinary programs (tools/fmt, AoC) have short environments
(73% of extensions are of length 0-3 even here); for them (b) should be
neutral within noise, which stage 2 must show, since a regression there
outweighs a win on deep proofs.

What this does not fix: `Term::mentions` on each checked `let` body (about
5%, the SW-7101 finding), and the case tree's `env.to_vec()` (O(n) per
`case` entered under a long environment; not in this profile, but the same
quadratic shape, and with (b) the tree's environment can become an `Env`
extended field by field: a follow-up).

## 5. Staged plan

Each stage ships on its own, and each is checked the same way:

- **Steps identical, declaration by declaration**: `--timings=all` on d100,
  d200 and d400 and on one tools/fmt namespace, before and after; any
  difference is a bug.
- **Hashes unchanged**: the `hash_stability` snapshots (verifier).
- **The soundness set**: all of `examples::soundness`, in the lane and again
  in review (kernel-adjacent change).
- **The reference evaluator agrees**: the `reference`-feature differential
  tests (`crates/driver/tests/proofs/differential.rs`, `crates/core/tests/it/`).
  `reference.rs` keeps its own flat `&[Value]` environment and reads a
  closure's through `to_vec`, so it stays an independent check of the
  machine's lookups.
- **Stack safety**: the `freeing_a_deep_*` tests.

**Stage 1 (Sonnet, about 45 min): the `Env` type, today's representation.**
`pub struct Env(Values)` with the API of (d), `Closure.env: Env`, every
builder and reader moved to it, the evaluator's `Control`/`Frame` envs
switched. No behaviour change at all; `size_of::<Value>()` stays 56 (add a
`const` assertion now, so stage 2 can't break it silently). Review: Opus.

**Stage 2 (Opus, about 1.5 h): chunked representation behind the API.**
The node layout of (b), the four operations, `ptr_eq`, `Debug`, the drop
(spine and tail through the existing bounded `Values` drop; a node's drop
must not recurse unboundedly through spines either), and the counters
extended to report values copied. Tests:

1. A property test against a `Vec<Value>` model: random sequences of
   `extend`, `prefix`, `replace`, `from(vec)`, `var`, `level`, `iter`, `len`,
   `ptr_eq` from many shared starting points, lengths 0-300, with every
   boundary (31, 32, 33, 63, 64, 65, 1023, 1024, 1025) forced. Values are
   `Value::var(i)` so each slot is distinguishable.
2. A shadow mode behind a cargo feature (`env-shadow`): each `Env` also
   carries a flat `Rc<[Value]>`, and every `var`/`level`/`prefix` asserts the
   chunked answer is the same value (pointer-equal or the same variable).
   Run once in the lane over the soundness set and d100, not in CI.
3. A unit test that extending a 400-value environment copies at most 31
   values (`values_copied`), and that siblings share blocks (`Rc::ptr_eq`
   on the spine).
4. Measured: d100/d200/d400 user CPU and maximum resident set, and one
   tools/fmt namespace and one AoC day (named namespaces, `--no-project-cache`,
   instructions retired, 5 runs), as cheaper-values.md §3 says. A win is
   d400 faster and the ordinary namespaces within noise.

Fable review before merge (see §6).

As built (SW-7117, 19 Dec 2026): tests 1 and 3 are the unit tests of
`crates/core/src/value/closure_env.rs` (the bound is 32 values, the tail's
1 to 32; there is no `replace`, which stage 3 adds); test 2 is the
`env-shadow` feature of `stitchwort-core`, whose flat copy lives in the
node, so `Env` keeps its size; the measurements are in the SW-7117 entry of
[../performance/log.md](../performance/log.md).

**Stage 3 (Sonnet, about 45 min): the checker's context on `Env`.**
`Slots` becomes an `Env` plus nothing: `push` is `extend`, `truncate` is
`prefix`, `set` is `replace`, `shared()` is a clone. Removes the rebuild
after each bind (about 6% at depth 400). Same checks; Opus review.

**Stage 4 (only if measured worthwhile): in-place tail append**, option (a)
inside the tail, or the case tree's environment as an `Env`. Each with its
own measurement first.

## 6. What Fable should review (stage 2)

- That the module has no unsafe code (`#![forbid(unsafe_code)]` at its
  top): the node is the safe one of §2(b), so there is no layout,
  allocation or reference-count code to review, only the 33-arm `match`
  that picks the tail's length.
- The lookup arithmetic: that `var(ix)` and `level(l)` agree with the flat
  `env[len-1-ix]`/`env[l]` for every length, in particular at block
  boundaries; that `prefix(l)` with `l` a positive multiple of 32 has a
  full tail of 32 and `l / 32 - 1` blocks in its spine (the tail holds 1 to
  32 values as built); that out-of-range indices panic rather than read a
  neighbouring block (`var` lets an index past the outermost variable wrap
  to a level beyond every block, which the spine's bounds check refuses).
- `ptr_eq`'s meaning in `same_closure_layer`: equal nodes imply equal
  contents. Nothing reachable from a node is mutated while a second holder
  could see it: the only `get_mut`s are in `take_node`, on a node, spine or
  block whose last holder is freeing it.
- That `eval_ends` evaluates each end in `unshared_copy()` of the
  environment (a fresh node on the same spine), so no end's closures are
  `ptr_eq` to the caller's, as when it copied the whole environment.
- That nothing hashed into a kernel term or a check-cache key reads the
  environment's representation (only its values).
- The drop: bounded for deep nesting through spines and tails.

## 7. Decisions for Matt

None. It is an internal change to how the evaluator stores what it already
stores, with results, messages, hashes and proofs unchanged and step counts
identical (D3447). Two things would bring it back to him: if stage 2's
measurement shows ordinary checks slower beyond noise (a trade between deep
proofs and everyday programs), or if peak memory rises noticeably.

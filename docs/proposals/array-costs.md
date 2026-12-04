# SW-5884: declared runtime costs for Array's natives

Design note (paper lane, 4 Dec 2026). Builds on docs/proposals/cost-bounds.md (D3873, §6.1,
§7, §9 stage 4) and aoc-2026-bounds.md §3.2 and §3.4. Probes ran with main's release
binary; probe files are in this folder (`probe/`).

## Summary

**The problem.** A proved bound on a program that uses an array is far too large today, because
`f.time` charges each array operation what its *list* definition costs. Day 4's scan
(`printableIn`, aoc/src/Aoc/Year2026/Day04/Day04.sw:39-47) runs in O(n²), but the best bound
anyone can prove is O(n³). Measured on a 100-element array [probe `probe/src/Probe/Main.sw`]:

| Call | `f.time` today | What the machine does |
| --- | --- | --- |
| `Array.getOr.time big 0 0` | 3 | O(1) |
| `Array.getOr.time big 50 0` | 53 | O(1) |
| `Array.set.time big 50 7` | 53 | O(1) unshared, O(100) shared |
| `Array.size.time big` | 103 | O(1) |
| `Array.push.time big 7` | 103 | amortised O(1) unshared |
| `Array.replicate.time 100 0` | 102 | O(100) |

**The change.** A small table of *trusted* time functions in std, one per array native the
runtimes replace, which the derivation uses in place of the definition's time; the reference
call counter charges the same table, and a growth audit on the machine checks each entry.
Reads, `size` and builders get their runtime cost outright. The changing operations (`set`,
`push`, `pop`) are the one real question (D3949): they are O(1) only when nothing else holds
the array.

**What it should do.** Day 4's scan provable at O(n²). Every `Array` bound in std and AoC says
what the machine and native code do, up to the audit. Numbers in §5 are estimates.

## 1. How natives get a time today

- **The derivation** (`crates/elab/src/time.rs`). A call is charged by `Walk::callee`
  (time.rs:1958-1990): a proof or constant is free; a *kernel* native
  (`builtins().has_native(id)`) is `Callee::Native` and adds exactly 1 (time.rs:2404-2407);
  anything else is charged its own `.time`, derived on demand or **declared**.
- **Kernel natives are only numbers and floats.** `has_native` is `natives` (`Add`, `Sub`,
  `Mul`, `Leq`, `EqNat`, `DivFuel`) plus the float natives (`crates/core/src/native.rs:48-70`,
  `:204`). The array operations are *runtime* natives: bound by content hash in
  `ARRAY_NATIVES` (`crates/rt/src/natives.rs:906-947`), all or nothing, and invisible to the
  kernel and to `time.rs`. So `Array.getOr.time` is derived from
  `List.getOr array.toList index fallback` (std/Array/Array.sw:64): O(index).
- **Declared times** (SW-5607, time.rs:141-149, `declare_time_of` :964-1027,
  `check_declared` :1037). `@[time "f"]` on a theorem `∀ … => T ≤ g …` makes `g` the time of
  `f`, but only after checking that `T` is the time derived from `f`'s body. A declared time
  is a *proved* upper bound. It cannot express `Array.getOr.time = 1`: that is false of the
  list definition, so no proof exists. The array table needs a new, unproved kind of entry.
  That is D3873's trusted table, and nothing of it is built yet (SW-5566 is in the backlog).
- **The counter** (`crates/core/src/reference.rs:133-230`). `count_calls` counts one call per
  definition applied in full. A kernel native counts 1 and its definition's own calls are
  not counted (`IN_NATIVE`, reference.rs:209). An array operation is counted by its list
  definition, so today the counter and the derivation agree, and both are wrong about the
  runtime.
- **The audit** (`crates/driver/tests/proofs/cost_audit.rs`) runs each pair at sizes 0, 1,
  2, 5 and 20 on the plain reference evaluator. It checks counted = claimed for derived times
  and counted ≤ claimed for declared ones (`declared_times_bound_the_calls_counted`, :970).
  §7's second check, instruction counts on the machine at doubling sizes, is not built.
  `stitchwort_rt::machine::instructions_executed` exists (`crates/rt/src/machine.rs:334`).
- **docs/syntax.md "Time functions"** (:1873) says only number operations are native "until
  the natives get their own costs". That sentence changes with stage 1.

## 2. What the Array entries need

**Where the entries go.** They go in std/Array/Array.sw, as ordinary definitions next to the
operations, each marked with a new attribute. The spelling is mine to settle in the build lane;
`@[time native "Array.getOr"] def Array.getOrTime (array: Array a) (index: Nat) (fallback: a):
Nat := 1` is the shape. The attribute is refused (E-ATTRIBUTE) outside std, and on any
definition that the registry does not bind to a runtime native (`Builtin::ArraySize` …
`ArrayReplicate`, `crates/core/src/registry.rs:100-108`, :485-495). That way user code can't
declare a cheap time for its own function. The same mechanism serves SW-5566's text entries
and SW-5588's `/` and `%`.

**The table.**

| Operation | Declared time | Note |
| --- | --- | --- |
| `size`, `get`, `getOr`, `getLt` | 1 | reads borrow; no copy ever |
| `replicate count x` | `count + 1` | native, O(count) |
| `set`, `push`, `pop` | see D3949 | 1 when unshared, `size + 1` when copied |
| `fromList`, `List.toArray`, `Vec.toArray`, `{ toList = xs }` | `xs.length + 1` at the constructor | see below |
| `array.toList` | `array.size + 1` at the projection | see below |
| `tabulate`, `map`, `mapWithIndex`, `foldLeft`, `any`, `all`, `count`, `withIndex`, `sum`, `modify`, `swap` | derived | their callbacks' costs and O(n) follow from the definitions; `modify` and `swap` from `get` and `set` |

**The constructor and the projection.** The runtime's `FromList` and `ToList` are the record's
constructor and its `toList` field (natives.rs:847-848), and each copies the whole array. The
derivation counts a constructor or a projection as free (time.rs:10-12), so `xs.toArray` and
`a.toList` cost 0 and 1 in the model against O(n) on the machine. This costs little inside
`map` and `foldLeft`, where the list walk is O(n) anyway, but it is a real under-count wherever
a program converts an array inside a loop. The fix is in the derivation, not a table entry: a
constructor of the registry's `Array` costs its list's length plus 1, and so does a `toList`
projection out of an `Array`. The counter does the same. (Probe not run for this case; the
O(n) cost is read from natives.rs, not measured.)

**How `f.time` picks them up.** `Walk::callee` gains one case before the derived one: if a
trusted time is declared for `id`, the result is `Callee::Time(that definition, …)`, the same as
a proved declared time. The counter, meeting a definition that has a trusted time, evaluates
that time function on the call's arguments without counting it, adds the result, and skips the
definition's own calls (the `IN_NATIVE` path), so the two stay equal by construction for the
native itself. The audit then checks the translation of *callers*. That keeps audit 1 an
equality for every function that never changes an array.

**Hashes.** Attributes aren't part of content hashes (docs/syntax.md:785), and the table
consists of new declarations. So the content hashes `ARRAY_NATIVES` binds are unchanged, which
matters: a changed hash would refuse every program that loads `Array` (natives.rs:901-905). The
prelude hash snapshot gains names (about 10) and changes none, as SW-5607's 72 did (commit
d175effb7). No existing theorem mentions an `Array` time (grep of std, aoc/ and games/:
none), so no proof breaks. Callers' time functions change their bodies. The check cache keys on
declaration hashes, so a std change invalidates them [inferred from SW-5727's cache design, not
re-read].

**The audit.** There are three checks; the first two are §7's.

1. *Translation, on the reference evaluator.* Array pairs are added to `cost_audit.rs`
   (getOr/set loops, Day 4's `printableIn`, `tabulate`, a `toArray` in a loop). The check is
   counted = claimed, or counted ≤ claimed once D3949's copy charges are in.
2. *Growth, on the machine.* For each table entry, `instructions_executed` at sizes 2^10 to
   2^16, divided by the declared time, must stay under one fixed ratio across sizes. This is
   the only check of the table itself. `set`, `push` and `pop` are measured unshared.
3. *Copies, on the machine* (new, for D3949). An audited function whose time charges no copy
   runs with `reset_array_copies` and must end with `array_copies().count == 0`
   (`crates/rt/src/prims.rs:861-869`). This is what ties a cheap `set` to reality.

## 3. The design question: what does `set` cost?

### 3.1 What the runtime actually does

`set`, `push` and `pop` take the array by value (natives.rs:891-898). If the call held the last
reference they write in place; otherwise they copy first and count the copy
(natives.rs:850-853, prims.rs:836-869). Native code does the in-place write inline and takes the
machine's slow path, which copies, for a shared array (`crates/native/src/n1.rs:5234-5253`).
Whether a reference is the last one is decided by the compiler's moves, borrow inference and
optimiser (`crates/rt/src/borrow.rs:1-60`; field reads clone, arrays.md §5 item 2). That is a
pipeline of optimisations, not a rule written down anywhere a proof could cite.

Probe, a 5,000-element array and 5,000 `set`s (`probe/src/Probe/Share.sw`):

- `threaded` passes the new version on. The run made 0 copies and printed no note.
- `shared` keeps the old version, `let b := a.set i 1; shared b rest + a.getOr i 0`. The run
  made 5,000 copies of 5,000 elements, so 25 million element copies where `threaded` writes
  5,000. `stitchwort run` (native and `--machine`) printed: "note: an array was copied 5000
  times because something else still held it (the largest had 5000 elements) …".
- `--js` printed no note: version arrays have no copies, and the program is fast there.
- `stitchwort test` on the same function printed nothing. The test runner goes through
  `run_partial` (`crates/driver/src/test_run.rs:110`, :212), not `run_on`, the only place the
  note is printed (`crates/rt/src/run.rs:346`) [checked by reading and by the probe].

### 3.2 What the copy note can detect

The note comes only from `stitchwort run`, at the end, on standard error, and only when there
were at least 10 copies of at least 1,000 elements each (`LARGE_COPY`, `NOTED_COPIES`,
prims.rs:850-853, :873). A program that copies a 999-element array a million times copies a
billion elements and prints nothing. So does any `test`, the playground (not checked), and the
audit unless it asks. The note is a hint to a person running a program. It is not a check on a
theorem.

### 3.3 The risk with a flat O(1)

Here is the risk. A user proves `solve.time ∈ O(n)` with `set` declared at 1. The proof is
correct: it is a true theorem about `solve.time`. But `solve` keeps an old version, so on the
machine it is O(n²). Hover and `stitchwort doc` show "time O(n), proved". The error is not a
constant factor. Each shared `set` costs up to the array's size more than declared, so the bound
can be wrong by a factor of n. The kernel's soundness is untouched (a time function is an
ordinary definition); what fails is D3873's promise that "a theorem saying linear means a
running program is linear, up to the audit". It would show up only as a slow run, perhaps a
note, and only if someone runs that program at scale. Nothing fails. How likely is it? The
accidental shares arrays.md §6.1 lists (an array in a `Map`, a version kept "just in case", a
closure, a field read of a live record) are exactly what a newcomer writes, and a proof author
has no reason to look.

### 3.4 Options

- **(a) Declare O(1), trust the note and the audit.** Day 4 is proved at O(n²) at once. But
  §3.2 shows the note can't see most shares and the audit only sees functions someone added to
  it. The false bound in §3.3 is shipped as "proved".
- **(b) Declare `size + 1` for every changing call.** This is always honest. It gains nothing
  for Day 4, though: `printableIn` for a length L costs O(n · L) per call, and summed over
  L = 1 … n that is O(n³), today's bound. Reads still get cheaper.
- **(c) A uniqueness or linear type** (Clean, Linear Haskell, Idris 2's quantity 1;
  arrays.md §2, option U6). It makes the share a type error. It is a language change far beyond
  this ticket, and arrays.md chose against it (U2).
- **(d) Charge a copy where the derivation can't see a last use** (recommended). The derivation
  already walks the checked body in strict evaluation order (time.rs:7-17). For each
  `set`/`push`/`pop`, and each call that passes an array to a parameter its callee consumes, it
  charges **1** if the array argument is a variable whose occurrence is its last use on that
  path. That means not used later on the path, not captured by a lambda, not a field read out
  of a record that is still used, and either fresh (the result of a call or constructor) or a
  parameter that this definition owns. Anywhere else it charges **`size + 1`**, one copy.
  - A per-definition summary, "consumes parameter k", is computed in the same walk, the way
    `Member::methods` is found (time.rs:38-45). Ownership becomes the caller's question: a
    caller passing a value that isn't a last use to a consuming parameter is charged the one
    copy there, which is what the runtime does (one copy, then the copy is unshared).
  - The rule is conservative, so every bound stays an upper bound on what the machine does,
    whatever the program, except where the runtime holds a reference the rule can't see. Copy
    check 3 catches exactly that case on audited functions.
  - Day 4 passes: `instructions` is a parameter, read by `getOr` and then consumed by `set` in
    the same arm. The two call sites pass `Array.replicate …` and `instructions.set …`, both
    fresh. So `printableIn` is O(n) per length and O(n²) for the scan.
  - **Cost.** About 2 Opus lanes. Bounds read as before; a shared use shows up as a
    `size + 1` term in `f.time`, which a proof can't hide, so an O(n) claim on `shared` above
    is unprovable rather than false.
  - **What it rules out.** It does not prove the runtime unshares; it trusts it at the sites
    the rule accepts. It also refuses nothing a program may do, so it narrows no tool.
  - Lean and Koka work this way at run time (Perceus: in place when the count is 1). Lean's
    manual says only that a shared update "requires time linear in the size of the array"
    (arrays.md §2.2). I know of no system that puts uniqueness into a cost model's charges
    without a type.
- **(e) A conditional theorem.** One example is `Unshared f → f.time ≤ …`, with `Unshared` a
  predicate on the program. Stating `Unshared` in the logic means a semantics of reference
  counts, which is cost-bounds.md's option D (kernel-sized). It is not worth it next to (d).

### 3.5 Staging under (d)

Stage 1 ships `set`, `push` and `pop` at (b), `size + 1`. That is honest from the first merge
and loses nothing for reads, builders or `toList`. Stage 3 then lowers the charge to 1 at the
sites (d) accepts. If Matt prefers (a), stage 3 is replaced by a one-line table change plus copy
check 3.

## 4. D question

**D3949: how is an array change (`set`, `push`, `pop`) charged in `f.time`?**
*The problem:* a change is O(1) on the machine only when nothing else holds the array; a kept
old version makes it copy, O(size), and nothing fails. Charging it 1 lets someone prove "O(n)"
about a program that runs in O(n²), shown as proved. The run note can't catch that (it only
appears from `run`, never from `test`, and only past 10 copies of 1,000+ elements; §3.2).
Charging it `size + 1` everywhere is honest but leaves Day 4 at today's O(n³).
*The change:* charge 1 where the derivation sees the array is used for the last time
(a fresh value, or an owned parameter, not used again or captured), and one copy, `size + 1`,
anywhere else. An audit on the machine requires zero copies from functions whose time charges
none. Until that lands (stage 3), every change costs `size + 1`.
*What it should do:* Day 4's scan proved at O(n²) [estimated: its two call sites and one `set`
all pass the rule]. A program that keeps old versions gets a bound that includes its copies, so
"O(n)" can't be proved for an O(n²) run. The trust left over is the runtime unsharing where the
rule says it will, which the copy audit tests on every audited function.
**[rec: (d), last-use charging, with (b) as the interim]**

## 5. Calls I made

- The table is new declarations with an attribute, not attributes on the operations. That
  leaves every `ARRAY_NATIVES` hash alone and keeps the table next to its definitions.
- Trusted entries are allowed only in std, on registry-bound runtime natives. A user can't
  declare a cheap time for their own function; proved `@[time]` stays the user-facing form.
- The `Array` constructor and `toList` projection are charged by the derivation, not by a
  table entry, since they aren't calls.
- `tabulate`, `map`, `foldLeft` and the rest stay derived. The brief asked for `tabulate` at
  O(count). It is not a native (Array.sw:47, a `List.map` over a range), so its derived time
  already is O(count) plus the callback's cost.
- The Array mechanism comes first. SW-5566's text and number entries reuse it afterwards, as a
  separate lane.

## 6. Tickets to file

In this order. Estimates are agent time, from similar closed lanes (SW-5607 declared times;
SW-5564/5565 derivation lanes at 32 to 45 min on Opus). Past lanes ran at about a third of
their estimates.

| Stage | What | Model | Est. | Targeted tests |
| --- | --- | --- | --- | --- |
| 1 | Trusted native times: the attribute (std-only, registry-bound), `Walk::callee` case, counter charging the declared time; Array entries (reads 1, `replicate` count + 1, `set`/`push`/`pop` size + 1); `Array` constructor and `toList` charged length + 1 in derivation and counter; audit pairs; the Summary's probe table as a test; docs/syntax.md "Time functions" and "Declared times"; E-ATTRIBUTE reject example; prelude hash snapshot (additions only) | Opus (trust boundary in the derivation) | 45 min | `cost_audit` tests by name; `hash_stability` prelude; the new reject example; `check --std` on `Array` |
| 2 | Growth audit (§7 check 2) for the Array entries, sizes 2^10 to 2^16 on the machine, one ratio bound per entry; and copy check 3 for audited functions | Sonnet | 30 min | the new audit test only |
| 3 | D3949 (d): last-use charging for consuming natives, with "consumes parameter k" summaries; audit shapes for a shared keep, a closure capture, a field of a live record, and Day 4's loop; copy check 3 on each unshared one | Opus | 2 × 45 min | `cost_audit` by name; `check` of `Std.Array` |
| 4 | Day 4: `printableIn` bound O(n · L) per length, the scan O(n²); header updated | Sonnet | 30 min | `check` of the Day 4 namespace |
| after | SW-5566 text entries, SW-5588 `/` `%` on the stage 1 mechanism | Sonnet | 30 min each | as stage 1 |

SW-5885 (`List.find` time lemma) is separate and Day 4's stage 4 needs it. Stage 4 waits on 3
and SW-5885.

## 7. Findings

1. **`Array` construction and `toList` are free in the model and O(n) at run time.** Neither
   is a call (natives.rs:847-848, time.rs:10-12). Stage 1 covers it; file it if stage 1 is
   deferred.
2. **The array copy note is invisible to tests.** `stitchwort test` runs through
   `run_partial` (test_run.rs:110, :212), and the note is printed only in `run_on`
   (run.rs:346); a test making 5,000 copies of 5,000 elements printed nothing [probed]. Arrays
   under 1,000 elements are never noted, however many copies (prims.rs:850-853). A test-time
   report, or a lower threshold scaled by total elements copied, would make shares visible
   where people look. This applies whatever D3949 decides.
3. **JS reads aren't O(1) for an old version.** Version arrays reroot an old version in "the
   number of changes since" (Array.sw:15-20). Under (d)'s last-use sites no old version is
   read, but a program that keeps versions and alternates between them pays more than any
   table entry on `--js`. cost-bounds.md §6.1 says the bound holds on a backend "so long as the
   table is an upper bound for each one's natives". For arrays that is the machine and native
   code, not JS under sharing. Worth a sentence in docs/syntax.md "Time functions".
4. **dev/briefs/design.md disagrees with this brief.** It says to write the note in
   `docs/proposals/` and commit it, with no `stitchwort` runs; the brief says scratch and
   allows probes. I followed the brief.

## Working friction

- The shared design brief (dev/briefs/design.md) says "no `stitchwort` runs" and "write in
  docs/proposals/, commit"; this brief said scratch folder and probes allowed. The system
  prompt's lane rules (worktree, board moves, commits) also don't fit a read-only paper lane.
  I resolved it in favour of the specific brief. It cost about a minute. A line in
  design.md, "the brief's location and probe rules override these", would settle it.
- First probe failed on `unknown name Array` until `import Std (Array)`; the syntax crib
  covers std imports for lemmas but not that `Array` needs one. It cost one rerun. Also
  `(n).show` on a `Nat` failed ("looked in `Nat`"), and I switched to interpolation without
  finding out why. Each cost about a minute.

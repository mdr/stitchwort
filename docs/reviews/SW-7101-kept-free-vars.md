# Review: SW-7101, kept free-variable sets and the checker's shared environment

Fable, 16 Dec 2026. Branch `lane/SW-7101`, commit `7ec305e6b`
(`crates/core/src/value.rs`, `crates/core/src/check.rs`). Read from the
diff and the surrounding code; probes run with the branch's and main's
release binaries; no tests or builds run.

**Verdict: merge.** Nothing blocking. The claim holds: no rule, term or
judgement changes, and I found no route by which the kernel accepts or
refuses anything differently. One should-fix (a test for the one invariant
soundness rests on) and a few nits.

## What was checked

### 1. Kept free-variable sets (`value.rs:9117-9208`)

**A stale hit is impossible, though the hit path never looks at the `Weak`**
(`kept_free_variables`, `value.rs:9168-9172`, reads only the set). The
argument, which is sound:

- A `Weak<Term>` holds the `Rc`'s allocation until the `Weak` is dropped,
  even after the term in it has been dropped or moved out. So while an
  entry is in the record, no new allocation of any type can get its
  address.
- The key is `Rc::as_ptr` of an `&Rc<Term>` (`free_variables` takes nothing
  else), so a caller holding that address holds a live strong reference to
  that same allocation. A strong count that reached zero never comes back,
  so the term is the one walked.
- An entry and its `Weak` are dropped together (only by `clear`), so there
  is no window with the key present and the allocation free.
- Sub-allocations can't alias: `Rc<[Branch]>`, `Vec<Rc<Term>>` and
  `Rc<[Value]>` elements are never `Rc<Term>` payloads, there is no arena,
  no `Rc::from_raw`/`into_raw` on terms, and the global allocator is plain
  mimalloc (`crates/alloc/src/lib.rs`), with no region reset.

**Terms behind an `Rc` don't change.** `Term` has no interior mutability
(`term.rs`; the only cells are the freeing work list). In `crates/core`
no `Rc::get_mut`/`make_mut` is applied to an `Rc<Term>`: `term.rs:410,419`
are on `Rc<[Branch]>`/`Rc<[NumArm]>` inside `take_children`, which runs
only on a term being dropped or already moved out by `Rc::try_unwrap`
(`term.rs:313-330`), so no live `Rc` sees it. Outside core, the
`get_mut`/`make_mut` calls are on runtime values and elaborator tables,
not terms. Even a future `Rc::make_mut`/`get_mut` on a term would be safe
here: with a `Weak` outstanding `get_mut` gives `None` and `make_mut`
moves the term to a new allocation. `Rc::try_unwrap` succeeds with a
`Weak` outstanding, but leaves no strong reference behind. The iterative
`Drop for Term` uses only `strong_count` and `try_unwrap`, so the `Weak`s
don't push it onto the recursive path.

**The set is the same.** Old and new both collect `Var`, `Case` and
`NumCase` indices at or above the binder count, then `sort_unstable` and
`dedup`; the under-65-node path does the same on its own walk. Both
callers (`same_closure_layer`, `value.rs:9096`; `shape_hash`,
`value.rs:8765`) get the same indices in the same increasing order, so the
pairs pushed and the hash are unchanged.

**Threads.** `Term` holds `Rc`s, so it is `!Send`, and there is no `unsafe
impl Send`/`Sync` covering terms or values (the ones in `crates/native`
and `crates/rt` are for JIT memory and a manifest). The record is
thread-local, so each rayon worker has its own, and a `Weak` can never be
dropped on a thread other than the one that owns the `Rc`.

**Clearing.** `kept_free_variables` returns an owned `Rc<[usize]>`, so a
`clear` during a comparison can't pull a set from under a caller. `clear`
drops only `Weak`s and sets, which run no `Term` destructor, so the
`RefCell` borrow can't be re-entered.

### 2. `Slots` (`check.rs:30-89`)

- The fields are private, there is no `DerefMut`, and every `&mut`
  route (`push`, `truncate`, `set`) goes through `changed`, which takes the
  shared copy. Checked every `cx.env`/`self.env` use in `check.rs`: the
  rest are reads, whole-value replacements (`check.rs:1891, 1919, 1956,
  2011, 2035, 2150, 2153`), `mem::take` (a fresh empty `Slots`) and
  `clone`.
- A cloned or saved `Slots` carries a shared copy made from exactly its
  own values, and nothing changes it while saved, so restoring one restores
  a consistent pair. `From<Vec<Value>>` starts with no copy.
- `Ctx::eval` (`check.rs:194-197`) forces the pending `let`s first, each
  through `set` (dropping the copy), then takes `shared()`. Evaluation has
  no access to the `Ctx`, so the values can't change during it.
  `eval_shared` differs from `eval` only in not doing `env.into()`, and
  the shared copy is `Values::from(&values[..])`, the same conversion.
- Holding the copy raises reference counts on the context's values, but
  uniqueness in `value.rs` is only used to choose how to free
  (`Shared::drop`, `Values::drop`, `into_unique`) and for the
  `fields.is_shared()` memo in `check.rs:2657, 2723`, a cost choice on
  constructor fields.
- Closures made by two evaluations between binds now share one
  environment allocation, so `same_closure_layer`'s existing shortcut
  (same body and same environment pointer, `value.rs:9084`) can fire where
  before the captured values were compared pairwise. The values compared
  were clones of the same slots, so the answer is the same; it can only
  save work.

### 3. `result_type` (`check.rs:402`)

`uses_parameter` is `free_variables(body).first() == Some(&0)`. The set is
sorted increasing, and `Term::mentions` (`term.rs:990`) tests the same
three forms with the same binder arithmetic, so it equals `mentions(0)`.

### 4. Probes

In `scratchpad/f7101/`, branch and main binaries, `check --no-cache`,
same output from both:

- `p/src/Probe/A.sw` (accepted): codomains of about 240 nodes that use
  and don't use their parameters, the same large body under shadowed and
  reordered binders, two large lambdas equal by `byComputing`.
- `B.sw`, `C.sw`, `D.sw` (refused, same message): arguments swapped
  under a large codomain; two large bodies differing in the last free
  variable; one large body with two captured variables swapped.
- `d/` (the SW-7097 depth-100 chain): accepted, `Probe.f (equations)`
  8,146,312 steps on both; 1.10 s against 1.37 s.

## Blocking

None.

## Should fix

1. **No test of the invariant that carries soundness**
   (`value.rs:10234`, `a_large_bodys_kept_free_variables_are_its_own`).
   The test checks that a kept set is right and is found again, not that a
   dropped body's entry can't be hit by a later body. If the `Weak` were
   ever replaced by something that doesn't hold the allocation, `identical`
   would compare the wrong captured values and could call different
   closures the same, with every existing test still passing. Add: in a
   loop of a few hundred rounds, build a large body with one set of free
   variables, call `free_variables`, drop it, build a same-sized body with
   a different set and assert its result. Allocators reuse a freed block of
   the same size at once, so this fails without the `Weak`. A
   `debug_assert!` on a hit that the entry's `Weak` upgrades to a pointer
   equal to `body` would say the same thing in the code.

## Nits

- `uses_parameter` on a body of up to 64 nodes now walks all of it,
  allocates a `Vec` and sorts, where `mentions(0)` stopped at the first
  use and allocated nothing (`value.rs:9117-9140`, `check.rs:402`). Most
  codomains are small. Cost only; worth a look if `result_type` shows in a
  later profile.
- A kept set is as long as the body's free variables, which can be the
  context depth, so the record's bound is 16K sets of up to that length
  per thread (at depth 400, up to about 50 MB a worker in the worst case),
  not 16K small entries. The comment at `value.rs:9153-9159` could say so, or
  the limit could count indices.
- `check.rs:2162` builds a new `Rc` for a closure body on each call; if
  such a body is large it gets a new entry every time and never a hit.
  Bounded by the clear; cost only.
- `FREE_VARIABLES.with_borrow` panics if called while the thread's locals
  are being destroyed, where `Term`'s drop uses `try_with`
  (`term.rs:317`). No comparison runs then today.
- `docs/core.md` needs no change: no rule or accepted form is touched.

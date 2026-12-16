# Review: SW-7116, the `Env` newtype for closure environments

16 Dec 2026, Fable, paper lane. Read: `git diff main...lane/SW-7116` (commit
`9b3f6204d`, merge base `cde9b626f`), the branch's `crates/core/src/value.rs`
around each changed site, `docs/proposals/persistent-environment.md` (this is
its stage 1). Nothing built or run; every finding below is from reading, and
B1 in particular is derived, not observed.

**Verdict: sound, behaviour unchanged on 64-bit; one blocking fix before
merge (B1, a two-line `cfg`), which is a build break and not a soundness
problem.** The index arithmetic, the pointer comparisons, the hashing and
the bounded drop are each the same computation as before.

## Blocking

**B1. The size assertions break the 32-bit (browser) build.**
`crates/core/src/value.rs:1035-1036`:

    const _: () = assert!(std::mem::size_of::<Value>() == 56);
    const _: () = assert!(std::mem::size_of::<Env>() == 16);

are unconditional. `stitchwort-web` depends on `stitchwort-core`
(`crates/web/Cargo.toml:13`) and is built for `wasm32-unknown-unknown`
(the quick tier's "wasm check", `Taskfile.yml:354`, and the playground
build). There a pointer is 4 bytes, so `Env` (one `Rc<[Value]>`, a fat
pointer) is 8 bytes and the second assertion fails at compile time; the
first almost certainly does too. The lane's tests were all native, so
they could not see it. Fix: put `#[cfg(target_pointer_width = "64")]` on
both, as the `Frame` size assertion a few hundred lines below already
does (`value.rs:1684` on main). Then run the wasm check once
(`cargo check -p stitchwort-web --target wasm32-unknown-unknown --release`)
in the verifier, since this review did not.

## Checked and found the same as before

1. **`var(ix)` / `level(l)` arithmetic.** `Env::var` is
   `self.0[len - 1 - ix]` (`value.rs:947`), literally the old expression.
   Each replaced site:

   | site | old | new | same? |
   |---|---|---|---|
   | `quick`, `value.rs:2577` | `env[len - 1 - ix]` | `env.var(*ix)` | yes |
   | `eval_step`, `value.rs:2610` | `env[len - 1 - ix]` | `env.var(*ix)` | yes |
   | `shape_hash`, `value.rs:8874` | `env[len - ix]`, with `ix >= 1` (the `continue` on 0) and `ix <= len` | `env.var(ix - 1)` = `env[len - 1 - (ix - 1)]` | yes; `ix - 1` cannot underflow |
   | `same_closure_layer`, `value.rs:9206` | `x[len - ix]`, with `ix >= 1` and `ix <= len` on both sides | `x.var(ix - 1)` | yes |
   | `untouched.rs:289` | `env[at]`, `at = len - (1 + ix)` checked | `env.var(ix)` under the same `checked_sub` guard | yes |

   Out of range still panics, never reads another slot: in release
   `len - 1 - ix` wraps to an index at or beyond `len`, which the slice's
   bounds check refuses, as before. `level` and `prefix` are plain
   `[level]` and `[..level]`, but have **no callers** in this stage (the
   case-tree code the proposal cites works on a `Vec<Value>`/`&[Value]`,
   not on an `Env`), so they are untested dead code until stage 2's
   property test (N2).

2. **`ptr_eq` / `address` and allocation identity.**
   - `Env::ptr_eq` (`value.rs:992`) is `Rc::ptr_eq` on the same two inner
     `Rc<[Value]>` as the old `Rc::ptr_eq(&a.env.0, &b.env.0)`.
     `same_closure_layer`'s shortcut (`value.rs:9187`) therefore fires in
     exactly the cases it did, and is still only a shortcut: same body
     allocation and same environment allocation, nothing in either ever
     mutated (the only writer, `take_values`, runs on a value being freed).
   - `Env::address` (`value.rs:997`) is the data pointer of that `Rc`,
     which is what the old `c.env.as_ptr()` (slice data pointer through
     `Deref`) and `Rc::as_ptr(&c.env.0).cast()` both were. So
     `check_levels` (`value.rs:702`), `Part::address` (`value.rs:8751`),
     `trace.rs:266,271` and elab's `same_value` (`elab/src/check.rs:484`)
     compare the same numbers as before.
   - Who allocates and who shares is unchanged. `Env::empty()` is
     `Values::from([])`, a fresh allocation each call, as the three
     replaced `Values::from([])` were (two empty environments were never
     pointer-equal and still are not). `From<Vec>`, `From<&[Value]>`,
     `From<[Value; N]>` and `FromIterator` each delegate to the `Values`
     impl the old code reached through the alias. `Slots::shared`
     (`core/src/check.rs:67`) builds once and clones, as before.
     `Env::extend` is the old body of `extend` moved (one `collect`).
     There is deliberately no `From<Values> for Env`, and without `Deref`
     no site could have silently switched between "share" and "copy": any
     such site would be in the diff, and none is.

3. **Hashing.** `address()` is never fed to a hasher. In `shape_hash` it
   is only the memo key of `ShapeCache.hashes` (`value.rs:8796, 8961`),
   whose value is the hash of the contents, and the cache keeps an
   `Owner::Closure` alive for every key so an address cannot be reused
   under it. The other readers are in-memory `seen` sets (`check_levels`,
   `trace::outside`) and elab's conservative `same_value`. Nothing stored
   (kernel-term hashes, check-cache keys, snapshots) can see it.

4. **Bounded drop.** `take_values` (`value.rs:1002`) is the old
   `std::mem::replace(&mut closure.env.0, empty.clone())` with one more
   field projection. `Env` has no `Drop` of its own; its `Values` field
   keeps the bounded `Drop for Values` (`value.rs:1049`), and after
   `take_values` that drop sees the shared `EMPTY` and returns at once.
   `detach`'s `Lam` and `Pi` arms are otherwise untouched.

## Should fix (small; can ride with B1 or go to stage 2's brief)

**S1. elab's closure comparison should use `ptr_eq`, not two addresses.**
`crates/elab/src/check.rs:484-485`: `f.env.address() == g.env.address() &&
f.env.len() == g.env.len()` is "same allocation" spelled a second way.
Today it equals `f.env.ptr_eq(&g.env)`. In stage 2 "same environment" has
exactly one right definition (same node), and it should live in `ptr_eq`
alone; a comparison of raw addresses is the kind of use that stays
compiling and quietly changes meaning if `address()` ever returns, say,
the tail's address. Replace both lines with `f.env.ptr_eq(&g.env)`.

**S2. `address()` needs its contract written down.** `value.rs:996`: the
doc should say (a) two live environments have the same address only if
`ptr_eq`, and (b) the address is only meaningful while the caller keeps
the environment alive (as `ShapeCache.owners` does; the `seen` sets rely
on the root value being borrowed for the walk). Stage 2 must keep (a) with
a node representation: the node's address, not the spine's or the tail's.

**S3. `as_slice` cannot survive stage 2, and its one use copies three
times.** `eval_ends` (`value.rs:2448-2450`) calls `eval(g, env.as_slice(),
..)`, and `eval` (`value.rs:1352`) turns the slice back into a new `Env`:
three full copies of the environment per `J`, as before this lane. A
chunked `Env` has no contiguous slice, so stage 2 has to change this site
anyway (it fails to compile, so not silent). The natural replacement,
`eval_shared(g, env.clone(), ..)`, makes the closures built there share
the caller's environment, which makes `ptr_eq` shortcuts fire more often;
`identical_within` charges budget steps, so **step counts could change**.
Stage 2's brief should name this site and say which it wants (keep the
copy for identical steps, or share and accept and explain the
difference).

## Nits

- **N1.** `Env::iter` returns `std::slice::Iter` (`value.rs:961`), a type
  stage 2 cannot return. Callers use `rev`, `enumerate`, `zip`, `take`,
  `cloned`; declaring `impl DoubleEndedIterator<Item = &Value> +
  ExactSizeIterator` now would fix the contract before more callers
  appear. Not silent either way (a compile error).
- **N2.** `Env::level`, `Env::prefix` (and likely `is_empty`) have no
  callers; fine as stage 2 groundwork, but nothing exercises them yet.
- **N3.** The comment in `same_closure_layer` (`value.rs:9192`) still says
  "Variable `ix` of the body is `env[len - ix]`"; with the API it reads
  better as "`env.var(ix - 1)`".
- **N4.** `#[derive(Debug)]` on `Env` prints `Env(Values([..]))` where a
  closure's environment used to print `Values([..])`. I found no `{:?}`
  of a value that feeds a snapshot or message in `value.rs`, so this is
  cosmetic.
- **N5.** `is_shared` on `Env` is read only by the counters
  (`value.rs:2312`); under stage 2 "shared" has to be redefined (node
  count), which only the counters' meaning depends on.

## For stage 2's brief (nothing to do now)

Places that stay compiling against a new representation and so need a
deliberate look: `address()` (S2), elab's `same_value` (S1), the `seen`
sets keyed by address in `check_levels` and `trace::outside` (two
environments sharing blocks have different addresses, so shared blocks
are walked once per environment: a cost, not a wrong answer), and
`take_values`, whose bounded drop must then cover spine and tail.
